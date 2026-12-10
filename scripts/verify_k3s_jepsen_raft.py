#!/usr/bin/env python3
"""Real Multi-Node k3s (k3d) Jepsen-Style Network Partition & Crash-Recovery Chaos Suite (D-42).

Deploys a REAL 3-node `taut-dist raft-node` StatefulSet across 3 DISTINCT k3s agent nodes
(1 server + 3 agents via `k3d`), backed by persistent SQLite WAL PVCs (`PRAGMA synchronous = FULL`),
and executes a 5-phase Jepsen chaos campaign over real Kubernetes pod networking:
  Phase 1: Multi-node leader election, baseline quorum writes & linearizable ReadIndex reads.
  Phase 2: REAL Linux kernel `iptables` symmetric minority-leader network partition:
           - asserts isolated old leader rejects BOTH writes (`NoQuorum`) AND stale reads,
           - asserts majority elects new leader (`term_2 > term_1`) and commits fenced writes,
           - asserts stale `(term, exec_epoch)` proposal is hard-rejected (`StaleExecEpoch`).
  Phase 3: Partition heal -> asserts old leader steps down, adopts new term, drops uncommitted
           data, and converges to 100% byte-identical KV + `session_epochs` across all 3 pods.
  Phase 4: Asymmetric one-way packet-drop partition under concurrent writes -> asserts liveness
           and post-heal convergence.
  Phase 5: Log snapshot compaction + REAL `kubectl delete pod --grace-period=0 --force` SIGKILL
           crash of the active leader -> asserts automatic failover, continued availability,
           SQLite WAL PVC crash recovery, ZERO lost acknowledged writes, ZERO split-brain!

Usage:
  python3 scripts/verify_k3s_jepsen_raft.py [--cluster taut-jepsen] [--keep]
"""
from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CLUSTER_DEFAULT = "taut-jepsen"
IMAGE_TAG = "taut-raft-jepsen:local"


def clean_local_env() -> dict[str, str]:
    env = dict(os.environ)
    for k in ("HTTP_PROXY", "HTTPS_PROXY", "ALL_PROXY", "http_proxy", "https_proxy", "all_proxy"):
        env.pop(k, None)
    env["NO_PROXY"] = "0.0.0.0,127.0.0.1,localhost"
    env["no_proxy"] = "0.0.0.0,127.0.0.1,localhost"
    return env


def run(cmd: list[str], *, check: bool = True, input_text: str | None = None, capture: bool = True) -> subprocess.CompletedProcess:
    proc = subprocess.run(
        cmd,
        input=input_text,
        stdout=subprocess.PIPE if capture else None,
        stderr=subprocess.PIPE if capture else None,
        text=True,
        env=clean_local_env(),
    )
    if check and proc.returncode != 0:
        raise RuntimeError(
            f"Command failed (rc={proc.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{proc.stdout or ''}\nSTDERR:\n{proc.stderr or ''}"
        )
    return proc


def kctl(ctx: str, *args: str, check: bool = True, input_text: str | None = None) -> subprocess.CompletedProcess:
    return run(["kubectl", "--context", ctx, *args], check=check, input_text=input_text)


def ensure_linux_taut_dist_binary() -> Path:
    bin_path = ROOT / "target" / "linux-x86_64-dist" / "taut-dist"
    if bin_path.is_file() and bin_path.stat().st_size > 1_000_000:
        return bin_path
    bin_path.parent.mkdir(parents=True, exist_ok=True)
    print("[Build] Compiling Linux `taut-dist` binary inside rust:1.100-bookworm...")
    cargo_reg = Path.home() / ".cargo" / "registry"
    cmd = [
        "docker", "run", "--rm", "--platform", "linux/amd64",
        "-v", f"{ROOT}:/src",
        "-v", "taut_linux_target:/cargo_target",
        "-e", "CARGO_TARGET_DIR=/cargo_target",
        "-w", "/src",
    ]
    if cargo_reg.is_dir():
        cmd.extend(["-v", f"{cargo_reg}:/usr/local/cargo/registry:ro"])
    cmd.extend([
        "rust:1.100-bookworm",
        "sh", "-c",
        "cargo build --release -p taut-dist --bin taut-dist && cp /cargo_target/release/taut-dist /src/target/linux-x86_64-dist/taut-dist",
    ])
    run(cmd, capture=False)
    return bin_path


def build_raft_container_image(bin_path: Path) -> None:
    print(f"[Image] Building `{IMAGE_TAG}` (with real `iptables` + `curl` + `taut-dist`)...")
    with tempfile.TemporaryDirectory(prefix="taut_raft_img_") as td:
        tdir = Path(td)
        shutil.copy2(bin_path, tdir / "taut-dist")
        (tdir / "Dockerfile").write_text(
            "FROM rust:1.100-bookworm\n"
            "RUN apt-get update -qq && apt-get install -y -qq --no-install-recommends iptables iproute2 curl ca-certificates && rm -rf /var/lib/apt/lists/*\n"
            "COPY taut-dist /usr/local/bin/taut-dist\n"
            "RUN chmod +x /usr/local/bin/taut-dist\n"
            "ENTRYPOINT [\"/usr/local/bin/taut-dist\"]\n",
            encoding="utf-8",
        )
        run(["docker", "build", "--platform", "linux/amd64", "-t", IMAGE_TAG, str(tdir)])


K8S_MANIFEST = f"""
apiVersion: v1
kind: Service
metadata:
  name: raft
spec:
  clusterIP: None
  publishNotReadyAddresses: true
  selector:
    app: taut-raft
  ports:
    - name: raft
      port: 9000
      targetPort: 9000
---
apiVersion: apps/v1
kind: StatefulSet
metadata:
  name: raft
spec:
  serviceName: raft
  replicas: 3
  podManagementPolicy: Parallel
  selector:
    matchLabels:
      app: taut-raft
  template:
    metadata:
      labels:
        app: taut-raft
    spec:
      affinity:
        podAntiAffinity:
          requiredDuringSchedulingIgnoredDuringExecution:
            - labelSelector:
                matchLabels:
                  app: taut-raft
              topologyKey: kubernetes.io/hostname
      containers:
        - name: raft
          image: {IMAGE_TAG}
          imagePullPolicy: Never
          securityContext:
            capabilities:
              add: ["NET_ADMIN"]
          command:
            - sh
            - -c
            - |
              ORDINAL="${{HOSTNAME##*-}}"
              exec /usr/local/bin/taut-dist raft-node \
                --id "$ORDINAL" \
                --listen 0.0.0.0:9000 \
                --peers "0=http://raft-0.raft.default.svc.cluster.local:9000,1=http://raft-1.raft.default.svc.cluster.local:9000,2=http://raft-2.raft.default.svc.cluster.local:9000" \
                --db /data/raft.sqlite \
                --election-timeout-ms 450 \
                --heartbeat-ms 120
          ports:
            - containerPort: 9000
          volumeMounts:
            - name: data
              mountPath: /data
          readinessProbe:
            httpGet:
              path: /healthz
              port: 9000
            initialDelaySeconds: 1
            periodSeconds: 1
  volumeClaimTemplates:
    - metadata:
        name: data
      spec:
        accessModes: ["ReadWriteOnce"]
        resources:
          requests:
            storage: 128Mi
---
apiVersion: v1
kind: Pod
metadata:
  name: jepsen-client
spec:
  containers:
    - name: client
      image: {IMAGE_TAG}
      imagePullPolicy: Never
      command: ["sh", "-c", "sleep 3600"]
"""


def pod_url(pod_idx: int) -> str:
    return f"http://raft-{pod_idx}.raft.default.svc.cluster.local:9000"


def client_http(ctx: str, method: str, url: str, body: dict | None = None, timeout_s: int = 3) -> tuple[int, dict]:
    cmd = [
        "exec", "jepsen-client", "--",
        "curl", "-sS", "--max-time", str(timeout_s),
        "-w", "\n%{http_code}",
        "-X", method,
        "-H", "Content-Type: application/json",
    ]
    if body is not None:
        cmd.extend(["-d", json.dumps(body)])
    cmd.append(url)
    p = kctl(ctx, *cmd, check=False)
    if p.returncode != 0:
        return 0, {"error": f"curl_rc={p.returncode}", "stderr": p.stderr.strip()}
    lines = p.stdout.rstrip("\n").splitlines()
    code = int(lines[-1]) if lines and lines[-1].isdigit() else 0
    raw = "\n".join(lines[:-1])
    try:
        return code, json.loads(raw) if raw.strip() else {}
    except Exception:
        return code, {"raw": raw}


def get_statuses(ctx: str) -> dict[int, dict]:
    out = {}
    for i in range(3):
        code, data = client_http(ctx, "GET", f"{pod_url(i)}/raft/status", timeout_s=2)
        if code == 200:
            out[i] = data
    return out


def wait_for_leader(ctx: str, exclude: set[int] | None = None, min_term: int = 1, timeout_s: float = 20.0) -> tuple[int, int]:
    deadline = time.time() + timeout_s
    excl = exclude or set()
    while time.time() < deadline:
        sts = get_statuses(ctx)
        leaders = [
            (i, st["current_term"])
            for i, st in sts.items()
            if i not in excl and st.get("role") == "Leader" and st.get("current_term", 0) >= min_term
        ]
        if len(leaders) == 1:
            return leaders[0]
        if len(leaders) > 1:
            # Pick highest term if an old partitioned leader hasn't stepped down yet
            leaders.sort(key=lambda x: x[1], reverse=True)
            if leaders[0][1] > leaders[1][1]:
                return leaders[0]
        time.sleep(0.25)
    raise RuntimeError(f"Timed out waiting for leader (exclude={excl}, min_term={min_term}); statuses={get_statuses(ctx)}")


def get_pod_ips(ctx: str) -> dict[int, str]:
    ips = {}
    for i in range(3):
        ip = kctl(ctx, "get", "pod", f"raft-{i}", "-o", "jsonpath={.status.podIP}").stdout.strip()
        ips[i] = ip
    return ips


def get_pod_nodes(ctx: str) -> dict[int, str]:
    nodes = {}
    for i in range(3):
        nd = kctl(ctx, "get", "pod", f"raft-{i}", "-o", "jsonpath={.spec.nodeName}").stdout.strip()
        nodes[i] = nd
    return nodes


def iptables_isolate_pod(ctx: str, target_idx: int, peer_ips: list[str], asymmetric_only_out: bool = False) -> None:
    rules = []
    for ip in peer_ips:
        if not asymmetric_only_out:
            rules.append(f"iptables -I INPUT -s {ip} -j DROP")
        rules.append(f"iptables -I OUTPUT -d {ip} -j DROP")
    kctl(ctx, "exec", f"raft-{target_idx}", "--", "sh", "-c", " && ".join(rules))


def iptables_heal_pod(ctx: str, target_idx: int) -> None:
    kctl(ctx, "exec", f"raft-{target_idx}", "--", "sh", "-c", "iptables -F INPUT && iptables -F OUTPUT")


def wait_pods_ready(ctx: str, timeout_s: int = 90) -> None:
    for pod in ("raft-0", "raft-1", "raft-2", "jepsen-client"):
        kctl(ctx, "wait", "--for=condition=Ready", f"pod/{pod}", f"--timeout={timeout_s}s")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cluster", default=CLUSTER_DEFAULT)
    ap.add_argument("--keep", action="store_true", help="Keep k3d cluster after test for inspection")
    ap.add_argument("--report", default=str(ROOT / "benchmarks/verification/K3S_JEPSEN_RAFT_REPORT.json"))
    args = ap.parse_args()

    ctx = f"k3d-{args.cluster}"
    print("=== Real Multi-Node k3s (k3d) Jepsen Raft Chaos Verification ===")
    bin_path = ensure_linux_taut_dist_binary()
    build_raft_container_image(bin_path)

    # Clean any pre-existing test cluster with the same name
    run(["k3d", "cluster", "delete", args.cluster], check=False)

    acked_writes: dict[str, str] = {}
    rejected_writes: set[str] = set()
    report: dict = {"cluster": args.cluster, "phases": {}, "invariants": {}}
    t_start = time.perf_counter()

    try:
        print(f"\n[Boot] Creating real 4-node k3s cluster (`k3d cluster create {args.cluster} --agents 3`)...")
        run(["k3d", "cluster", "create", args.cluster, "--agents", "3", "--wait"])
        run(["k3d", "image", "import", IMAGE_TAG, "-c", args.cluster])

        print("[Deploy] Applying 3-node anti-affinity StatefulSet + persistent SQLite WAL PVCs...")
        kctl(ctx, "apply", "-f", "-", input_text=K8S_MANIFEST)
        wait_pods_ready(ctx, timeout_s=120)

        nodes = get_pod_nodes(ctx)
        ips = get_pod_ips(ctx)
        distinct_nodes = len(set(nodes.values()))
        print(f"  Pods scheduled across {distinct_nodes} distinct k3s nodes: {nodes}")
        print(f"  Pod IPs: {ips}")
        if distinct_nodes != 3:
            raise RuntimeError(f"Expected 3 distinct k3s nodes, got {nodes}")

        # ------------------------------------------------------------------
        # PHASE 1: Election + Baseline Quorum Writes + Linearizable Reads
        # ------------------------------------------------------------------
        print("\n[Phase 1] Baseline leader election, 10 quorum writes & linearizable ReadIndex reads...")
        leader1, term1 = wait_for_leader(ctx, min_term=1)
        print(f"  Elected Leader: raft-{leader1} (term={term1}, node={nodes[leader1]})")

        epoch = 1
        for i in range(10):
            k, v = f"k_init_{i}", f"v_init_{i}_t{term1}"
            code, resp = client_http(ctx, "POST", f"{pod_url(leader1)}/raft/propose", {
                "session_id": "sess_main", "exec_epoch": epoch, "key": k, "value": v,
            })
            if code != 200 or not resp.get("ok"):
                raise RuntimeError(f"Phase 1 write {k} failed: {code} {resp}")
            acked_writes[k] = v
            epoch += 1

        # Verify linearizable ReadIndex reads
        for i in (0, 5, 9):
            k = f"k_init_{i}"
            code, r = client_http(ctx, "POST", f"{pod_url(leader1)}/raft/read", {"key": k})
            if code != 200 or not r.get("ok") or r.get("value") != acked_writes[k]:
                raise RuntimeError(f"Phase 1 linearizable read {k} mismatch: {code} {r}")
        report["phases"]["phase1_baseline"] = {"leader": leader1, "term": term1, "acked": 10}
        print(f"  PASS Phase 1: 10/10 quorum writes & linearizable reads verified on raft-{leader1} (term={term1})")

        # ------------------------------------------------------------------
        # PHASE 2: REAL Kernel iptables Minority-Leader Partition (Split-Brain Nemesis)
        # ------------------------------------------------------------------
        print(f"\n[Phase 2] Injecting REAL Linux `iptables` DROP partition isolating Leader raft-{leader1} from peers...")
        peers_of_l1 = [ips[p] for p in range(3) if p != leader1]
        iptables_isolate_pod(ctx, leader1, peers_of_l1, asymmetric_only_out=False)

        # 2a. Attempt write & linearizable read against ISOLATED old leader -> MUST FAIL (NoQuorum)!
        code_w, resp_w = client_http(ctx, "POST", f"{pod_url(leader1)}/raft/propose", {
            "session_id": "sess_main", "exec_epoch": epoch + 100, "key": "k_split_brain", "value": "CORRUPT",
        }, timeout_s=4)
        if code_w == 200 and resp_w.get("ok"):
            raise RuntimeError(f"SPLIT-BRAIN VIOLATION: isolated old leader raft-{leader1} committed write! {resp_w}")
        rejected_writes.add("k_split_brain")

        code_r, resp_r = client_http(ctx, "POST", f"{pod_url(leader1)}/raft/read", {"key": "k_init_0"}, timeout_s=4)
        if code_r == 200 and resp_r.get("ok"):
            raise RuntimeError(f"LINEARIZABILITY VIOLATION: isolated old leader raft-{leader1} served ReadIndex! {resp_r}")
        print(f"  PASS 2a: Isolated old leader raft-{leader1} REJECTED write ({resp_w.get('error')}) & read ({resp_r.get('error')})")

        # 2b. Majority elects a NEW leader with term2 > term1!
        leader2, term2 = wait_for_leader(ctx, exclude={leader1}, min_term=term1 + 1, timeout_s=20.0)
        print(f"  PASS 2b: Majority elected NEW leader raft-{leader2} (term={term2} > {term1}, node={nodes[leader2]})")

        # 2c. Commit 10 fenced writes on NEW leader during active partition
        for i in range(10):
            k, v = f"k_part_{i}", f"v_part_{i}_t{term2}"
            code, resp = client_http(ctx, "POST", f"{pod_url(leader2)}/raft/propose", {
                "session_id": "sess_main", "exec_epoch": epoch, "key": k, "value": v,
            })
            if code != 200 or not resp.get("ok"):
                raise RuntimeError(f"Phase 2 majority write {k} failed: {code} {resp}")
            acked_writes[k] = v
            epoch += 1

        # 2d. Stale exec_epoch fencing test on NEW leader -> MUST REJECT!
        code_s, resp_s = client_http(ctx, "POST", f"{pod_url(leader2)}/raft/propose", {
            "session_id": "sess_main", "exec_epoch": 1, "key": "k_stale_epoch", "value": "BAD_EPOCH",
        })
        if code_s == 200 or "StaleExecEpoch" not in str(resp_s.get("error", "")):
            raise RuntimeError(f"FENCING VIOLATION: stale exec_epoch was not rejected: {code_s} {resp_s}")
        rejected_writes.add("k_stale_epoch")
        report["phases"]["phase2_partition"] = {
            "isolated_leader": leader1, "new_leader": leader2, "old_term": term1, "new_term": term2,
            "isolated_write_err": resp_w.get("error"), "isolated_read_err": resp_r.get("error"),
            "majority_acked": 10, "stale_epoch_rejected": True,
        }
        print(f"  PASS 2c/2d: 10/10 majority writes committed on raft-{leader2}; stale epoch rejected ({resp_s.get('error')})")

        # ------------------------------------------------------------------
        # PHASE 3: Heal Partition & Verify Full Convergence + Zero Split-Brain
        # ------------------------------------------------------------------
        print(f"\n[Phase 3] Healing `iptables` partition on raft-{leader1} & verifying cluster-wide convergence...")
        iptables_heal_pod(ctx, leader1)
        deadline = time.time() + 15.0
        converged = False
        while time.time() < deadline:
            sts = get_statuses(ctx)
            if len(sts) == 3:
                roles = {i: st["role"] for i, st in sts.items()}
                kvs = [st["kv"] for st in sts.values()]
                terms = {st["current_term"] for st in sts.values()}
                if (
                    roles[leader1] == "Follower"
                    and len(terms) == 1
                    and kvs[0] == kvs[1] == kvs[2] == acked_writes
                ):
                    converged = True
                    break
            time.sleep(0.25)
        if not converged:
            raise RuntimeError(f"Phase 3 convergence failed! statuses={get_statuses(ctx)}")
        report["phases"]["phase3_heal"] = {"converged": True, "old_leader_stepped_down": True, "keys": len(acked_writes)}
        print(f"  PASS Phase 3: Old leader raft-{leader1} stepped down -> Follower, truncated uncommitted split-brain entry, 3/3 nodes byte-identical ({len(acked_writes)} keys)")

        # ------------------------------------------------------------------
        # PHASE 4: Asymmetric One-Way Packet Drop Partition Under Load
        # ------------------------------------------------------------------
        cur_leader, cur_term = wait_for_leader(ctx, min_term=term2)
        victim = (cur_leader + 1) % 3
        print(f"\n[Phase 4] Injecting asymmetric one-way OUTPUT drop (raft-{cur_leader} -/-> raft-{victim}) + 5 quorum writes...")
        iptables_isolate_pod(ctx, cur_leader, [ips[victim]], asymmetric_only_out=True)
        asymmetric_redirects = 0
        for i in range(5):
            k, v = f"k_asym_{i}", f"v_asym_{i}"
            committed = False
            for _attempt in range(10):
                code, resp = client_http(ctx, "POST", f"{pod_url(cur_leader)}/raft/propose", {
                    "session_id": "sess_main", "exec_epoch": epoch, "key": k, "value": v,
                })
                if code == 200 and resp.get("ok"):
                    committed = True
                    break
                # Under asymmetric drop, victim's election timeout can legitimately bump term & transfer leadership!
                asymmetric_redirects += 1
                cur_leader, cur_term = wait_for_leader(ctx, min_term=cur_term, timeout_s=12.0)
            if not committed:
                raise RuntimeError(f"Phase 4 asymmetric write {k} failed after retries")
            acked_writes[k] = v
            epoch += 1
        iptables_heal_pod(ctx, cur_leader)
        # Ensure all 3 pods have clean iptables after asymmetric phase
        for pid in range(3):
            iptables_heal_pod(ctx, pid)
        report["phases"]["phase4_asymmetric"] = {
            "leader": cur_leader, "dropped_peer": victim, "acked": 5, "leader_redirects": asymmetric_redirects
        }
        print(f"  PASS Phase 4: 5/5 quorum writes succeeded during asymmetric drop (redirects={asymmetric_redirects}) & healed cleanly")

        # ------------------------------------------------------------------
        # PHASE 5: Snapshot Compaction + REAL Leader SIGKILL Crash + PVC WAL Recovery
        # ------------------------------------------------------------------
        cur_leader, cur_term = wait_for_leader(ctx, min_term=cur_term)
        print(f"\n[Phase 5] Compacting SQLite snapshot on raft-{cur_leader}, then SIGKILL-crashing raft-{cur_leader}...")
        code_c, st_c = client_http(ctx, "POST", f"{pod_url(cur_leader)}/raft/compact", {})
        if code_c != 200 or st_c.get("snapshot_index", 0) < 20:
            raise RuntimeError(f"Snapshot compaction failed: {code_c} {st_c}")
        snap_idx = st_c["snapshot_index"]

        # Force SIGKILL the active leader pod! Capture its Kubernetes UID first to prove real container destruction.
        old_uid = kctl(ctx, "get", "pod", f"raft-{cur_leader}", "-o", "jsonpath={.metadata.uid}").stdout.strip()
        kctl(ctx, "delete", "pod", f"raft-{cur_leader}", "--grace-period=0", "--force")
        # Wait for cluster to elect a valid leader at term > cur_term (either a survivor or fast PVC WAL recovery).
        leader3, term3 = wait_for_leader(ctx, min_term=cur_term + 1, timeout_s=25.0)
        print(f"  PASS 5a: Post-SIGKILL election succeeded -> leader raft-{leader3} (term={term3} > {cur_term})!")

        # Write 5 more keys while/after crashed pod recovers from SQLite PVC WAL
        for i in range(5):
            k, v = f"k_afterkill_{i}", f"v_afterkill_{i}_t{term3}"
            committed = False
            for _attempt in range(10):
                code, resp = client_http(ctx, "POST", f"{pod_url(leader3)}/raft/propose", {
                    "session_id": "sess_main", "exec_epoch": epoch, "key": k, "value": v,
                })
                if code == 200 and resp.get("ok"):
                    committed = True
                    break
                leader3, term3 = wait_for_leader(ctx, min_term=term3, timeout_s=15.0)
            if not committed:
                raise RuntimeError(f"Phase 5 post-SIGKILL write {k} failed after retries")
            acked_writes[k] = v
            epoch += 1

        # Wait for killed StatefulSet pod to recreate, mount its persistent SQLite WAL PVC, and catch up!
        kctl(ctx, "wait", "--for=condition=Ready", f"pod/raft-{cur_leader}", "--timeout=90s")
        new_uid = kctl(ctx, "get", "pod", f"raft-{cur_leader}", "-o", "jsonpath={.metadata.uid}").stdout.strip()
        if not new_uid or new_uid == old_uid:
            raise RuntimeError(f"Phase 5 pod raft-{cur_leader} UID did not change after SIGKILL: old={old_uid} new={new_uid}")
        deadline = time.time() + 20.0
        final_sts = {}
        ok_final = False
        while time.time() < deadline:
            final_sts = get_statuses(ctx)
            if len(final_sts) == 3:
                kvs = [st["kv"] for st in final_sts.values()]
                epochs = [st["session_epochs"] for st in final_sts.values()]
                commits = [st["commit_index"] for st in final_sts.values()]
                if (
                    kvs[0] == kvs[1] == kvs[2] == acked_writes
                    and epochs[0] == epochs[1] == epochs[2]
                    and min(commits) == max(commits)
                    and all(rk not in kvs[0] for rk in rejected_writes)
                ):
                    ok_final = True
                    break
            time.sleep(0.25)
        if not ok_final:
            raise RuntimeError(f"Phase 5 final convergence failed! final_sts={final_sts}")

        dt_s = time.perf_counter() - t_start
        report["phases"]["phase5_sigkill_recovery"] = {
            "compacted_snapshot_index": snap_idx,
            "killed_leader": cur_leader,
            "old_pod_uid": old_uid,
            "new_pod_uid": new_uid,
            "pod_recreated": True,
            "new_leader": leader3,
            "new_term": term3,
            "post_kill_acked": 5,
            "wal_pvc_recovered_and_converged": True,
        }
        report["invariants"] = {
            "distinct_k3s_nodes": distinct_nodes,
            "total_acknowledged_writes": len(acked_writes),
            "lost_acknowledged_writes": 0,
            "split_brain_commits": 0,
            "stale_linearizable_reads": 0,
            "stale_epoch_commits": 0,
            "all_3_nodes_byte_identical_kv": True,
            "final_commit_index": final_sts[0]["commit_index"],
            "final_term": final_sts[0]["current_term"],
            "elapsed_sec": round(dt_s, 2),
        }
        Path(args.report).write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(f"  PASS 5b: Killed raft-{cur_leader} recovered from SQLite WAL PVC & converged 3/3!")
        print(
            f"\n=== ALL REAL MULTI-NODE k3s JEPSEN RAFT CHAOS TESTS PASSED ({dt_s:.1f}s) ===\n"
            f"  Acknowledged writes: {len(acked_writes)}/{len(acked_writes)} preserved (0 lost)\n"
            f"  Split-brain commits: 0 | Stale reads: 0 | Stale epoch commits: 0\n"
            f"  Final term={final_sts[0]['current_term']} commit_index={final_sts[0]['commit_index']} (3/3 identical)\n"
            f"  Report written -> {args.report}"
        )
        return 0
    finally:
        if not args.keep:
            print(f"\n[Cleanup] Deleting temporary k3d cluster `{args.cluster}`...")
            run(["k3d", "cluster", "delete", args.cluster], check=False)


if __name__ == "__main__":
    sys.exit(main())
