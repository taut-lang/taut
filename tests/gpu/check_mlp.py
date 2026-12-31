"""Run identical Taut sources in JIT and AOT. Use --expect cuda for NVIDIA acceptance."""

import argparse
import os
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--expect", choices=["cpu", "metal", "cuda", "auto"], required=True
    )
    parser.add_argument("--taut", type=Path, default=ROOT / "target/release/taut")
    args = parser.parse_args()
    cli = args.taut.resolve()
    is_stage3 = "tautc" in cli.name
    with tempfile.TemporaryDirectory() as tmp:
        # Use a fresh per-run cache directory so Stage-3 `tautc` shares verified
        # fine-grained `taut-gpu` artifacts across JIT/AOT and both examples
        # without stale cross-run state (Stage-0 keeps `TAUT_NO_CACHE=1`).
        env = dict(
            os.environ,
            TAUT_PRINT_STATS="1",
            TAUT_CACHE_DIR=str(Path(tmp) / "cache"),
        )
        if not is_stage3:
            env["TAUT_NO_CACHE"] = "1"
            env["TAUT_NO_DISK_CACHE"] = "1"
        else:
            env.pop("TAUT_NO_CACHE", None)
            env.pop("TAUT_NO_DISK_CACHE", None)
        for name in ["linear_relu", "two_layer_mlp"]:
            src = ROOT / "examples/gpu" / (name + ".taut")
            binary = Path(tmp) / name
            jit = subprocess.check_output(
                [cli, "run", "--allow-partial-coverage", "--backend", "kova", src], cwd=ROOT, text=True, env=env
            )
            subprocess.run(
                [cli, "build", "--allow-partial-coverage", "--backend", "kova", src, "--opt", "O2", "-o", binary],
                cwd=ROOT,
                env=env,
                check=True,
            )
            aot = subprocess.check_output([binary], env=env, text=True)
            observed = []
            for label, out in [("JIT", jit), ("AOT", aot)]:
                result = [
                    int(line) for line in out.splitlines() if line in ("0", "1", "2")
                ]
                if (
                    len(result) != 1
                    or "main() => 0" not in out
                    or "live_objects=0" not in out
                ):
                    raise RuntimeError(f"{name} {label}: {out}")
                actual = ["cpu", "metal", "cuda"][result[0]]
                if args.expect not in ("auto", actual):
                    raise RuntimeError(
                        f"{name} {label}: expected {args.expect}, got {actual}"
                    )
                observed.append(actual)
                print(
                    f"{name} {label}: {actual}; numerical oracle, strict policy and RC passed"
                )
            if observed[0] != observed[1]:
                raise RuntimeError(f"backend mismatch: {observed}")


if __name__ == "__main__":
    main()
