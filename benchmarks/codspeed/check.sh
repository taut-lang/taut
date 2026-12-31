#!/bin/sh
set -eu

repo=$(CDPATH='' cd -- "$(dirname -- "$0")/../.." && pwd)
compiler="${TAUT_BIN:-$repo/target/release/taut}"
source_file="$repo/packages/taut-kernel/farkas.taut"
unset TAUT_NO_CACHE TAUT_NO_DISK_CACHE

run_check() {
    mode="$1"
    workdir="$2"
    prof="$workdir/codspeed_profile_${mode}.json"
    rm -f -- "$prof"
    out=$(cd "$workdir" && "$compiler" check --profile-json "$prof" "$source_file")
    pass_line=$(printf '%s\n' "$out" | grep -m1 '^PASS ' || printf '%s\n' "$out" | head -n 1)
    hits=$(sed -n 's/.*"cache_hits":\([0-9]*\).*/\1/p' "$prof" | head -n 1)
    misses=$(sed -n 's/.*"cache_misses":\([0-9]*\).*/\1/p' "$prof" | head -n 1)
    hits="${hits:-0}"
    misses="${misses:-0}"
    if [ "$misses" -eq 0 ] && [ "$hits" -gt 0 ]; then
        cache_tag="HIT"
    else
        cache_tag="MISS"
    fi
    printf '%s cache=%s (hits=%s, misses=%s)\n' "$pass_line" "$cache_tag" "$hits" "$misses"
}

case "${1:-}" in
    cold)
        workdir=$(mktemp -d)
        trap 'rm -rf -- "$workdir"' EXIT
        if [ -z "${TAUT_CACHE_DIR:-}" ]; then
            export TAUT_CACHE_DIR="$workdir/cache"
        fi
        run_check cold "$workdir"
        ;;
    warm)
        workdir="$repo/target/codspeed/warm"
        mkdir -p "$workdir"
        if [ -z "${TAUT_CACHE_DIR:-}" ]; then
            export TAUT_CACHE_DIR="$workdir/cache"
        fi
        run_check warm "$workdir"
        ;;
    *)
        echo "usage: $0 cold|warm" >&2
        exit 2
        ;;
esac
