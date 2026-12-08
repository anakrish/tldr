#!/usr/bin/env bash
# Side-by-side benchmarks: tldr (src/bin/bench.rs) vs junco (junco-side `bench` mode).
# Builds both (release), generates every workload once into target/bench/*.wl, replays each file
# in a fresh tldr process and a fresh junco process per junco engine, and writes BENCH.md.
# Usage: ./bench.sh [workload-filter-regex]
set -euo pipefail
cd "$(dirname "$0")"
export CARGO_TARGET_DIR="$PWD/target"
cargo build --release --quiet --bin bench
cargo build --release --quiet --manifest-path junco-side/Cargo.toml 2>/dev/null
B=target/bench
mkdir -p "$B"
rm -f "$B"/*.wl "$B"/*.out
# junco's own lock-policy history generator (fuzz/src/lib.rs granted_history), seed as in its bench.
target/release/junco-side genlock 11400714819323198485 65536 > "$B/lock-history.txt"
target/release/bench gen "$B" "$B/lock-history.txt"
filter="${1:-.}"
for wl in "$B"/*.wl; do
  stem=$(basename "$wl" .wl)
  [[ "$stem" =~ $filter ]] || { rm -f "$wl"; continue; }
  timeout 300 target/release/bench run "$wl" > "$B/$stem.tldr.out" || echo "engine=tldr error=timeout_or_crash" > "$B/$stem.tldr.out"
  for e in $(sed -n '2s/^; engines //p' "$wl"); do
    timeout 300 target/release/junco-side bench "$wl" "$e" > "$B/$stem.junco-$e.out" \
      || echo "engine=junco-$e error=timeout_or_crash" > "$B/$stem.junco-$e.out"
  done
  echo "done $stem" >&2
done
{
  target/release/bench report "$B"
  echo "Machine: $(uname -srm), $(nproc) CPUs, $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2- | sed 's/^ //'). Run: $(date -u +%FT%TZ)."
} > BENCH.md
echo "wrote BENCH.md" >&2
