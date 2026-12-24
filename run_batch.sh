#!/bin/sh
# Production batch for Erdos #1209 (run on a 4-CPU, 8 GB cgroup).
set -u
cd "$(dirname "$0")"
run() { systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 taskset -c 0-3 "$@"; }
for N in 1000000 10000000 100000000; do
  if [ "$N" = 1000000 ]; then P0=1423; OUT=cert_1e6.bin; else P0=12000; OUT=none; fi
  TAG=$(echo "$N" | sed 's/100000000/1e8/;s/10000000/1e7/;s/1000000/1e6/')
  run ./method_a "$N" "$P0" 100000000 "$OUT" > "run_a_${TAG}.out" 2> "run_a_${TAG}.err"
  echo "A $TAG exit=$?"
  H=$(grep '^sha256_wp=' "run_a_${TAG}.out" | cut -d= -f2)
  if [ "$OUT" = none ]; then run ./method_b "$N" 100000000 none "$H" > "run_b_${TAG}.out" 2> "run_b_${TAG}.err"; echo "B $TAG exit=$?"
  else run ./method_b "$N" 100000000 "$OUT" "$H" > "run_b_${TAG}.out" 2> "run_b_${TAG}.err"; echo "B $TAG exit=$?"; fi
done
echo ALL_DONE
