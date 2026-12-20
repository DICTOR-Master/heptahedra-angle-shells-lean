#!/usr/bin/env bash
set -euo pipefail

# Build the library in dependency order (scripts/modules.txt): first the light modules together (first line), then
# the term modules one at a time (one per line), then the rest (Challenge, Solution).
# The term modules are decided by the kernel and are heavy: the largest, HeptaGnomon.Terms.D13, needs about
# 18 GB of memory. `lake build` alone would start several of them side by side.
repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"
total=$(wc -l < scripts/modules.txt)
count=0
while IFS= read -r modules; do
  count=$((count + 1))
  start=$(date +%s)
  # shellcheck disable=SC2086
  lake build $modules
  echo "PROGRESS $count/$total ${modules##* } $(( $(date +%s) - start ))s"
done < scripts/modules.txt
lake build
