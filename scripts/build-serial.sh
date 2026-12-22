#!/usr/bin/env bash
set -euo pipefail

# Build the library in dependency order (scripts/modules.txt): first the light modules together (first line), then
# the term modules one at a time (one per line), then the rest (Challenge, Solution).
# The term modules are decided by the kernel (the largest, HeptaGnomon.WTerms.D13, needs about 12 GB, see README.md);
# they import one another in a chain, and this script also prints the time of each.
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
