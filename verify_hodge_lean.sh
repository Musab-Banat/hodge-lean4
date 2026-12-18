#!/usr/bin/env bash
set -euo pipefail

TARGETS=("$@")
if [ ${#TARGETS[@]} -eq 0 ]; then
  TARGETS=(Hodge/PureHodgeStructure.lean Hodge/HardLefschetzSL2.lean Hodge/WeilMumfordObstruction.lean)
fi

for f in "${TARGETS[@]}"; do
  [ -f "$f" ] || { echo "ERROR: Missing $f" >&2; exit 1; }
  if grep -En '\b(sorry|admit)\b|^\s*axiom\b' "$f"; then
    echo "FAIL: Forbidden keyword in $f" >&2
    exit 1
  fi
done

for f in "${TARGETS[@]}"; do
  lake env lean -DwarningAsError=true "$f"
done

echo "ALL GATES PASSED."
