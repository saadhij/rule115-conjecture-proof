#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
compiler="$(elan which lean)"
checker="$(elan which leanchecker)"
"$compiler" --version
lake build Rule115
modules=(Physical Tree Words ColorMoves Scan Tape Initial Arithmetic Conjecture)
for module in "${modules[@]}"; do
  lake env "$checker" --verbose "$module"
done
lake env "$compiler" -DwarningAsError=true Conjecture.lean
echo "All nine modules compiled and passed kernel replay."
