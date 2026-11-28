#!/usr/bin/env bash
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")"
prefix="$(lean --print-prefix)"
config="$(mktemp -t rule115-comparator.XXXXXXXX)"
trap 'rm -f -- "$config"' EXIT

# Palomar registers its kernel in a protected copy of the submitted config.
python3 - "$prefix" "$config" <<'PY'
import json
from pathlib import Path
import sys

prefix, output = map(Path, sys.argv[1:])
config = json.loads(Path("comparator.json").read_text(encoding="utf-8"))
config["external_kernels"] = {
    "nanoda": [str(prefix / "bin" / "nanoda_bin")],
    "con-ron": [str(prefix / "bin" / "con-ron"), "--jobs=2", "--verified"],
}
output.write_text(json.dumps(config), encoding="utf-8")
PY

lean --version
lake build
lake comparator --config "$config"
