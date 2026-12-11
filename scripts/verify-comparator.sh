#!/usr/bin/env bash
set -euo pipefail

project_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$project_root"

python3 scripts/update-challenge.py --check

command -v bwrap >/dev/null
lean_prefix=$(lean --print-prefix)
for executable in leanchecker leanexport nanoda_bin con-ron; do
  if [[ ! -x "$lean_prefix/bin/$executable" ]]; then
    printf 'The pinned Lean toolchain does not provide %s\n' "$executable" >&2
    exit 1
  fi
done

scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
runner_config="$scratch/comparator.json"

# Palomar supplies its independent kernels when it runs the comparator.
python3 - comparator.json "$runner_config" "$lean_prefix" <<'PY'
import json
from pathlib import Path
import sys

source, destination, lean_prefix = map(Path, sys.argv[1:])
config = json.loads(source.read_text(encoding="utf-8"))
config["external_kernels"] = {
    "nanoda": [str(lean_prefix / "bin" / "nanoda_bin")],
    "con-ron": [str(lean_prefix / "bin" / "con-ron"), "--jobs=2"],
}
destination.write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
PY

python3 scripts/export-canonical-challenge.py "$lean_prefix" "$scratch"
lake comparator --config "$runner_config" --challenge-from-export "$scratch/challenge.jsonl"
