#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
wc=$(realpath "${WASMCOMPONENTS:?set WASMCOMPONENTS to the pinned wasmcomponents checkout}")
make -C "$wc" rocq
python3 - "$wc" <<'PY'
import sys
from pathlib import Path
sys.path.insert(0, str(Path(sys.argv[1]) / "testing"))
from generate_certirocq_bytes import render
for fixture, module in [("negb","Binary"), ("plus1","Plus1Binary")]:
    if Path(f"wasm/{module}.v").read_text() != render(Path(f"wasm/{fixture}/rocq-{fixture}.comp.wasm").read_bytes()):
        sys.exit(f"{fixture}: component byte list differs from the binary")
if Path("wasm/Plus1Backend.v").read_text() != render(Path("wasm/plus1/rocq-plus1.wasm").read_bytes()):
    sys.exit("plus1: compiled core byte list differs from the binary")
PY
flags=(-Q "$wc/theories" wasmcomponents -Q library VeriFFI.library -Q wasm VeriFFI.wasm)
for file in library/reification.v wasm/{Binary,Plus1Binary,Plus1Backend,Contracts,UnaryShell,Plus1Roundtrip}.v; do
  rocq compile "${flags[@]}" "$file"
done
rocq check -silent "${flags[@]}" VeriFFI.wasm.Plus1Roundtrip
for target in negb:Negation plus1:Plus1; do
  dir=wasm/${target%:*}
  mod=${target#*:}
  (cd "$dir" && rocq compile interface.v && rocq compile impl.v)
  rocq compile "${flags[@]}" -Q "$dir" '' "wasm/$mod.v"
  rocq check -silent "${flags[@]}" -Q "$dir" '' "VeriFFI.wasm.$mod"
done
