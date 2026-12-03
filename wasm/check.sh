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
if Path("wasm/Binary.v").read_text() != render(Path("wasm/negb/rocq-negb.comp.wasm").read_bytes()):
    sys.exit("Component byte list differs from the binary")
PY
(cd wasm/negb && rocq compile interface.v && rocq compile impl.v)
flags=(-Q "$wc/theories" wasmcomponents -Q library VeriFFI.library
       -Q wasm VeriFFI.wasm -Q wasm/negb '')
for file in library/reification.v wasm/{Binary,Contracts,Negation}.v; do
  rocq compile "${flags[@]}" "$file"
done
rocq check -silent "${flags[@]}" VeriFFI.wasm.Negation
