# Target-independent VeriFFI contracts

From this directory, `rocq makefile -f _RocqProject -o Makefile.rocq` then
`make -f Makefile.rocq` builds just the core. The dependency list contains
neither VST nor WasmCert. Existing C proofs keep their VST/C heap model.

An interpretation supplies the target argument carrier, final state and raw
return type, and for each source type a lowering function and a relation on
returned values. To use the contract with Rust, instantiate `runs` with the
chosen Rust semantics (or a proved translation into that semantics), and use
its heap and ownership invariants in `ok_rep`. For Rust *compiled to Wasm*,
use the Wasm instance to reason about the binary; connecting it to Rust source
requires an additional refinement argument.

This minimal contract handles total argument lowering and successful
terminating calls. It does not by itself establish aliasing, lifetime safety
or panic behavior. `wasm/Contracts.v` is the WasmCert instantiation used by
the compiled component examples.

From the repository root, `nix build .#core` builds the target-independent
library and `nix build .#wasm` builds its WasmCert instance.
`nix develop` adds the nixpkgs CertiRocq release **0.9.1+9.1**.
`nix build .#checks.x86_64-linux.release` compiles a file that imports the
released plugin and the installed Wasm contracts together. These outputs do
not build the legacy VST/C verification development.
