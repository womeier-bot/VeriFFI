# VeriFFI Wasm target prototype

[`verified_component`](Negation.v) proves that, for **every Boolean input on
a fresh instance**, the generated `negb` component's adapter and compiled
closure execute by WasmCert reduction to a pointer whose final memory contains
`ok (Impl.negb b)`. This is a terminating-run theorem. It covers the actual
table call and the generated result stores. Both branches are discharged by
certified evaluation; fuel 500 suffices. No foreign closure behavior is assumed.

[`Contracts.v`](Contracts.v) instantiates VeriFFI's reified `ARG`/`RES`
signature with a Wasm representation. It lowers typed arguments and relates
raw returned values in the final store to the reflected Gallina function.
The shared `reified`, `args`, `result` and `reflect` definitions were factored
out of `library/meta.v`, allowing this target to build without the C heap model.

The proof parses **the committed component bytes**, checks the exact ordered
shell modulo custom sections, and instantiates the two parsed modules by
resolving the adapter's imports against backend exports. The shell's type-only
imports are taken at their declared types. Linking is specialized to this
shell; this is translation validation for one artifact, not a proof of the
compiler or adapter generator, repeated calls, or the upstream C target.

## Reproduce

With Rocq 9.1.1 and the WasmCert dependencies of
[wasmcomponents at 58a8647](https://github.com/womeier-bot/wasmcomponents/tree/58a8647d1d4594effb7004ceb8d36c24e43ddd94):

```sh
WASMCOMPONENTS=/path/to/wasmcomponents bash wasm/check.sh
```

This compares `Binary.v` with `rocq-negb.comp.wasm`, builds the proof and runs
the kernel checker. To independently regenerate the artifacts, use
[componentize-formal at 499326e](https://github.com/womeier/componentize-formal/tree/499326eb769131c9e905bdaa29fa09dddaf44d27)
and its pinned CertiRocq compiler:

```sh
gen=$(nix build /path/to/componentize-formal#componentize-formal --no-link --print-out-paths)
"$gen/bin/componentize-formal" generate --config "$PWD/wasm/negb/component.toml"
nix develop /path/to/componentize-formal --command make -B -C wasm/negb
git diff --exit-code -- wasm/negb
WASMCOMPONENTS=/path/to/wasmcomponents bash wasm/check.sh
```

`negb/extraction.v` compiles the very `Impl.negb` used in the theorem.
The generated Makefile embeds that emitted backend and `adapter.wat` into
`component.wat`; the Wasm proof environment and compiler environment can use
different OCaml builds.

## Primitive integers

[`Plus1.v`](Plus1.v) checks a second generated component using
`Uint63.int -> Uint63.int` at source and `u64 -> result<u64,error>` at the
component boundary. The source addition theorem is universal. The compiled
closure and glue proofs cover inputs 0, 42, 2^32 and 2^63-1 (wrap to zero);
separate adapter proofs cover range rejection at 2^63 and 2^64-1. Unlike
the Boolean domain, these cases do not exhaust the input type.

[`Plus1Roundtrip.v`](Plus1Roundtrip.v) computes both parses and proves the
embedded module AST equals that of the standalone CertiRocq output. It also
proves `parse(print(m)) = Some m` for this backend. `check.sh` compares both
Rocq byte lists with their respective binary files before checking the proofs.
Use `plus1` in place of `negb` in the regeneration commands above.
