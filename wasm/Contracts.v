(** WasmCert instance of the independent target contract. *)
From VeriFFI.library Require Export target_contract.
From Wasm Require Import interpreter_ctx.
Section Wasm.
Context `{host_function_class} `{Memory}.
Definition wasm_rep := @representation value store_record (list value).
End Wasm.
