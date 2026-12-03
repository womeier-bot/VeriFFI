(** Interpret VeriFFI's reified source functions at a Wasm component boundary.
    The implementation of [runs] supplies the target operational semantics.
    The witness is a real terminating run, not partial correctness on success. *)
From VeriFFI.library Require Export reification.
From Wasm Require Import interpreter_ctx.
Section Contract.
Context `{host_function_class} `{Memory}.

Record wasm_rep (A : Type) := {
  lower_argument : A -> value;
  ok_rep : store_record -> list value -> A -> Prop
}.

Fixpoint flat_arguments (sig : reified wasm_rep) : args sig -> list value :=
  match sig return args sig -> list value with
  | @TYPEPARAM _ k => fun x => match x with existT A (existT r rest) =>
      flat_arguments (k A r) rest end
  | @ARG _ A r k => fun x => match x with existT a rest =>
      cons (lower_argument A r a) (flat_arguments (k a) rest) end
  | @RES _ _ _ => fun _ => nil
  end.
Variable sig : reified wasm_rep.
Variable source : reflect sig.
Variable runs : list value -> store_record -> list value -> Prop.

Definition export_contract :=
  forall a : args sig, exists final raw,
    runs (flat_arguments sig a) final raw /\
    ok_rep _ (projT2 (reification.result sig a)) final raw (source a).
End Contract.
