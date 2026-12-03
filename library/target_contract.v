(** Target-independent interpretation of a reified function signature.
    [Arg] is the target representation of one argument (possibly a bundle).
    [State] and [Raw] describe a final state and a return value. *)
From VeriFFI.library Require Export reification.
Section Target.
Context {Arg State Raw : Type}.
Record representation (A : Type) := {
  lower_argument : A -> Arg;
  ok_rep : State -> Raw -> A -> Prop
}.

Fixpoint flat_arguments (sig : reified representation) : args sig -> list Arg :=
  match sig return args sig -> list Arg with
  | @TYPEPARAM _ k => fun x => match x with existT _ A (existT _ r rest) =>
      flat_arguments (k A r) rest end
  | @ARG _ A r k => fun x => match x with existT _ a rest =>
      cons (lower_argument A r a) (flat_arguments (k a) rest) end
  | @RES _ _ _ => fun _ => nil
  end.

(** The target supplies [runs], typically closed over an entry point and
    initial state. This is existence of a terminating, correctly represented
    result; a nondeterministic target needs a separate all-outcomes property. *)
Definition export_contract (sig : reified representation) (source : reflect sig)
    (runs : list Arg -> State -> Raw -> Prop) :=
  forall a : args sig, exists final raw,
    runs (flat_arguments sig a) final raw /\
    ok_rep _ (projT2 (reification.result sig a)) final raw (source a).
End Target.
