(** Target-independent part of VeriFFI function/constructor descriptions. *)
Local Notation " ( x ; p ) " := (existT _ x p).
Set Asymmetric Patterns.
(* The type to represent a constructor in an inductive data type.
   The name [reified] stands for "reified inductive constructor".
   Notice how this type uses Gallina binders,
   it is a weak HOAS description of the constructor. *)
(* What other examples of cls are there? *)
Inductive reified (ann : Type -> Type) : Type :=
(* the type parameters in parametric polymorphism, isn't represented immediately in memory,
but the possibility for representation is needed later, e.g., A in [list A] *)
 | TYPEPARAM : (forall (A : Type) `{ann A}, reified ann) -> reified ann
 (* dependent argument, represented in memory, e.g. in positive_nat_list *)
 | ARG : forall (A : Type) `{ann A}, (A -> reified ann) -> reified ann
(* the end type, e.g., list X for cons : forall X, X -> list X -> **list X** *)
 | RES : forall (A : Type) `{ann A}, reified ann.

(* Makes nested sigmas (i.e. dependent tuples) of all the arguments. *)
Fixpoint args {cls : Type -> Type} (c : reified cls) : Type :=
  match c with
  | TYPEPARAM f => {A : Type & {H : cls A & args (f A H)}}
  | ARG A H f => {a : A & args (f a)}
  | RES _ _ => unit
  end.

(* Instance of result type *)
Fixpoint result {cls : Type -> Type} (c : reified cls) (xs : args c) : {A : Type & cls A} :=
  match c as l return (args l -> {A : Type & cls A}) with
  | TYPEPARAM f => fun P => let '(a; (h; rest)) := P in result (f a h) rest
  | ARG A H f => fun P => let '(a; rest) := P in result (f a) rest
  | RES A H => fun _ => (A; H)
  end xs.

(* Makes a Coq level constructor type from a [reified], with the new type
   taking a nested dependent tuple instead of curried arguments. *)
Definition reflect {cls : Type -> Type} (c : reified cls) : Type :=
  forall (P : args c),
  projT1 (result c P).
