From CertiRocq.Plugin Require Import CertiRocq.
Require Import ZArith.
Require Import VeriFFI.examples.uint63z.prog.

CertiRocq Compile -build_dir "examples/uint63z/" -file "prog" prog.
CertiRocq Generate Glue -build_dir "examples/uint63z" -file "glue" [ Z ].
