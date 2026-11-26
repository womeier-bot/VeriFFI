From CertiRocq.Plugin Require Import CertiRocq.
Require Import VeriFFI.examples.uint63nat.prog.

CertiRocq Compile -build_dir "examples/uint63nat/" -file "prog" prog.
CertiRocq Generate Glue -build_dir "examples/uint63nat" -file "glue" [ nat ].
