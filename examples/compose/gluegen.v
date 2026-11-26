From CertiRocq.Plugin Require Import CertiRocq.
Require Import VeriFFI.examples.compose.prog.

CertiRocq Compile -build_dir "examples/compose/" -file "prog" prog.
CertiRocq Generate Glue -build_dir "examples/compose" -file "glue" [ ].
