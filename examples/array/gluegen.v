From CertiRocq.Plugin Require Import CertiRocq.
Require Import VeriFFI.examples.array.prog.

CertiRocq Compile -build_dir "examples/array/" -file "prog" prog.
CertiRocq Generate Glue -build_dir "examples/array" -file "glue" [ option, nat, C.MI ].
