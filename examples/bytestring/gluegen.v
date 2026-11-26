From CertiRocq.Plugin Require Import CertiRocq.
Require Import String.
Require Import VeriFFI.examples.bytestring.prog.

CertiRocq Compile -build_dir "examples/bytestring/" -file "prog" prog.
CertiRocq Generate Glue -build_dir "examples/bytestring" -file "glue"
  [ unit, nat, bool, string, C.MI ].
