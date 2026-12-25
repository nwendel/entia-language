import Lake
open Lake DSL

package entia where

@[default_target]
lean_lib Entia where

/-- The reference state checker as a program (see `Main.lean`). -/
@[default_target]
lean_exe «entia-ref» where
  root := `Main
