import Lake
open Lake DSL

package graphFormalization where

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "b6c608e112278978df2386807c19570efaced17f"

@[default_target]
lean_lib GraphFormalization where
  roots := #[`GraphFormalization]
  globs := #[.submodules `GraphFormalization]
