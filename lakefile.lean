import Lake
open Lake DSL

package hfm

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "db584cd6d46c92f209a44c0f1c829460d327499d"

lean_lib HFM where
  globs := #[.submodules `HFM]

lean_lib V3 where
  globs := #[.submodules `V3]

lean_lib V3Local where
  globs := #[.submodules `V3Local]

@[default_target]
lean_lib RVP where
  roots := #[`PaperDetails, `Theorem11, `Page44, `Action41, `Steps45,
             `Coordinates, `Main, `Verification]
