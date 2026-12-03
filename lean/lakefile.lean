import Lake
open Lake DSL

package keiper_li_run_torus where
  leanOptions := #[⟨`autoImplicit, false⟩]

-- Same pins as the sign-runs paper's Lean directory (Mathlib v4.36.0, LeanCert v4.36.0), see lake-manifest.json.
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"
require leancert from git "https://github.com/alerad/leancert" @ "v4.36.0"

-- The pilot is plain Lean (no Mathlib import), so its kernel cost is measured alone.
@[default_target] lean_lib KeiperLiRunTorus
