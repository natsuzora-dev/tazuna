import Tazuna.Linter.PartialDef
import Tazuna.Linter.SilentDefault
import Tazuna.Linter.OneWriter

/-! tazuna's own linters, one file per rule under `Tazuna/Linter/` (Mathlib's layout). Every module imports this one
through the modules without other tazuna imports, which `#check_tazuna_axioms` checks, so each rule runs on every
module during `lake build`, and `--wfail` turns its warnings into errors. -/
