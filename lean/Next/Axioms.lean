import Tazuna.Trust
import Next.All

/-! The whole-program checks of the engine: its trusted base is Lean's kernel, compiler and library,
and nothing it declares adds to it. The modules of the engine it replaces are checked by
`Tazuna.Axioms` and skipped here; this is the one module that reads both. -/

#check_tazuna_axioms except Tazuna
#check_tazuna_links Next.All
#check_tazuna_writes Next.All
