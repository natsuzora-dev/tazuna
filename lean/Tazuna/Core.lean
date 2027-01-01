import Tazuna.Core.Ty
import Tazuna.Core.Term
import Tazuna.Core.Domain
import Tazuna.Core.Value
import Tazuna.Core.Write
import Tazuna.Core.Give
import Tazuna.Core.Typed
import Tazuna.Core.Old
import Tazuna.Core.Spec
import Tazuna.Core.Model

/-! `Core`: the types, the terms, every built-in, the one evaluator, and a spec as data. It is the
meaning of what a spec's functions compute, and it knows nothing of states, steps, questions or
solvers. -/
