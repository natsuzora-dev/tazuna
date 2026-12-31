import Next.Core.Ty
import Next.Core.Term
import Next.Core.Domain
import Next.Core.Value
import Next.Core.Write
import Next.Core.Give
import Next.Core.Typed
import Next.Core.Old
import Next.Core.Spec
import Next.Core.Model

/-! `Core`: the types, the terms, every built-in, the one evaluator, and a spec as data. It is the
meaning of what a spec's functions compute, and it knows nothing of states, steps, questions or
solvers. -/
