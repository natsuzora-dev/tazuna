import Lean
import Tazuna.Linter

/-! Tables of an enumeration's constructors, which output kinds and check's findings print by name. -/

open Lean Elab Command

/-- `enum_table T` defines, for an enumeration `T`, `T.all`, its constructors in declaration order; `T.mem_all`, that
every value is among them; and `T.name`, each constructor's name. -/
elab "enum_table " t:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverload t
  let some (.inductInfo i) := (← getEnv).find? n | throwError "{n} is no inductive type"
  let ty := mkIdent (`_root_ ++ n)
  let all := mkIdent (`_root_ ++ n ++ `all)
  let ctors := i.ctors.toArray.map fun c => mkIdent (`_root_ ++ c)
  elabCommand (← `(def $all : List $ty := [$ctors,*]))
  elabCommand (← `(theorem $(mkIdent (`_root_ ++ n ++ `mem_all)) (k : $ty) : k ∈ $all := by cases k <;> simp [$all:ident]))
  let alts ← i.ctors.toArray.mapM fun c =>
    `(Lean.Parser.Term.matchAltExpr| | $(mkIdent (`_root_ ++ c)):ident => $(Syntax.mkStrLit c.getString!))
  elabCommand (← `(def $(mkIdent (`_root_ ++ n ++ `name)) : $ty → String $alts:matchAlt*))
