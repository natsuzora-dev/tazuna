import Lean
import Tazuna.Linter

/-! Tables of an enumeration's constructors, which output kinds and check's findings print by name. -/

open Lean Elab Command

/-- `T.all`, the constructors of the enumeration `n` in declaration order, and `T.mem_all`, that every value is among them;
the constructors' names, for `enum_table`. -/
def enumList (t : Syntax) : CommandElabM (Name × Array Name) := do
  let n ← liftCoreM <| realizeGlobalConstNoOverload t
  let some (.inductInfo i) := (← getEnv).find? n | throwError "{n} is no inductive type"
  let ty := mkIdent (`_root_ ++ n)
  let all := mkIdent (`_root_ ++ n ++ `all)
  let ctors := i.ctors.toArray.map fun c => mkIdent (`_root_ ++ c)
  elabCommand (← `(def $all : List $ty := [$ctors,*]))
  elabCommand (← `(theorem $(mkIdent (`_root_ ++ n ++ `mem_all)) (k : $ty) : k ∈ $all := by cases k <;> simp [$all:ident]))
  return (n, i.ctors.toArray)

/-- `enum_list T` defines, for an enumeration `T`, `T.all`, its constructors in declaration order, and `T.mem_all`, that
every value is among them. -/
elab "enum_list " t:ident : command => discard <| enumList t

/-- `enum_table T` defines `T.all` and `T.mem_all` as `enum_list` does, and `T.name`, each constructor's name. -/
elab "enum_table " t:ident : command => do
  let (n, ctors) ← enumList t
  let alts ← ctors.mapM fun c =>
    `(Lean.Parser.Term.matchAltExpr| | $(mkIdent (`_root_ ++ c)):ident => $(Syntax.mkStrLit c.getString!))
  elabCommand (← `(def $(mkIdent (`_root_ ++ n ++ `name)) : $(mkIdent (`_root_ ++ n)) → String $alts:matchAlt*))

/-- `ctor_names T` defines, for an inductive type `T` with at most one index, `T.ctorNames`, its constructors' names in
declaration order, and `T.ctorName`, the name of a value's constructor. -/
elab "ctor_names " t:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverload t
  let some (.inductInfo i) := (← getEnv).find? n | throwError "{n} is no inductive type"
  let names := i.ctors.toArray.map fun c => Syntax.mkStrLit c.getString!
  elabCommand (← `(def $(mkIdent (`_root_ ++ n ++ `ctorNames)) : List String := [$names,*]))
  let alts ← i.ctors.toArray.mapM fun c =>
    `(Lean.Parser.Term.matchAltExpr| | $(mkIdent (`_root_ ++ c)):ident .. => $(Syntax.mkStrLit c.getString!))
  if i.numIndices == 0 then
    elabCommand (← `(def $(mkIdent (`_root_ ++ n ++ `ctorName)) : $(mkIdent (`_root_ ++ n)) → String $alts:matchAlt*))
  else if i.numIndices == 1 then
    elabCommand (← `(def $(mkIdent (`_root_ ++ n ++ `ctorName)) {ix : _} : $(mkIdent (`_root_ ++ n)) ix → String $alts:matchAlt*))
  else throwError "{n} has more than one index"
