import Lean
import Tazuna.Linter

open Lean Elab Command

def enumList (t : Syntax) (withMem : Bool := true) : CommandElabM (Name × Array Name) := do
  let n ← liftCoreM <| realizeGlobalConstNoOverload t
  let some (.inductInfo i) := (← getEnv).find? n | throwError "{n} is no inductive type"
  let ty := mkIdent (`_root_ ++ n)
  let all := mkIdent (`_root_ ++ n ++ `all)
  let ctors := i.ctors.toArray.map fun c => mkIdent (`_root_ ++ c)
  elabCommand (← `(def $all : List $ty := [$ctors,*]))
  if withMem then
    elabCommand (← `(theorem $(mkIdent (`_root_ ++ n ++ `mem_all)) (k : $ty) : k ∈ $all := by cases k <;> simp [$all:ident]))
  return (n, i.ctors.toArray)

/-- `enum_list T` defines, for an enumeration `T`, `T.all`, its constructors in declaration order, and `T.mem_all`, that
every value is among them. -/
elab "enum_list " t:ident : command => discard <| enumList t

def enumTable (t : Syntax) (withMem : Bool := true) : CommandElabM Unit := do
  let (n, ctors) ← enumList t withMem
  let alts ← ctors.mapM fun c =>
    `(Lean.Parser.Term.matchAltExpr| | $(mkIdent (`_root_ ++ c)):ident => $(Syntax.mkStrLit c.getString!))
  elabCommand (← `(def $(mkIdent (`_root_ ++ n ++ `name)) : $(mkIdent (`_root_ ++ n)) → String $alts:matchAlt*))

/-- `enum_table T` defines `T.all` and `T.mem_all` as `enum_list` does, and `T.name`, each constructor's name. -/
elab "enum_table " t:ident : command => enumTable t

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

/-- `ctor_tags T` defines, for an inductive type `T` with no index (its parameters implicit in `T.tag`), the enumeration `T.Tag` of its constructors, by the
same names, with `enum_table`'s `T.Tag.all` (but no `mem_all`) and `T.Tag.name`, and `T.tag`, a value's constructor. A match on `T.Tag`
names every constructor once, so a table keyed by it misses none and names none `T` lacks. -/
elab "ctor_tags " t:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverload t
  let some (.inductInfo i) := (← getEnv).find? n | throwError "{n} is no inductive type"
  if i.numIndices != 0 then throwError "{n} has an index"
  let tag := mkIdent (`_root_ ++ n ++ `Tag)
  let ctors ← i.ctors.toArray.mapM fun c =>
    `(Lean.Parser.Command.ctor| | $(mkIdent (Name.mkSimple c.getString!)):ident)
  elabCommand (← `(inductive $tag:ident where $ctors:ctor* deriving DecidableEq))
  enumTable tag (withMem := false)
  let alts ← i.ctors.toArray.mapM fun c =>
    `(Lean.Parser.Term.matchAltExpr| | $(mkIdent (`_root_ ++ c)):ident .. =>
      $(mkIdent (`_root_ ++ n ++ `Tag ++ Name.mkSimple c.getString!)):ident)
  let ps := (List.range i.numParams).toArray.map fun k => mkIdent (Name.mkSimple s!"p{k}")
  let bs ← ps.mapM fun p => `(Lean.Parser.Term.bracketedBinderF| {$p:ident})
  elabCommand (← `(def $(mkIdent (`_root_ ++ n ++ `tag)) $bs:bracketedBinder* : $(mkIdent (`_root_ ++ n)) $ps* → $tag
    $alts:matchAlt*))
