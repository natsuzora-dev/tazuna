import Lean.Data.Json.Parser
import Tazuna.Linter

/-! Gleam's syntax as it was written: the names are the author's, and nothing is known of what they
mean. The other side of it is `next/gleam/src/tazuna/internal/syntax.gleam`, which writes what glance
read; `Module.ofJson` reads that. -/

namespace Tazuna.Syntax

/-- Where something stands in its module's text, in bytes. -/
structure Span where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable

inductive TypeExpr where
  | named (at_ : Span) (module : Option String) (name : String) (args : List TypeExpr)
  | tuple (at_ : Span) (items : List TypeExpr)
  | fn (at_ : Span) (takes : List TypeExpr) (gives : TypeExpr)
  | var (at_ : Span) (name : String)
  | hole (at_ : Span)
  deriving Inhabited

/-- An argument, or a pattern for one. `short` is `label:`, which stands for `label: label`. -/
inductive Field (α : Type) where
  | item (x : α)
  | label (at_ : Span) (name : String) (x : α)
  | short (at_ : Span) (name : String)
  deriving Inhabited

inductive Pattern where
  | any (at_ : Span)
  | var (at_ : Span) (name : String)
  | int (at_ : Span) (text : String)
  | string (at_ : Span) (text : String)
  | tuple (at_ : Span) (items : List Pattern)
  | list (at_ : Span) (items : List Pattern) (tail : Option Pattern)
  | as (at_ : Span) (inner : Pattern) (name : String)
  /-- `spread` says that it ends in `..` -/
  | ctor (at_ : Span) (module : Option String) (name : String) (args : List (Field Pattern)) (spread : Bool)
  | float (at_ : Span)
  | bits (at_ : Span)
  /-- `"a" <> rest` -/
  | prefix (at_ : Span)
  deriving Inhabited

/-- The operators, named by how they are written. -/
abbrev Operator := String

mutual

inductive Expr where
  | int (at_ : Span) (text : String)
  | float (at_ : Span)
  | string (at_ : Span) (text : String)
  | var (at_ : Span) (name : String)
  | negate (at_ : Span) (x : Expr)
  | not (at_ : Span) (x : Expr)
  | block (at_ : Span) (body : List Stmt)
  | tuple (at_ : Span) (items : List Expr)
  | list (at_ : Span) (items : List Expr) (rest : Option Expr)
  | fn (at_ : Span) (takes : List (String × Option TypeExpr)) (gives : Option TypeExpr) (body : List Stmt)
  | update (at_ : Span) (module : Option String) (name : String) (record : Expr)
      (fields : List (String × Option Expr))
  /-- `x.label`, where `x` may be a module as well -/
  | field (at_ : Span) (x : Expr) (label : String)
  | call (at_ : Span) (f : Expr) (args : List (Field Expr))
  | index (at_ : Span) (x : Expr) (n : Nat)
  /-- `f(a, _, b)`, with the label of the hole where it has one -/
  | capture (at_ : Span) (label : Option String) (f : Expr) (before after : List (Field Expr))
  | case (at_ : Span) (of : List Expr) (clauses : List Clause)
  | binary (at_ : Span) (op : Operator) (left right : Expr)
  | bits (at_ : Span)
  | panic (at_ : Span)
  | todo (at_ : Span)
  | echo (at_ : Span)

/-- `patterns` holds the alternatives, each with one pattern for each subject. -/
inductive Clause where
  | mk (patterns : List (List Pattern)) (guard : Option Expr) (body : Expr)

inductive Stmt where
  | do (x : Expr)
  | let (at_ : Span) (p : Pattern) (ty : Option TypeExpr) (x : Expr)
  | use (at_ : Span) (takes : List (Pattern × Option TypeExpr)) (call : Expr)
  | letAssert (at_ : Span)
  | assert (at_ : Span)

end

instance : Inhabited Expr := ⟨.panic default⟩

def Expr.at : Expr → Span
  | .int a _ | .float a | .string a _ | .var a _ | .negate a _ | .not a _ | .block a _ | .tuple a _
  | .list a _ _ | .fn a _ _ _ | .update a _ _ _ _ | .field a _ _ | .call a _ _ | .index a _ _
  | .capture a _ _ _ _ | .case a _ _ | .binary a _ _ _ | .bits a | .panic a | .todo a | .echo a => a

def Pattern.at : Pattern → Span
  | .any a | .var a _ | .int a _ | .string a _ | .tuple a _ | .list a _ _ | .as a _ _ | .ctor a _ _ _ _
  | .float a | .bits a | .prefix a => a

/-! ## A module -/

structure Import where
  at_ : Span
  module : String
  /-- `import a/b as c`; one that starts with `_` names nothing -/
  as : Option String
  /-- the names that stand alone here, each with another one if it was given one -/
  types : List (String × Option String)
  values : List (String × Option String)

structure Ctor where
  name : String
  fields : List (Option String × TypeExpr)

structure TypeDef where
  at_ : Span
  name : String
  params : List String
  ctors : List Ctor

structure Alias where
  at_ : Span
  name : String
  params : List String
  ty : TypeExpr

structure Param where
  label : Option String
  name : String
  ty : Option TypeExpr

/-- A function, or a constant: a constant takes nothing and is not called. -/
structure Def where
  at_ : Span
  name : String
  isPublic : Bool
  isConstant : Bool
  /-- its body is in another language -/
  isExternal : Bool
  takes : List Param
  gives : Option TypeExpr
  body : List Stmt

structure Module where
  name : String
  path : String
  /-- written by the author, and not in a package that the spec uses -/
  own : Bool
  text : String
  imports : List Import
  types : List TypeDef
  aliases : List Alias
  defs : List Def
  deriving Inhabited

/-- A spec's modules, and the one whose `spec` function gives it. -/
structure Program where
  modules : List Module
  root : String

/-! ## Reading -/

section

open Lean (Json)

abbrev Read := Except String

private def wrong {α : Type} (what : String) (j : Json) : Read α :=
  .error s!"not {what}: {(j.compress.take 200).toString}"

/-- Something within `j`. -/
private abbrev Part (j : Json) := { p : Json // sizeOf p < sizeOf j }

private theorem Part.lt {j : Json} (p : Part j) : sizeOf p.1 < sizeOf j := p.2

private theorem size_mem {x : Json} {xs : List Json} (h : x ∈ xs) : sizeOf x < sizeOf (Json.arr ⟨xs⟩) := by
  have := List.sizeOf_lt_of_mem h
  simp only [Json.arr.sizeOf_spec, Array.mk.sizeOf_spec]
  omega

private def itemsOf : (j : Json) → Read (List (Part j))
  | .arr ⟨xs⟩ => .ok (xs.attach.map fun ⟨x, h⟩ => ⟨x, size_mem h⟩)
  | j => wrong "a list" j

private def Part.items {j : Json} (p : Part j) : Read (List (Part j)) :=
  return (← itemsOf p.1).map fun q => ⟨q.1, Nat.lt_trans q.2 p.2⟩

private def Part.string {j : Json} (p : Part j) : Read String := p.1.getStr?

private def Part.maybe {α : Type} {j : Json} (f : Part j → Read α) (p : Part j) : Read (Option α) :=
  match p.1 with
  | .null => .ok none
  | _ => some <$> f p

private def Part.each {α : Type} {j : Json} (f : Part j → Read α) (p : Part j) : Read (List α) := do
  (← p.items).mapM f

private def Part.pair {α β : Type} {j : Json} (f : Part j → Read α) (g : Part j → Read β) (p : Part j) :
    Read (α × β) := do
  match ← p.items with
  | [a, b] => return (← f a, ← g b)
  | _ => wrong "a pair" p.1

private def spanOf (a b : Lean.JsonNumber) : Span := ⟨a.mantissa.toNat, b.mantissa.toNat⟩

/-- The kind of a node, where it stands and its parts. A node without a place of its own has none. -/
private def nodeOf (j : Json) : Read (String × Span × List (Part j)) := do
  match ← itemsOf j with
  | ⟨.str kind, _⟩ :: ⟨.num a, _⟩ :: ⟨.num b, _⟩ :: parts => return (kind, spanOf a b, parts)
  | ⟨.str kind, _⟩ :: parts => return (kind, default, parts)
  | _ => wrong "a node" j

private def typeOf (j : Json) : Read TypeExpr := do
  match ← nodeOf j with
  | ("named", a, [m, n, xs]) => pure (.named a (← m.maybe (·.string)) (← n.string) (← xs.each fun x => typeOf x.1))
  | ("tuple", a, [xs]) => pure (.tuple a (← xs.each fun x => typeOf x.1))
  | ("fn", a, [xs, r]) => pure (.fn a (← xs.each fun x => typeOf x.1) (← typeOf r.1))
  | ("var", a, [n]) => pure (.var a (← n.string))
  | ("hole", a, []) => pure (.hole a)
  | _ => wrong "a type" j
termination_by sizeOf j
decreasing_by all_goals exact Part.lt _

private def typeAt {j : Json} (p : Part j) : Read TypeExpr := typeOf p.1

private def Part.field {α : Type} {j : Json} (f : Part j → Read α) (p : Part j) : Read (Field α) := do
  let up : Part p.1 → Part j := fun q => ⟨q.1, Nat.lt_trans q.2 p.2⟩
  match ← nodeOf p.1 with
  | ("item", _, [x]) => return .item (← f (up x))
  | ("label", a, [n, x]) => return .label a (← n.string) (← f (up x))
  | ("short", a, [n]) => return .short a (← n.string)
  | _ => wrong "an argument" p.1

private def patternOf (j : Json) : Read Pattern := do
  match ← nodeOf j with
  | ("any", a, []) => pure (.any a)
  | ("var", a, [n]) => pure (.var a (← n.string))
  | ("int", a, [n]) => pure (.int a (← n.string))
  | ("string", a, [n]) => pure (.string a (← n.string))
  | ("tuple", a, [xs]) => pure (.tuple a (← xs.each fun x => patternOf x.1))
  | ("list", a, [xs, t]) => pure (.list a (← xs.each fun x => patternOf x.1) (← t.maybe fun x => patternOf x.1))
  | ("as", a, [p, n]) => pure (.as a (← patternOf p.1) (← n.string))
  | ("ctor", a, [m, n, xs, more]) =>
      pure (.ctor a (← m.maybe (·.string)) (← n.string) (← xs.each (Part.field fun x => patternOf x.1)) (← more.1.getBool?))
  | ("float", a, []) => pure (.float a)
  | ("bits", a, []) => pure (.bits a)
  | ("prefix", a, []) => pure (.prefix a)
  | _ => wrong "a pattern" j
termination_by sizeOf j
decreasing_by all_goals exact Part.lt _

private def patternAt {j : Json} (p : Part j) : Read Pattern := patternOf p.1

mutual

private def exprOf (j : Json) : Read Expr := do
  match ← nodeOf j with
  | ("int", a, [t]) => pure (.int a (← t.string))
  | ("float", a, _) => pure (.float a)
  | ("string", a, [t]) => pure (.string a (← t.string))
  | ("var", a, [n]) => pure (.var a (← n.string))
  | ("negate", a, [x]) => pure (.negate a (← exprOf x.1))
  | ("not", a, [x]) => pure (.not a (← exprOf x.1))
  | ("block", a, [xs]) => pure (.block a (← xs.each fun x => stmtOf x.1))
  | ("tuple", a, [xs]) => pure (.tuple a (← xs.each fun x => exprOf x.1))
  | ("list", a, [xs, r]) => pure (.list a (← xs.each fun x => exprOf x.1) (← r.maybe fun x => exprOf x.1))
  | ("fn", a, [ps, r, b]) =>
      pure (.fn a (← ps.each (Part.pair (·.string) (Part.maybe typeAt))) (← r.maybe typeAt) (← b.each fun x => stmtOf x.1))
  | ("update", a, [m, n, r, fs]) =>
      pure (.update a (← m.maybe (·.string)) (← n.string) (← exprOf r.1)
        (← fs.each (Part.pair (·.string) (Part.maybe fun x => exprOf x.1))))
  | ("field", a, [x, l]) => pure (.field a (← exprOf x.1) (← l.string))
  | ("call", a, [f, xs]) => pure (.call a (← exprOf f.1) (← xs.each (Part.field fun x => exprOf x.1)))
  | ("index", a, [x, n]) => pure (.index a (← exprOf x.1) (← n.1.getNat?))
  | ("capture", a, [l, f, xs, ys]) =>
      pure (.capture a (← l.maybe (·.string)) (← exprOf f.1) (← xs.each (Part.field fun x => exprOf x.1))
        (← ys.each (Part.field fun x => exprOf x.1)))
  | ("case", a, [xs, cs]) => pure (.case a (← xs.each fun x => exprOf x.1) (← cs.each fun c => do
      match ← c.items with
      | [ps, g, b] => pure (.mk (← ps.each (Part.each patternAt)) (← g.maybe fun x => exprOf x.1) (← exprOf b.1))
      | _ => wrong "a clause" c.1))
  | ("binary", a, [o, l, r]) => pure (.binary a (← o.string) (← exprOf l.1) (← exprOf r.1))
  | ("bits", a, []) => pure (.bits a)
  | ("panic", a, []) => pure (.panic a)
  | ("todo", a, []) => pure (.todo a)
  | ("echo", a, []) => pure (.echo a)
  | _ => wrong "an expression" j
termination_by sizeOf j
decreasing_by all_goals exact Part.lt _

private def stmtOf (j : Json) : Read Stmt := do
  match ← nodeOf j with
  | ("do", _, [x]) => pure (.do (← exprOf x.1))
  | ("let", a, [p, t, x]) => pure (.let a (← patternAt p) (← t.maybe typeAt) (← exprOf x.1))
  | ("use", a, [ps, x]) => pure (.use a (← ps.each (Part.pair patternAt (Part.maybe typeAt))) (← exprOf x.1))
  | ("let_assert", a, _) => pure (.letAssert a)
  | ("assert", a, _) => pure (.assert a)
  | _ => wrong "a statement" j
termination_by sizeOf j
decreasing_by all_goals exact Part.lt _

end

private def placed {j : Json} (p : Part j) : Read (Span × List (Part j)) := do
  match ← p.items with
  | ⟨.num a, _⟩ :: ⟨.num b, _⟩ :: parts => return (spanOf a b, parts)
  | _ => wrong "a definition" p.1

section

variable {j : Json}

private def importOf (p : Part j) : Read Import := do
  match ← placed p with
  | (at_, [m, a, ts, vs]) =>
    let names := Part.each (Part.pair (·.string) (Part.maybe (·.string)))
    return { at_, module := ← m.string, as := ← a.maybe (·.string), types := ← names ts, values := ← names vs }
  | _ => wrong "an import" p.1

private def typeDefOf (p : Part j) : Read TypeDef := do
  match ← placed p with
  | (at_, [n, ps, cs]) =>
    let ctors ← cs.each (Part.pair (·.string) (Part.each (Part.pair (Part.maybe (·.string)) typeAt)))
    return { at_, name := ← n.string, params := ← ps.each (·.string), ctors := ctors.map fun c => ⟨c.1, c.2⟩ }
  | _ => wrong "a type's definition" p.1

private def aliasOf (p : Part j) : Read Alias := do
  match ← placed p with
  | (at_, [n, ps, t]) => return { at_, name := ← n.string, params := ← ps.each (·.string), ty := ← typeAt t }
  | _ => wrong "a type alias" p.1

private def constantOf (p : Part j) : Read Def := do
  match ← placed p with
  | (at_, [n, isPublic, t, x]) =>
    return { at_, name := ← n.string, isPublic := ← isPublic.1.getBool?, isConstant := true, isExternal := false
             takes := [], gives := ← t.maybe typeAt, body := [.do (← exprOf x.1)] }
  | _ => wrong "a constant" p.1

private def paramOf (p : Part j) : Read Param := do
  match ← p.items with
  | [l, n, t] => return { label := ← l.maybe (·.string), name := ← n.string, ty := ← t.maybe typeAt }
  | _ => wrong "a parameter" p.1

private def functionOf (p : Part j) : Read Def := do
  match ← placed p with
  | (at_, [n, isPublic, isExternal, ps, t, b]) =>
    return { at_, name := ← n.string, isPublic := ← isPublic.1.getBool?, isConstant := false
             isExternal := ← isExternal.1.getBool?, takes := ← ps.each paramOf, gives := ← t.maybe typeAt
             body := ← b.each fun x => stmtOf x.1 }
  | _ => wrong "a function" p.1

end

private def each {α : Type} (j : Json) (key : String) (f : {j : Json} → Part j → Read α) : Read (List α) := do
  (← itemsOf (← j.getObjVal? key)).mapM f

private def moduleOf {i : Json} (p : Part i) : Read Module := do
  let j := p.1
  return {
    name := ← (← j.getObjVal? "name").getStr?, path := ← (← j.getObjVal? "path").getStr?
    own := ← (← j.getObjVal? "own").getBool?, text := ← (← j.getObjVal? "text").getStr?
    imports := ← each j "imports" importOf, types := ← each j "types" typeDefOf
    aliases := ← each j "aliases" aliasOf
    defs := (← each j "constants" constantOf) ++ (← each j "functions" functionOf) }

/-- What `syntax.read` writes. -/
def Program.ofJson (j : Json) : Read Program :=
  return { modules := ← each j "modules" moduleOf, root := ← (← j.getObjVal? "root").getStr? }

end

end Tazuna.Syntax
