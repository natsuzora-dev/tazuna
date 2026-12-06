import Tazuna.Linter
import Tazuna.Wire

namespace Tazuna.Ir.Surface

structure At where
  line : Nat
  col : Nat
deriving Inhabited, BEq, Repr

def At.lt (a b : At) : Bool := a.line < b.line || (a.line == b.line && a.col < b.col)

inductive SurfaceTy where
  | con (name : String) (args : List SurfaceTy)
  | fn (ps : List SurfaceTy) (r : SurfaceTy)
  | tuple (ts : List SurfaceTy)
  | var (name : String)
  | hole (text : String)
deriving Inhabited

mutual
inductive Pat where
  | mk (pos : At) (ty : SurfaceTy) (node : PatNode)
inductive PatNode where
  | discard (name : String)
  | var (name : String)
  | int (text : String)
  | str (text : String)
  | tuple (items : List Pat)
  | ctor (type variant : String) (args : List PatArg) (spread : Bool)
  | as (pattern : Pat) (name : String)
inductive PatArg where
  | mk (pos : At) (label : Option String) (pattern : Option Pat)
end

instance : Inhabited Pat := ⟨.mk ⟨0, 0⟩ (.hole "_") (.discard "_")⟩

mutual
inductive Expr where
  | mk (pos : At) (ty : SurfaceTy) (node : Node)
inductive Node where
  | int (text : String)
  | str (text : String)
  | var (name : String)
  | ref (name : String) (targs : List (String × SurfaceTy))
  | ctor (type variant : String) (args : List Arg)
  | field (record : Expr) (label : String)
  | index (tuple : Expr) (k : Nat)
  | update (type variant : String) (record : Expr) (fields : List Arg)
  | call (fn : Expr) (args : List Arg)
  | capture (label : Option String) (fn : Expr) (before after : List Arg)
  | pipe (left right : Expr)
  | lam (params : List Param) (ret : Option SurfaceTy) (body : Expr)
  | block (stmts : List Stmt)
  | case (subjects : List Expr) (clauses : List Clause)
  | list (items : List Expr)
  | tuple (items : List Expr)
  | bin (op : String) (left right : Expr)
  | un (op : String) (arg : Expr)
inductive Arg where
  | value (pos : At) (label : Option String) (value : Expr)
  | shorthand (pos : At) (label : String)
inductive Param where
  | mk (name : String) (ty : SurfaceTy) (annotation : Option SurfaceTy)
inductive Stmt where
  | let_ (pos : At) (pattern : Pat) (annotation : Option SurfaceTy) (value : Expr)
  | use (pos : At) (patterns : List (Pat × Option SurfaceTy)) (call : Expr)
  | expr (value : Expr)
inductive Clause where
  | mk (alternatives : List (List Pat)) (guard : Option Expr) (body : Expr)
end

instance : Inhabited Expr := ⟨.mk ⟨0, 0⟩ (.hole "_") (.int "0")⟩

def Expr.pos : Expr → At | .mk a _ _ => a

structure TypeDef where
  name : String
  params : List String
  variants : List (String × List (Option String × SurfaceTy))
  pos : At

structure AliasDef where
  name : String
  params : List String
  ty : SurfaceTy
  pos : At

structure FunDef where
  name : String
  params : List (Option String × String × SurfaceTy)
  ret : SurfaceTy
  body : Expr
  pos : At

structure ConstDef where
  name : String
  ty : SurfaceTy
  value : Expr
  pos : At

structure Program where
  root : String
  sources : List (String × String)
  types : List TypeDef
  aliases : List AliasDef
  functions : List FunDef
  constants : List ConstDef

abbrev ReadM := ReaderT (List AliasDef) (ExceptT String (StateM (Option At)))

open Trace (Wire)

def field? : Wire → String → Option Wire
  | .obj kvs, k => kvs.lookup k
  | _, _ => none

theorem sizeOf_lookup {kvs : List (String × Wire)} {k : String} {v : Wire} (h : kvs.lookup k = some v) :
    sizeOf v < sizeOf kvs := by
  induction kvs with
  | nil => simp at h
  | cons kv kvs ih =>
    obtain ⟨k', w⟩ := kv
    simp only [List.lookup] at h
    split at h
    · cases h; simp; omega
    · have := ih h; simp; omega

theorem sizeOf_field {j : Wire} {k : String} {v : Wire} (h : field? j k = some v) : sizeOf v < sizeOf j := by
  cases j <;> simp only [field?, reduceCtorEq] at h
  have := sizeOf_lookup h; simp; omega

/-- A value inside `j`, so reading it recurses on less than `j`. -/
abbrev Below (j : Wire) := { v : Wire // sizeOf v < sizeOf j }

def Wire.text (j : Wire) : String := j.print

def missing (j : Wire) (k : String) {α : Type} : ReadM α := throw s!"missing \"{k}\" in {(Wire.text j).take 120}"

def get (j : Wire) (k : String) : ReadM (Below j) :=
  match h : field? j k with
  | some v => pure ⟨v, sizeOf_field h⟩
  | none => missing j k

def Below.get {j : Wire} (c : Below j) (k : String) : ReadM (Below j) := do
  let ⟨v, h⟩ ← Surface.get c.1 k
  pure ⟨v, Nat.lt_trans h c.2⟩

def opt (j : Wire) (k : String) : Option (Below j) :=
  match h : field? j k with
  | none | some .null => none
  | some v => some ⟨v, sizeOf_field h⟩

def Below.opt {j : Wire} (c : Below j) (k : String) : Option (Below j) :=
  (Surface.opt c.1 k).map fun ⟨v, h⟩ => ⟨v, Nat.lt_trans h c.2⟩

def items {j : Wire} (c : Below j) : Option (List (Below j)) :=
  match c with
  | ⟨.arr ws, h⟩ => some (ws.attach.map fun ⟨w, hw⟩ => ⟨w, Nat.lt_trans (by
      have := List.sizeOf_lt_of_mem hw; simp; omega) h⟩)
  | _ => none

def getStr? : Wire → Except String String
  | .str s => .ok s
  | _ => .error "String expected"

def getNat? : Wire → Except String Nat
  | .num (.ofNat n) => .ok n
  | _ => .error "Natural number expected"

def str (j : Wire) (k : String) : ReadM String := do
  match getStr? (← get j k).1 with | .ok s => pure s | .error e => throw s!"\"{k}\": {e}"

def optStr (j : Wire) (k : String) : ReadM (Option String) :=
  match opt j k with
  | none => pure none
  | some v => match getStr? v.1 with | .ok s => pure (some s) | .error e => throw s!"\"{k}\": {e}"

def nat (j : Wire) (k : String) : ReadM Nat := do
  match getNat? (← get j k).1 with | .ok n => pure n | .error e => throw s!"\"{k}\": {e}"

def Below.arr {j : Wire} (c : Below j) (k : String) : ReadM (List (Below j)) := do
  match items (← c.get k) with | some a => pure a | none => throw s!"\"{k}\": array expected"

def arr (j : Wire) (k : String) : ReadM (List (Below j)) := do
  match items (← get j k) with | some a => pure a | none => throw s!"\"{k}\": array expected"

def readAt (j : Wire) : ReadM At := do
  match (← arr j "at").map (·.1) with
  | [l, c] => match getNat? l, getNat? c with
    | .ok l, .ok c => let a := ⟨l, c⟩; set (some a); pure a
    | _, _ => throw "\"at\" must be [line, column]"
  | _ => throw "\"at\" must be [line, column]"

def readTyAsWritten (j : Wire) : ReadM SurfaceTy := do
  if let some n := opt j "con" then
    let .ok n := getStr? n.1 | throw "\"con\" must be a string"
    return .con n (← (← arr j "args").attach.mapM fun ⟨a, _⟩ => readTyAsWritten a.1)
  if let some ps := opt j "fn" then
    let some ps := items ps | throw "\"fn\" must be an array"
    return .fn (← ps.attach.mapM fun ⟨p, _⟩ => readTyAsWritten p.1) (← readTyAsWritten (← get j "ret").1)
  if let some ts := opt j "tuple" then
    let some ts := items ts | throw "\"tuple\" must be an array"
    return .tuple (← ts.attach.mapM fun ⟨t, _⟩ => readTyAsWritten t.1)
  if let some n := opt j "var" then
    let .ok n := getStr? n.1 | throw "\"var\" must be a string"
    return .var n
  if let some n := opt j "hole" then
    let .ok n := getStr? n.1 | throw "\"hole\" must be a string"
    return .hole n
  throw s!"not a type: {(Wire.text j).take 120}"
termination_by sizeOf j
decreasing_by all_goals exact Subtype.property (p := fun v : Wire => sizeOf v < sizeOf j) _

-- A type variable the substitution does not bind stays itself.
set_option linter.tazuna.silentDefault false in
def substVars (by_ : List (String × SurfaceTy)) : SurfaceTy → SurfaceTy
  | .var n => (by_.lookup n).getD (.var n)
  | .con n args => .con n (args.attach.map fun ⟨a, _⟩ => substVars by_ a)
  | .fn ps r => .fn (ps.attach.map fun ⟨p, _⟩ => substVars by_ p) (substVars by_ r)
  | .tuple ts => .tuple (ts.attach.map fun ⟨t, _⟩ => substVars by_ t)
  | .hole h => .hole h

/-- The aliases no name in `visiting` names: expanding one adds its name, so the count bounds the expansions. -/
def unvisited (aliases : List AliasDef) (visiting : List String) : Nat :=
  (aliases.filter fun a => !visiting.contains a.name).length

theorem unvisited_lt {aliases : List AliasDef} {visiting : List String} {a : AliasDef} (ha : a ∈ aliases)
    (hv : visiting.contains a.name = false) : unvisited aliases (a.name :: visiting) < unvisited aliases visiting := by
  unfold unvisited
  apply List.length_filter_lt_length_filter_of_le
  · intro x _ hx; simp only [List.contains_cons, Bool.not_or, Bool.and_eq_true] at hx ⊢; exact hx.2
  · exact ⟨a, ha, by simpa using hv, by simp⟩
where
  List.length_filter_lt_length_filter_of_le {α : Type} {l : List α} {p q : α → Bool}
      (hle : ∀ x ∈ l, q x = true → p x = true) (hex : ∃ x ∈ l, p x = true ∧ q x = false) :
      (l.filter q).length < (l.filter p).length := by
    induction l with
    | nil => obtain ⟨x, hx, -⟩ := hex; simp at hx
    | cons y l ih =>
      have hle' : ∀ x ∈ l, q x = true → p x = true := fun x hx => hle x (List.mem_cons_of_mem _ hx)
      have hmono : (l.filter q).length ≤ (l.filter p).length := by
        clear ih hex hle; induction l with
        | nil => simp
        | cons z l ih' =>
          have := hle' z (by simp)
          simp only [List.filter_cons]
          by_cases hz : q z = true
          · simp [hz, this]; exact ih' fun x hx => hle' x (List.mem_cons_of_mem _ hx)
          · simp only [hz, Bool.false_eq_true, ↓reduceIte]; split
            · simp; have := ih' fun x hx => hle' x (List.mem_cons_of_mem _ hx); omega
            · exact ih' fun x hx => hle' x (List.mem_cons_of_mem _ hx)
      obtain ⟨x, hx, hpx, hqx⟩ := hex
      simp only [List.filter_cons]
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [hpx, hqx]; omega
      · have := ih hle' ⟨x, hx, hpx, hqx⟩
        by_cases hy : q y = true
        · simp [hy, hle y (by simp) hy]; omega
        · simp only [hy, Bool.false_eq_true, ↓reduceIte]; split <;> simp <;> omega

def expandAliases (aliases : List AliasDef) (visiting : List String) : SurfaceTy → Except String SurfaceTy
  | .con n args => do
    let args ← args.attach.mapM fun ⟨a, _⟩ => expandAliases aliases visiting a
    match h : aliases.find? (·.name == n) with
    | none => pure (.con n args)
    | some a =>
      if hv : visiting.contains n then throw s!"type alias {n} refers to itself"
      else do
        unless a.params.length == args.length do
          throw s!"type alias {n} takes {a.params.length} arguments, given {args.length}"
        have : unvisited aliases (n :: visiting) < unvisited aliases visiting := by
          have ha := List.mem_of_find?_eq_some h
          have hn : a.name = n := by simpa using List.find?_some h
          subst hn; exact unvisited_lt ha (by simpa using hv)
        expandAliases aliases (n :: visiting) (substVars (a.params.zip args) a.ty)
  | .fn ps r => do
    let ps ← ps.attach.mapM fun ⟨p, _⟩ => expandAliases aliases visiting p
    return .fn ps (← expandAliases aliases visiting r)
  | .tuple ts => return .tuple (← ts.attach.mapM fun ⟨t, _⟩ => expandAliases aliases visiting t)
  | t => pure t
termination_by t => (unvisited aliases visiting, sizeOf t)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; simp_all; first | omega | (have := List.sizeOf_lt_of_mem ‹_›; omega))

def readTy (j : Wire) : ReadM SurfaceTy := do
  match expandAliases (← read) [] (← readTyAsWritten j) with
  | .ok t => pure t
  | .error e => throw e

def optTy (j : Wire) (k : String) : ReadM (Option SurfaceTy) :=
  match opt j k with | none => pure none | some t => some <$> readTy t.1

def readPat (j : Wire) : ReadM Pat := do
  let pos ← readAt j
  let ty ← readTy (← get j "ty").1
  let node ← match ← str j "p" with
    | "discard" => pure (.discard (← str j "name"))
    | "var" => pure (.var (← str j "name"))
    | "int" => pure (.int (← str j "text"))
    | "str" => pure (.str (← str j "text"))
    | "tuple" => pure (.tuple (← (← arr j "items").attach.mapM fun ⟨p, _⟩ => readPat p.1))
    | "ctor" =>
      let args ← (← arr j "args").attach.mapM fun ⟨a, _⟩ => do
        let label ← optStr a.1 "label"
        match a.opt "pattern" with
        | some p => let p ← readPat p.1; pure (PatArg.mk (match p with | .mk pos .. => pos) label (some p))
        | none => pure (PatArg.mk (← readAt a.1) label none)
      let spread ← match opt j "spread" with
        | none => pure false
        | some b => match b.1 with | .bool b => pure b | _ => throw "\"spread\" must be a boolean"
      pure (.ctor (← str j "type") (← str j "variant") args spread)
    | "as" => pure (.as (← readPat (← get j "pattern").1) (← str j "name"))
    | p => throw s!"unknown pattern \"{p}\""
  return .mk pos ty node
termination_by sizeOf j
decreasing_by all_goals exact Subtype.property (p := fun v : Wire => sizeOf v < sizeOf j) _

mutual
def readArg (j : Wire) : ReadM Arg := do
  match opt j "value" with
  | some v => let v ← readExpr v.1; pure (.value v.pos (← optStr j "label") v)
  | none => pure (.shorthand (← readAt j) (← str j "label"))
termination_by (sizeOf j, 1)
decreasing_by all_goals exact Prod.Lex.left _ _ (Subtype.property (p := fun v : Wire => sizeOf v < sizeOf j) _)

def readStmt (j : Wire) : ReadM Stmt := do
  match ← str j "stmt" with
  | "let" => pure (.let_ (← readAt j) (← readPat (← get j "pattern").1) (← optTy j "annotation")
      (← readExpr (← get j "value").1))
  | "use" =>
    let pats ← (← arr j "patterns").mapM fun p => do
      return (← readPat (← p.get "pattern").1, ← optTy p.1 "annotation")
    pure (.use (← readAt j) pats (← readExpr (← get j "call").1))
  | "expr" => pure (.expr (← readExpr (← get j "value").1))
  | s => throw s!"unknown statement \"{s}\""
termination_by (sizeOf j, 1)
decreasing_by all_goals exact Prod.Lex.left _ _ (Subtype.property (p := fun v : Wire => sizeOf v < sizeOf j) _)

def readExpr (j : Wire) : ReadM Expr := do
  let pos ← readAt j
  let ty ← readTy (← get j "ty").1
  let node ← match ← str j "op" with
    | "int" => pure (.int (← str j "text"))
    | "str" => pure (.str (← str j "text"))
    | "var" => pure (.var (← str j "name"))
    | "ref" =>
      let targs ← match (← get j "targs").1 with
        | .obj kvs => kvs.mapM fun (k, v) => do return (k, ← readTy v)
        | _ => throw "\"targs\" must be an object"
      pure (.ref (← str j "name") targs)
    | "ctor" => pure (.ctor (← str j "type") (← str j "variant")
        (← (← arr j "args").attach.mapM fun ⟨a, _⟩ => readArg a.1))
    | "field" => pure (.field (← readExpr (← get j "record").1) (← str j "label"))
    | "index" => pure (.index (← readExpr (← get j "tuple").1) (← nat j "index"))
    | "update" => pure (.update (← str j "type") (← str j "variant") (← readExpr (← get j "record").1)
        (← (← arr j "fields").attach.mapM fun ⟨a, _⟩ => readArg a.1))
    | "call" => pure (.call (← readExpr (← get j "fn").1) (← (← arr j "args").attach.mapM fun ⟨a, _⟩ => readArg a.1))
    | "capture" => pure (.capture (← optStr j "label") (← readExpr (← get j "fn").1)
        (← (← arr j "before").attach.mapM fun ⟨a, _⟩ => readArg a.1)
        (← (← arr j "after").attach.mapM fun ⟨a, _⟩ => readArg a.1))
    | "pipe" => pure (.pipe (← readExpr (← get j "left").1) (← readExpr (← get j "right").1))
    | "lam" =>
      let ps ← (← arr j "params").mapM fun p => do
        return Param.mk (← str p.1 "name") (← readTy (← p.get "ty").1) (← optTy p.1 "annotation")
      pure (.lam ps (← optTy j "return_annotation") (← readExpr (← get j "body").1))
    | "block" => pure (.block (← (← arr j "stmts").attach.mapM fun ⟨s, _⟩ => readStmt s.1))
    | "case" =>
      let clauses ← (← arr j "clauses").attach.mapM fun ⟨c, _⟩ => do
        let alts ← (← c.arr "alternatives").mapM fun a => do
          let some ps := items a | throw "an alternative must be an array of patterns"
          ps.mapM fun p => readPat p.1
        let guard ← match c.opt "guard" with | none => pure none | some g => some <$> readExpr g.1
        return Clause.mk alts guard (← readExpr (← c.get "body").1)
      pure (.case (← (← arr j "subjects").attach.mapM fun ⟨e, _⟩ => readExpr e.1) clauses)
    | "list" => pure (.list (← (← arr j "items").attach.mapM fun ⟨e, _⟩ => readExpr e.1))
    | "tuple" => pure (.tuple (← (← arr j "items").attach.mapM fun ⟨e, _⟩ => readExpr e.1))
    | "bin" => pure (.bin (← str j "operator") (← readExpr (← get j "left").1) (← readExpr (← get j "right").1))
    | "un" => pure (.un (← str j "operator") (← readExpr (← get j "arg").1))
    | op => throw s!"unknown expression \"{op}\""
  return .mk pos ty node
termination_by (sizeOf j, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (Subtype.property (p := fun v : Wire => sizeOf v < sizeOf j) _)
end

structure ReadError where
  global : Option String
  pos : Option At
  message : String

def inGlobal {α} (aliases : List AliasDef) (name : String) (r : ReadM α) : ExceptT ReadError Id α :=
  match ((r.run aliases).run.run none) with
  | (.ok a, _) => pure a
  | (.error e, pos) => throw ⟨some name, pos, e⟩

def topLevel {α} (r : ReadM α) : ExceptT ReadError Id α :=
  match ((r.run []).run.run none) with
  | (.ok a, _) => pure a
  | (.error e, pos) => throw ⟨none, pos, e⟩

def irVersion : Nat := 2

def readProgram (owned : List AliasDef) (j : Wire) : Except ReadError Program := do
  let version ← topLevel (nat j "tazuna_ir")
  unless version == irVersion do
    throw ⟨none, none, s!"IR version {version}; this engine reads version {irVersion}"⟩
  let root ← topLevel (str j "root")
  let sources ← topLevel do (← arr j "sources").mapM fun s => do return (← str s.1 "module", ← str s.1 "path")
  let aliases ← (← topLevel (arr j "aliases")).mapM fun ⟨a, _⟩ => do
    let name ← topLevel (str a "name")
    inGlobal [] name do
      let params ← (← arr a "params").mapM fun p => match getStr? p.1 with
        | .ok s => pure s | .error _ => throw "a type parameter must be a string"
      return { name, params, ty := ← readTyAsWritten (← get a "ty").1, pos := ← readAt a : AliasDef }
  let visible := owned ++ aliases
  let types ← (← topLevel (arr j "types")).mapM fun ⟨t, _⟩ => do
    let name ← topLevel (str t "name")
    inGlobal visible name do
      let variants ← (← arr t "variants").mapM fun v => do
        return (← str v.1 "name", ← (← v.arr "fields").mapM fun f => do
          return (← optStr f.1 "label", ← readTy (← f.get "ty").1))
      let params ← (← arr t "params").mapM fun p => match getStr? p.1 with
        | .ok s => pure s | .error _ => throw "a type parameter must be a string"
      return { name, params, variants, pos := ← readAt t : TypeDef }
  let functions ← (← topLevel (arr j "functions")).mapM fun ⟨f, _⟩ => do
    let name ← topLevel (str f "name")
    inGlobal visible name do
      let pos ← readAt f
      let params ← (← arr f "params").mapM fun p => do
        return (← optStr p.1 "label", ← str p.1 "name", ← readTy (← p.get "ty").1)
      return { name, params, ret := ← readTy (← get f "ret").1, body := ← readExpr (← get f "body").1, pos : FunDef }
  let constants ← (← topLevel (arr j "constants")).mapM fun ⟨c, _⟩ => do
    let name ← topLevel (str c "name")
    inGlobal visible name do
      let pos ← readAt c
      return { name, ty := ← readTy (← get c "ty").1, value := ← readExpr (← get c "value").1, pos : ConstDef }
  return { root, sources, types, aliases, functions, constants }

end Tazuna.Ir.Surface
