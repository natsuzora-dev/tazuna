import Tazuna.Linter
import Tazuna.Wire
import Tazuna.Version

/-! The program the IR holds, as the converter writes it, with its printer (`Program.toWire`) and reader
(`readProgram`). The reader returns only a program whose printed value is the one it read, so reading is the inverse
of printing (`Tazuna.Ir.Surface.readProgram_toWire`, `readProgram_unique`). Types stay as written: aliases are
expanded after reading. -/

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
  | mk (pos : At) (node : PatNode)
inductive PatNode where
  | discard (name : String)
  | var (name : String)
  | int (text : String)
  | str (text : String)
  | tuple (items : List Pat)
  | ctor (type variant : String) (args : List PatArg) (spread : Bool)
  | as (pattern : Pat) (name : String)
inductive PatArg where
  | pattern (label : Option String) (pattern : Pat)
  /-- `label:`, which binds the field to a variable of the label's name. -/
  | shorthand (pos : At) (label : String)
end

instance : Inhabited Pat := ⟨.mk ⟨0, 0⟩ (.discard "_")⟩

def Pat.pos : Pat → At | .mk a _ => a

def PatArg.pos : PatArg → At
  | .pattern _ p => p.pos
  | .shorthand pos _ => pos

def PatArg.label : PatArg → Option String
  | .pattern l _ => l
  | .shorthand _ l => some l

/-- A binary operator. -/
inductive Op2 where
  | add | sub | mul | div | mod | lt | le | gt | ge | and | or | concat | eq | ne
deriving DecidableEq, Repr

/-- The operator as the IR and Gleam write it. -/
def Op2.text : Op2 → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%" | .lt => "<" | .le => "<=" | .gt => ">"
  | .ge => ">=" | .and => "&&" | .or => "||" | .concat => "<>" | .eq => "==" | .ne => "!="

def Op2.all : List Op2 := [.add, .sub, .mul, .div, .mod, .lt, .le, .gt, .ge, .and, .or, .concat, .eq, .ne]

def Op2.ofText (s : String) : Option Op2 := Op2.all.find? (·.text == s)

theorem Op2.ofText_text : ∀ o : Op2, Op2.ofText o.text = some o := by
  intro o; cases o <;> rfl

/-- A unary operator. -/
inductive Op1 where
  | not | neg
deriving DecidableEq, Repr

def Op1.text : Op1 → String
  | .not => "!" | .neg => "-"

def Op1.ofText : String → Option Op1
  | "!" => some .not
  | "-" => some .neg
  | _ => none

theorem Op1.ofText_text : ∀ o : Op1, Op1.ofText o.text = some o := by
  intro o; cases o <;> rfl

mutual
inductive Expr where
  | mk (pos : At) (node : Node)
inductive Node where
  | int (text : String)
  | str (text : String)
  | var (name : String)
  | ref (name : String)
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
  | bin (op : Op2) (left right : Expr)
  | un (op : Op1) (arg : Expr)
inductive Arg where
  | value (label : Option String) (value : Expr)
  | shorthand (pos : At) (label : String)
inductive Param where
  | mk (name : String) (annotation : Option SurfaceTy)
inductive Stmt where
  | let_ (pos : At) (pattern : Pat) (annotation : Option SurfaceTy) (value : Expr)
  | use (pos : At) (patterns : List (Pat × Option SurfaceTy)) (call : Expr)
  | expr (value : Expr)
inductive Clause where
  | mk (alternatives : List (List Pat)) (guard : Option Expr) (body : Expr)
end

instance : Inhabited Expr := ⟨.mk ⟨0, 0⟩ (.int "0")⟩

def Expr.pos : Expr → At | .mk a _ => a

def Arg.pos : Arg → At
  | .value _ v => v.pos
  | .shorthand pos _ => pos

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
  annotation : Option SurfaceTy
  value : Expr
  pos : At

structure Program where
  root : String
  sources : List (String × String)
  types : List TypeDef
  aliases : List AliasDef
  functions : List FunDef
  constants : List ConstDef

open Trace (Wire)

/-! ## Printing

Each object lists its keys in ascending order, so the value is canonical (`toWire_canonical`). -/

/-- The entry for a key the converter writes only when it has a value. -/
def optKv {α} (k : String) (f : α → Wire) : Option α → List (String × Wire)
  | some a => [(k, f a)]
  | none => []

def At.toWire (a : At) : Wire := .arr [.num a.line, .num a.col]

mutual
def SurfaceTy.toWire : SurfaceTy → Wire
  | .con n args => .obj [("args", .arr (SurfaceTy.toWires args)), ("con", .str n)]
  | .fn ps r => .obj [("fn", .arr (SurfaceTy.toWires ps)), ("ret", r.toWire)]
  | .tuple ts => .obj [("tuple", .arr (SurfaceTy.toWires ts))]
  | .var n => .obj [("var", .str n)]
  | .hole h => .obj [("hole", .str h)]
def SurfaceTy.toWires : List SurfaceTy → List Wire
  | [] => []
  | t :: ts => t.toWire :: SurfaceTy.toWires ts
end

def SurfaceTy.optKv (k : String) : Option SurfaceTy → List (String × Wire)
  | some t => [(k, t.toWire)]
  | none => []

mutual
def Pat.toWire : Pat → Wire
  | .mk pos node => match node with
    | .discard n => .obj [("at", pos.toWire), ("name", .str n), ("p", .str "discard")]
    | .var n => .obj [("at", pos.toWire), ("name", .str n), ("p", .str "var")]
    | .int t => .obj [("at", pos.toWire), ("p", .str "int"), ("text", .str t)]
    | .str t => .obj [("at", pos.toWire), ("p", .str "str"), ("text", .str t)]
    | .tuple items => .obj [("at", pos.toWire), ("items", .arr (Pat.toWires items)), ("p", .str "tuple")]
    | .ctor type variant args spread =>
      .obj [("args", .arr (PatArg.toWires args)), ("at", pos.toWire), ("p", .str "ctor"), ("spread", .bool spread),
        ("type", .str type), ("variant", .str variant)]
    | .as p n => .obj [("at", pos.toWire), ("name", .str n), ("p", .str "as"), ("pattern", p.toWire)]
def Pat.toWires : List Pat → List Wire
  | [] => []
  | p :: ps => p.toWire :: Pat.toWires ps
def PatArg.toWires : List PatArg → List Wire
  | [] => []
  | .pattern l p :: as => .obj (optKv "label" .str l ++ [("pattern", p.toWire)]) :: PatArg.toWires as
  | .shorthand pos l :: as => .obj [("at", pos.toWire), ("label", .str l)] :: PatArg.toWires as
end

def usePatToWire : Pat × Option SurfaceTy → Wire
  | (p, ann) => .obj (SurfaceTy.optKv "annotation" ann ++ [("pattern", p.toWire)])

def altToWire (ps : List Pat) : Wire := .arr (Pat.toWires ps)

mutual
def Expr.toWire : Expr → Wire
  | .mk pos node => match node with
    | .int t => .obj [("at", pos.toWire), ("op", .str "int"), ("text", .str t)]
    | .str t => .obj [("at", pos.toWire), ("op", .str "str"), ("text", .str t)]
    | .var n => .obj [("at", pos.toWire), ("name", .str n), ("op", .str "var")]
    | .ref n => .obj [("at", pos.toWire), ("name", .str n), ("op", .str "ref")]
    | .ctor type variant args => .obj [("args", .arr (Arg.toWires args)), ("at", pos.toWire), ("op", .str "ctor"),
        ("type", .str type), ("variant", .str variant)]
    | .field r l => .obj [("at", pos.toWire), ("label", .str l), ("op", .str "field"), ("record", r.toWire)]
    | .index t k => .obj [("at", pos.toWire), ("index", .num k), ("op", .str "index"), ("tuple", t.toWire)]
    | .update type variant r fs => .obj [("at", pos.toWire), ("fields", .arr (Arg.toWires fs)),
        ("op", .str "update"), ("record", r.toWire), ("type", .str type), ("variant", .str variant)]
    | .call f args => .obj [("args", .arr (Arg.toWires args)), ("at", pos.toWire), ("fn", f.toWire),
        ("op", .str "call")]
    | .capture l f before after => .obj ([("after", .arr (Arg.toWires after)), ("at", pos.toWire),
        ("before", .arr (Arg.toWires before)), ("fn", f.toWire)] ++ optKv "label" .str l ++ [("op", .str "capture")])
    | .pipe l r => .obj [("at", pos.toWire), ("left", l.toWire), ("op", .str "pipe"), ("right", r.toWire)]
    | .lam ps ret body => .obj ([("at", pos.toWire), ("body", body.toWire), ("op", .str "lam"),
        ("params", .arr (Param.toWires ps))] ++ SurfaceTy.optKv "return_annotation" ret)
    | .block stmts => .obj [("at", pos.toWire), ("op", .str "block"), ("stmts", .arr (Stmt.toWires stmts))]
    | .case ss cs => .obj [("at", pos.toWire), ("clauses", .arr (Clause.toWires cs)), ("op", .str "case"),
        ("subjects", .arr (Expr.toWires ss))]
    | .list items => .obj [("at", pos.toWire), ("items", .arr (Expr.toWires items)), ("op", .str "list")]
    | .tuple items => .obj [("at", pos.toWire), ("items", .arr (Expr.toWires items)), ("op", .str "tuple")]
    | .bin op l r => .obj [("at", pos.toWire), ("left", l.toWire), ("op", .str "bin"), ("operator", .str op.text),
        ("right", r.toWire)]
    | .un op a => .obj [("arg", a.toWire), ("at", pos.toWire), ("op", .str "un"), ("operator", .str op.text)]
def Expr.toWires : List Expr → List Wire
  | [] => []
  | e :: es => e.toWire :: Expr.toWires es
def Arg.toWires : List Arg → List Wire
  | [] => []
  | .value l v :: as => .obj (optKv "label" .str l ++ [("value", v.toWire)]) :: Arg.toWires as
  | .shorthand pos l :: as => .obj [("at", pos.toWire), ("label", .str l)] :: Arg.toWires as
def Param.toWires : List Param → List Wire
  | [] => []
  | .mk n ann :: ps => .obj (SurfaceTy.optKv "annotation" ann ++ [("name", .str n)]) :: Param.toWires ps
def Stmt.toWires : List Stmt → List Wire
  | [] => []
  | .let_ pos p ann v :: ss => .obj (SurfaceTy.optKv "annotation" ann ++ [("at", pos.toWire),
      ("pattern", p.toWire), ("stmt", .str "let"), ("value", v.toWire)]) :: Stmt.toWires ss
  | .use pos ps c :: ss => .obj [("at", pos.toWire), ("call", c.toWire),
      ("patterns", .arr (ps.map usePatToWire)), ("stmt", .str "use")] :: Stmt.toWires ss
  | .expr v :: ss => .obj [("stmt", .str "expr"), ("value", v.toWire)] :: Stmt.toWires ss
def Clause.toWires : List Clause → List Wire
  | [] => []
  | .mk alts g b :: cs => .obj ([("alternatives", .arr (alts.map altToWire)),
      ("body", b.toWire)] ++ (match g with | some g => [("guard", g.toWire)] | none => [])) :: Clause.toWires cs
end

def fieldToWire : Option String × SurfaceTy → Wire
  | (l, ty) => .obj (optKv "label" .str l ++ [("ty", ty.toWire)])

def variantToWire : String × List (Option String × SurfaceTy) → Wire
  | (n, fs) => .obj [("fields", .arr (fs.map fieldToWire)), ("name", .str n)]

def TypeDef.toWire (t : TypeDef) : Wire :=
  .obj [("at", t.pos.toWire), ("name", .str t.name), ("params", .arr (t.params.map .str)),
    ("variants", .arr (t.variants.map variantToWire))]

def AliasDef.toWire (a : AliasDef) : Wire :=
  .obj [("at", a.pos.toWire), ("name", .str a.name), ("params", .arr (a.params.map .str)), ("ty", a.ty.toWire)]

def funParamToWire : Option String × String × SurfaceTy → Wire
  | (l, n, ty) => .obj (optKv "label" .str l ++ [("name", .str n), ("ty", ty.toWire)])

def FunDef.toWire (f : FunDef) : Wire :=
  .obj [("at", f.pos.toWire), ("body", f.body.toWire), ("name", .str f.name),
    ("params", .arr (f.params.map funParamToWire)), ("ret", f.ret.toWire)]

def ConstDef.toWire (c : ConstDef) : Wire :=
  .obj (SurfaceTy.optKv "annotation" c.annotation ++ [("at", c.pos.toWire), ("name", .str c.name),
    ("value", c.value.toWire)])

def sourceToWire : String × String → Wire
  | (m, path) => .obj [("module", .str m), ("path", .str path)]

def Program.toWire (p : Program) : Wire :=
  .obj [("aliases", .arr (p.aliases.map AliasDef.toWire)), ("constants", .arr (p.constants.map ConstDef.toWire)),
    ("functions", .arr (p.functions.map FunDef.toWire)), ("root", .str p.root),
    ("sources", .arr (p.sources.map sourceToWire)),
    ("tazuna", .str Tazuna.version), ("types", .arr (p.types.map TypeDef.toWire))]

/-! ## Reading -/

/-- A reading error and the position of the innermost node it happened in, if it has one. -/
abbrev ReadM := Except (Option At × String)

def fail {α} (message : String) : ReadM α := .error (none, message)

/-- Gives an error from inside a node without a position of its own the node's position. -/
def withPos {α} (pos : At) : ReadM α → ReadM α
  | .error (none, m) => .error (some pos, m)
  | r => r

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

def missing (j : Wire) (k : String) {α : Type} : ReadM α := fail s!"missing \"{k}\" in {j.print.take 120}"

def get (j : Wire) (k : String) : ReadM (Below j) :=
  match h : field? j k with
  | some v => pure ⟨v, sizeOf_field h⟩
  | none => missing j k

def Below.get {j : Wire} (c : Below j) (k : String) : ReadM (Below j) := do
  let ⟨v, h⟩ ← Surface.get c.1 k
  pure ⟨v, Nat.lt_trans h c.2⟩

def opt (j : Wire) (k : String) : Option (Below j) :=
  match h : field? j k with
  | none => none
  | some v => some ⟨v, sizeOf_field h⟩

def Below.opt {j : Wire} (c : Below j) (k : String) : Option (Below j) :=
  (Surface.opt c.1 k).map fun ⟨v, h⟩ => ⟨v, Nat.lt_trans h c.2⟩

def items {j : Wire} (c : Below j) : Option (List (Below j)) :=
  match c with
  | ⟨.arr ws, h⟩ => some (ws.attach.map fun w => ⟨w.1, Nat.lt_trans (by
      have := List.sizeOf_lt_of_mem w.2; simp; omega) h⟩)
  | _ => none

def getStr? : Wire → Except String String
  | .str s => .ok s
  | _ => .error "String expected"

def getNat? : Wire → Except String Nat
  | .num (.ofNat n) => .ok n
  | _ => .error "Natural number expected"

def str (j : Wire) (k : String) : ReadM String := do
  match getStr? (← get j k).1 with | .ok s => pure s | .error e => fail s!"\"{k}\": {e}"

def optStr (j : Wire) (k : String) : ReadM (Option String) :=
  match opt j k with
  | none => pure none
  | some v => match getStr? v.1 with | .ok s => pure (some s) | .error e => fail s!"\"{k}\": {e}"

def nat (j : Wire) (k : String) : ReadM Nat := do
  match getNat? (← get j k).1 with | .ok n => pure n | .error e => fail s!"\"{k}\": {e}"

def Below.arr {j : Wire} (c : Below j) (k : String) : ReadM (List (Below j)) := do
  match items (← c.get k) with | some a => pure a | none => fail s!"\"{k}\": array expected"

def arr (j : Wire) (k : String) : ReadM (List (Below j)) := do
  match items (← get j k) with | some a => pure a | none => fail s!"\"{k}\": array expected"

def strItem (what : String) (w : Wire) : ReadM String :=
  match getStr? w with
  | .ok s => pure s
  | .error _ => fail s!"{what} must be a string"

def strs (j : Wire) (k : String) (what : String) : ReadM (List String) := do
  (← arr j k).mapM fun s => strItem what s.1

def op2 (text : String) : ReadM Op2 :=
  match Op2.ofText text with | some o => pure o | none => fail s!"unknown operator \"{text}\""

def op1 (text : String) : ReadM Op1 :=
  match Op1.ofText text with | some o => pure o | none => fail s!"unknown operator \"{text}\""

def readAt (j : Wire) : ReadM At := do
  match (← arr j "at").map (·.1) with
  | [l, c] => match getNat? l, getNat? c with
    | .ok l, .ok c => pure ⟨l, c⟩
    | _, _ => fail "\"at\" must be [line, column]"
  | _ => fail "\"at\" must be [line, column]"

def readTy (j : Wire) : ReadM SurfaceTy := do
  if let some n := opt j "con" then
    let .ok n := getStr? n.1 | fail "\"con\" must be a string"
    return .con n (← (← arr j "args").mapM fun a => readTy a.1)
  if let some ps := opt j "fn" then
    let some ps := items ps | fail "\"fn\" must be an array"
    return .fn (← ps.mapM fun p => readTy p.1) (← readTy (← get j "ret").1)
  if let some ts := opt j "tuple" then
    let some ts := items ts | fail "\"tuple\" must be an array"
    return .tuple (← ts.mapM fun t => readTy t.1)
  if let some n := opt j "var" then
    let .ok n := getStr? n.1 | fail "\"var\" must be a string"
    return .var n
  if let some n := opt j "hole" then
    let .ok n := getStr? n.1 | fail "\"hole\" must be a string"
    return .hole n
  fail s!"not a type: {j.print.take 120}"
termination_by sizeOf j
decreasing_by all_goals exact Subtype.property (p := fun v : Wire => sizeOf v < sizeOf j) _

def optTy (j : Wire) (k : String) : ReadM (Option SurfaceTy) :=
  match opt j k with | none => pure none | some t => some <$> readTy t.1

mutual
def readPat (j : Wire) : ReadM Pat := do
  let pos ← readAt j
  withPos pos do
    let node ← match ← str j "p" with
      | "discard" => pure (.discard (← str j "name"))
      | "var" => pure (.var (← str j "name"))
      | "int" => pure (.int (← str j "text"))
      | "str" => pure (.str (← str j "text"))
      | "tuple" => pure (.tuple (← (← arr j "items").mapM fun p => readPat p.1))
      | "ctor" =>
        let args ← (← arr j "args").mapM fun a => readPatArg a.1
        let spread ← match (← get j "spread").1 with
          | .bool b => pure b
          | _ => fail "\"spread\" must be a boolean"
        pure (.ctor (← str j "type") (← str j "variant") args spread)
      | "as" => pure (.as (← readPat (← get j "pattern").1) (← str j "name"))
      | p => fail s!"unknown pattern \"{p}\""
    return .mk pos node
termination_by (sizeOf j, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (Subtype.property (p := fun v : Wire => sizeOf v < sizeOf j) _)

def readPatArg (j : Wire) : ReadM PatArg := do
  match opt j "pattern" with
  | some p => pure (.pattern (← optStr j "label") (← readPat p.1))
  | none => pure (.shorthand (← readAt j) (← str j "label"))
termination_by (sizeOf j, 1)
decreasing_by all_goals exact Prod.Lex.left _ _ (Subtype.property (p := fun v : Wire => sizeOf v < sizeOf j) _)
end

def readParam (j : Wire) : ReadM Param := do
  return .mk (← str j "name") (← optTy j "annotation")

def readUsePat (j : Wire) : ReadM (Pat × Option SurfaceTy) := do
  return (← readPat (← get j "pattern").1, ← optTy j "annotation")

def readAlternative : Wire → ReadM (List Pat)
  | .arr ps => ps.mapM readPat
  | _ => fail "an alternative must be an array of patterns"

mutual
def readArg (j : Wire) : ReadM Arg := do
  match opt j "value" with
  | some v => pure (.value (← optStr j "label") (← readExpr v.1))
  | none => pure (.shorthand (← readAt j) (← str j "label"))
termination_by (sizeOf j, 1)
decreasing_by all_goals exact Prod.Lex.left _ _ (Subtype.property (p := fun v : Wire => sizeOf v < sizeOf j) _)

def readStmt (j : Wire) : ReadM Stmt := do
  match ← str j "stmt" with
  | "let" =>
    let pos ← readAt j
    withPos pos do pure (.let_ pos (← readPat (← get j "pattern").1) (← optTy j "annotation")
      (← readExpr (← get j "value").1))
  | "use" =>
    let pos ← readAt j
    withPos pos do pure (.use pos (← (← arr j "patterns").mapM fun p => readUsePat p.1) (← readExpr (← get j "call").1))
  | "expr" => pure (.expr (← readExpr (← get j "value").1))
  | s => fail s!"unknown statement \"{s}\""
termination_by (sizeOf j, 1)
decreasing_by all_goals exact Prod.Lex.left _ _ (Subtype.property (p := fun v : Wire => sizeOf v < sizeOf j) _)

def readClause (j : Wire) : ReadM Clause := do
  let alts ← (← arr j "alternatives").mapM fun a => readAlternative a.1
  let guard ← match opt j "guard" with | none => pure none | some g => some <$> readExpr g.1
  return .mk alts guard (← readExpr (← get j "body").1)
termination_by (sizeOf j, 1)
decreasing_by all_goals exact Prod.Lex.left _ _ (Subtype.property (p := fun v : Wire => sizeOf v < sizeOf j) _)

def readExpr (j : Wire) : ReadM Expr := do
  let pos ← readAt j
  withPos pos do
    let node ← match ← str j "op" with
      | "int" => pure (.int (← str j "text"))
      | "str" => pure (.str (← str j "text"))
      | "var" => pure (.var (← str j "name"))
      | "ref" => pure (.ref (← str j "name"))
      | "ctor" => pure (.ctor (← str j "type") (← str j "variant") (← (← arr j "args").mapM fun a => readArg a.1))
      | "field" => pure (.field (← readExpr (← get j "record").1) (← str j "label"))
      | "index" => pure (.index (← readExpr (← get j "tuple").1) (← nat j "index"))
      | "update" => pure (.update (← str j "type") (← str j "variant") (← readExpr (← get j "record").1)
          (← (← arr j "fields").mapM fun a => readArg a.1))
      | "call" => pure (.call (← readExpr (← get j "fn").1) (← (← arr j "args").mapM fun a => readArg a.1))
      | "capture" => pure (.capture (← optStr j "label") (← readExpr (← get j "fn").1)
          (← (← arr j "before").mapM fun a => readArg a.1) (← (← arr j "after").mapM fun a => readArg a.1))
      | "pipe" => pure (.pipe (← readExpr (← get j "left").1) (← readExpr (← get j "right").1))
      | "lam" => pure (.lam (← (← arr j "params").mapM fun p => readParam p.1) (← optTy j "return_annotation")
          (← readExpr (← get j "body").1))
      | "block" => pure (.block (← (← arr j "stmts").mapM fun s => readStmt s.1))
      | "case" => pure (.case (← (← arr j "subjects").mapM fun e => readExpr e.1)
          (← (← arr j "clauses").mapM fun c => readClause c.1))
      | "list" => pure (.list (← (← arr j "items").mapM fun e => readExpr e.1))
      | "tuple" => pure (.tuple (← (← arr j "items").mapM fun e => readExpr e.1))
      | "bin" => pure (.bin (← op2 (← str j "operator")) (← readExpr (← get j "left").1) (← readExpr (← get j "right").1))
      | "un" => pure (.un (← op1 (← str j "operator")) (← readExpr (← get j "arg").1))
      | op => fail s!"unknown expression \"{op}\""
    return .mk pos node
termination_by (sizeOf j, 0)
decreasing_by all_goals exact Prod.Lex.left _ _ (Subtype.property (p := fun v : Wire => sizeOf v < sizeOf j) _)
end

structure ReadError where
  global : Option String
  pos : Option At
  message : String

def inGlobal {α} (name : String) (r : ReadM α) : Except ReadError α :=
  r.mapError fun (pos, e) => ⟨some name, pos, e⟩

def topLevel {α} (r : ReadM α) : Except ReadError α :=
  r.mapError fun (pos, e) => ⟨none, pos, e⟩

def readSource (j : Wire) : ReadM (String × String) := do
  return (← str j "module", ← str j "path")

def readField (j : Wire) : ReadM (Option String × SurfaceTy) := do
  return (← optStr j "label", ← readTy (← get j "ty").1)

def readVariant (j : Wire) : ReadM (String × List (Option String × SurfaceTy)) := do
  return (← str j "name", ← (← arr j "fields").mapM fun f => readField f.1)

def readFunParam (j : Wire) : ReadM (Option String × String × SurfaceTy) := do
  return (← optStr j "label", ← str j "name", ← readTy (← get j "ty").1)

/-- A global as the IR declares it, the error naming it once its name is read. -/
def readGlobal {α} (j : Wire) (body : String → At → ReadM α) : Except ReadError α := do
  let name ← topLevel (str j "name")
  inGlobal name do
    let pos ← readAt j
    withPos pos (body name pos)

def readAlias (j : Wire) : Except ReadError AliasDef :=
  readGlobal j fun name pos => do
    return { name, params := ← strs j "params" "a type parameter", ty := ← readTy (← get j "ty").1, pos }

def readTypeDef (j : Wire) : Except ReadError TypeDef :=
  readGlobal j fun name pos => do
    return { name, params := ← strs j "params" "a type parameter",
             variants := ← (← arr j "variants").mapM fun v => readVariant v.1, pos }

def readFunDef (j : Wire) : Except ReadError FunDef :=
  readGlobal j fun name pos => do
    return { name, params := ← (← arr j "params").mapM fun p => readFunParam p.1, ret := ← readTy (← get j "ret").1,
             body := ← readExpr (← get j "body").1, pos }

def readConstDef (j : Wire) : Except ReadError ConstDef :=
  readGlobal j fun name pos => do
    return { name, annotation := ← optTy j "annotation", value := ← readExpr (← get j "value").1, pos }

/-- The program `j` holds, read without checking that `j` holds nothing else. -/
def parse (j : Wire) : Except ReadError Program := do
  -- The stamp is the engine's version, which `Cli.irWire` checks before the program is read.
  let _ ← topLevel (str j "tazuna")
  return {
    root := ← topLevel (str j "root")
    sources := ← topLevel do (← arr j "sources").mapM fun s => readSource s.1
    aliases := ← (← topLevel (arr j "aliases")).mapM fun a => readAlias a.1
    types := ← (← topLevel (arr j "types")).mapM fun t => readTypeDef t.1
    functions := ← (← topLevel (arr j "functions")).mapM fun f => readFunDef f.1
    constants := ← (← topLevel (arr j "constants")).mapM fun c => readConstDef c.1 }

/-- The program `j` holds, when `j` is exactly that program's printed value: a key the printer does not write, such
as an unknown one or a `null` for an absent value, is an error. -/
def readProgram (j : Wire) : Except ReadError Program := do
  let p ← parse j
  unless p.toWire = j do
    throw ⟨none, none, "the IR holds a key or value its printer does not write, such as an unknown key or a null"⟩
  return p

end Tazuna.Ir.Surface
