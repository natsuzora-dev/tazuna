import Tazuna.Ir.Core
import Tazuna.Ir.Literal
import Tazuna.Ir.Restricted
import Tazuna.Ir.Surface

/-! What inference and elaboration share: their failures, types by name, and Gleam's placement of arguments. -/

namespace Tazuna.Ir.Elab

open Surface (SurfaceTy At)

inductive Cause where
  /-- A construct the spec subset leaves out, of a kind the engine reports: the launcher's own kinds name a file the IR
  does not. -/
  | restricted (k : Restricted) (byEngine : k.byEngine = true)
  | converterBug
  /-- The engine reached a limit of its own, which neither the spec nor the converter breaks. -/
  | engineLimit
deriving Inhabited

structure Failure where
  pos : Option At
  message : String
  cause : Cause
deriving Inhabited

abbrev E := Except Failure

def fail {α} (pos : At) (msg : String) : E α := throw ⟨some pos, msg, .converterBug⟩

def refuse {α} (k : Restricted) (pos : At) (msg : String) (h : k.byEngine = true := by decide) : E α :=
  throw ⟨some pos, msg, .restricted k h⟩

def strLit (pos : At) (text : String) : E Str := do
  let some s := Literal.parseStr text | fail pos s!"not a Gleam String literal: {text}"
  let some s := Str.of? s
    | refuse .highCodePoint pos s!"the String literal {text} holds a code point above U+2FFFF, where SMT-LIB strings stop"
  pure s

structure LoadError where
  file : Option String
  pos : Option At
  message : String
  cause : Cause

def LoadError.same (a b : LoadError) : Bool :=
  a.file == b.file && a.pos == b.pos && a.message == b.message

def LoadError.before (a b : LoadError) : Bool :=
  let noneLast {α : Type} [Ord α] : Option α → Option α → Ordering
    | some x, some y => compare x y
    | some _, none => .lt
    | none, some _ => .gt
    | none, none => .eq
  (noneLast a.file b.file |>.then (noneLast (a.pos.map (·.line)) (b.pos.map (·.line)))
    |>.then (noneLast (a.pos.map (·.col)) (b.pos.map (·.col)))) != .gt

def nodup (xs : List String) : Option String :=
  match xs with
  | [] => none
  | x :: rest => if rest.contains x then some x else nodup rest

/-- What a body names: a built-in, or one of the `k` globals before it in the order the loader infers them, each global
after every global it names. -/
inductive Ref (k : Nat) where
  | prim (p : Prim)
  | global (i : Fin k)

structure Sig where
  tvars : List String
  labels : Option (List (Option String))
  ty : SurfaceTy

def tvarsOf (acc : List String) : SurfaceTy → List String
  | .var n => if acc.contains n then acc else acc ++ [n]
  | .con _ args | .tuple args => args.attach.foldl (fun acc ⟨a, _⟩ => tvarsOf acc a) acc
  | .fn ps r => tvarsOf (ps.attach.foldl (fun acc ⟨p, _⟩ => tvarsOf acc p) acc) r
  | .hole _ => acc

def builtinName (n : String) : Bool := n == "Int" || n == "String" || n == "Bool" || n == "List"

/-- Bool is built in, as Int and String are, so the type table holds no entry for it; its variants still resolve by
name, `True` first. -/
def boolDecl : TypeDecl := { name := "Bool", params := [], variants := [⟨"True", []⟩, ⟨"False", []⟩] }

def ownedByTazuna (n : String) : Bool := DslModule.all.any fun m => n.startsWith (m.name ++ ".")

section
variable (T : List TypeDecl)

def typeIndex (name : String) : Option Nat := T.findIdx? (·.name == name)

/-- The loader builds every type index from the table, so an index past it is a loader bug, reported as one. -/
def declAt (i : Nat) : E TypeDecl :=
  match T[i]? with
  | some d => pure d
  | none => throw ⟨none, s!"internal: type index {i} is past the type table", .converterBug⟩

def showTy (t : Ty) : E String :=
  match t with
  | .dsl .closure [u] | .dsl .effectClosure [u] => showTy u
  | t => match _h : t.head with
    | .named n args => return applied n (← args.attach.mapM fun ⟨u, _⟩ => showTy u)
    | .decl i args => return applied (← declAt T i).name (← args.attach.mapM fun ⟨u, _⟩ => showTy u)
    | .tuple ts => return "#(" ++ ", ".intercalate (← ts.attach.mapM fun ⟨u, _⟩ => showTy u) ++ ")"
    | .fn ps r => return "fn(" ++ ", ".intercalate (← ps.attach.mapM fun ⟨u, _⟩ => showTy u) ++ ") -> " ++ (← showTy r)
    | .param k => pure s!"param{k}"
termination_by sizeOf t
decreasing_by all_goals first | (simp; omega) | exact Ty.sizeOf_head _ _ (by simp_all [TyHead.parts])

def toTy (σ : List (String × Ty)) : SurfaceTy → Except String Ty
  | .con "Int" [] => pure .int
  | .con "String" [] => pure .str
  | .con "Bool" [] => pure .bool
  | .con "List" [t] => return .list (← toTy σ t)
  | .con n args => do
    let args ← args.attach.mapM fun ⟨a, _⟩ => toTy σ a
    if let some t := opaqueTy? n args then return t
    let some i := typeIndex T n | throw s!"unknown type {n}"
    let some d := T[i]? | throw s!"unknown type {n}"
    if builtinName n || d.params.length != args.length then
      throw s!"type {n} takes {d.params.length} arguments, given {args.length}"
    return .adt i args (d.alts args)
  | .fn ps r => do
    let ps ← ps.attach.mapM fun ⟨p, _⟩ => toTy σ p
    return .fn ps (← toTy σ r)
  | .tuple ts => return .tuple (← ts.attach.mapM fun ⟨t, _⟩ => toTy σ t)
  | .var n => match σ.lookup n with
    | some t => pure t
    | none => throw s!"unbound type variable {n}"
  | .hole h => throw s!"a node's type has a hole {h}"

end

structure Placed (α : Type) where
  pos : At
  label : Option String
  value : α

def place {α} (pos : At) (what : String) (labels : List (Option String)) (first : List α) (args : List (Placed α))
    (last : List α) (spread : Bool) : E (List (Option α)) := do
  let positional := args.filter (·.label.isNone)
  let labelled := args.filterMap fun a => a.label.map fun l => (l, a)
  if let some a := (args.dropWhile (·.label.isNone)).find? (·.label.isNone) then
    fail a.pos s!"{what}: an unlabelled argument follows a labelled one"
  for (a, b) in positional.zip positional.tail do
    unless a.pos.lt b.pos do fail b.pos s!"{what}: positional arguments are out of source order"
  if let some l := nodup (labelled.map (·.1)) then fail pos s!"{what}: label {l} is given twice"
  for (l, a) in labelled do
    unless labels.contains (some l) do fail a.pos s!"{what} has no label {l}"
  let free := labels.filter fun l => match l with
    | some l => !(labelled.any (·.1 == l))
    | none => true
  let rest := first ++ positional.map (·.value) ++ last
  if rest.length > free.length || (rest.length < free.length && !spread) then
    fail pos s!"{what} takes {labels.length} arguments, given {rest.length + labelled.length}"
  let (out, _) := labels.foldl (init := ([], rest)) fun (out, rest) l =>
    match l.bind fun l => labelled.lookup l with
    | some a => (out ++ [some a.value], rest)
    | none => match rest with
      | x :: xs => (out ++ [some x], xs)
      | [] => (out ++ [none], [])
  return out

end Tazuna.Ir.Elab
