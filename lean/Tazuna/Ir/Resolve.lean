import Tazuna.Ir.Core
import Tazuna.Ir.Literal
import Tazuna.Ir.Restricted
import Tazuna.Ir.Surface
import Tazuna.Ir.TextBy

/-! What inference and elaboration share: their failures, types by name, and Gleam's placement of arguments. -/

namespace Tazuna.Ir.Elab

open Surface (SurfaceTy At)

/-- Why a global does not load, as found at a position of its body or signature. -/
inductive Cause where
  /-- A construct the spec subset leaves out, of a kind the engine reports: the launcher's own kinds name a file the IR
  does not. -/
  | restricted (k : Restricted) (byEngine : k.byEngine = true)
  | converterBug
  /-- A built-in a function names (`Prim.namedByFunction`) is written where no function names what it makes: check's rule
  `Illegal.handleNotFunction`, found here since the core program holds the name on the built-in. -/
  | handleNotFunction (p : Prim) (h : p.namedByFunction = true)
deriving Inhabited

structure Failure where
  pos : At
  message : String
  cause : Cause
deriving Inhabited

abbrev E := Except Failure

def fail {α} (pos : At) (msg : String) : E α := throw ⟨pos, msg, .converterBug⟩

def refuse {α} (k : Restricted) (pos : At) (msg : String) (h : k.byEngine = true := by decide) : E α :=
  throw ⟨pos, msg, .restricted k h⟩

def strLit (pos : At) (text : String) : E Str := do
  let some s := Literal.parseStr text | fail pos s!"not a Gleam String literal: {text}"
  let some s := Str.of? s
    | refuse .highCodePoint pos s!"the String literal {text} holds a code point above U+2FFFF, where SMT-LIB strings stop"
  pure s

/-- Why an IR does not load. A cause the spec's author meets holds its place, so none is without one; a converter bug
names a place where it is about one definition. -/
inductive LoadCause where
  | restricted (k : Restricted) (byEngine : k.byEngine = true) (place : SpecPlace)
  | converterBug (place : Option SpecPlace)
  | handleNotFunction (place : SpecPlace) (p : Prim) (h : p.namedByFunction = true)
  /-- The engine reached a limit of its own, which neither the spec nor the converter breaks. -/
  | engineLimit

structure LoadError where
  message : String
  cause : LoadCause

/-- A converter bug about the definition at `pos` of `file`. -/
def LoadError.bugAt (file : String) (pos : At) (message : String) : LoadError :=
  ⟨message, .converterBug (some ⟨file, pos.line, pos.col⟩)⟩

/-- A converter bug about no one definition. -/
def LoadError.bug (message : String) : LoadError := ⟨message, .converterBug none⟩

/-- The failure of the global `global`, which the module at `file` defines. -/
def Failure.inGlobal (f : Failure) (file global : String) : LoadError :=
  let place : SpecPlace := ⟨file, f.pos.line, f.pos.col⟩
  ⟨s!"{global}: {f.message}", match f.cause with
    | .restricted k h => .restricted k h place
    | .converterBug => .converterBug (some place)
    | .handleNotFunction p h => .handleNotFunction place p h⟩

def LoadError.place (e : LoadError) : Option SpecPlace :=
  match e.cause with
  | .restricted _ _ place | .handleNotFunction place _ _ => some place
  | .converterBug place => place
  | .engineLimit => none

def LoadError.same (a b : LoadError) : Bool :=
  a.place == b.place && a.message == b.message

/-- Errors in the order of their places, one without a place last. -/
def LoadError.before (a b : LoadError) : Bool :=
  match a.place, b.place with
  | some x, some y => ((compare x.file y.file).then ((compare x.line y.line).then (compare x.col y.col))) != .gt
  | some _, none | none, none => true
  | none, some _ => false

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
  /-- A signature with labels is a function's, with a label per parameter. -/
  labelsOk : ∀ ls, labels = some ls → ∃ ps r, ty = .fn ps r ∧ ls.length = ps.length

def tvarsOf (acc : List String) : SurfaceTy → List String
  | .var n => if acc.contains n then acc else acc ++ [n]
  | .con _ args | .tuple args => args.attach.foldl (fun acc ⟨a, _⟩ => tvarsOf acc a) acc
  | .fn ps r => tvarsOf (ps.attach.foldl (fun acc ⟨p, _⟩ => tvarsOf acc p) acc) r
  | .hole _ => acc

def builtinName (n : String) : Bool := n == "Int" || n == "String" || n == "Bool" || n == "List"

/-- Bool is built in, as Int and String are, so the type table holds no entry for it; its variants still resolve by
name, `True` first. -/
def boolDecl : TypeDecl := { name := "Bool", params := [], variants := [⟨"True", []⟩, ⟨"False", []⟩] }

/-- Whether `n` is a name as Gleam qualifies a top-level declaration: a module path, a dot, and the declaration's own
name, of letters, digits, `_`, `/` and `.` only. A type's text and a site's global are read back by these names, so
none holds the parentheses, commas and spaces those texts are built with. -/
def qualifiedName (n : String) : Bool :=
  n.toList.contains '.' && n.toList.all fun c => c.isAlphanum || c == '_' || c == '/' || c == '.'

def ownedByTazuna (n : String) : Bool := DslModule.all.any fun m => (m.name ++ ".").toList.isPrefixOf n.toList

section
variable (T : List TypeDecl)

def typeIndex (name : String) : Option Nat := T.findIdx? (·.name == name)

/-- The text of a type within the table, each declared type by its name. -/
def showTy (t : Ty) (h : t.within T.length = true) : String :=
  match t, h with
  | .dsl .closure [u], h | .dsl .requestClosure [u], h => showTy u (Ty.within_dsl.1 h u (by simp))
  | t, h => match hh : t.head with
    | .named n args => applied n (args.attach.map fun ⟨u, hu⟩ => showTy u (within_head h u (by rw [hh]; exact hu)))
    | .decl i args => applied (T[i]'(decl_lt hh h)).name
      (args.attach.map fun ⟨u, hu⟩ => showTy u (within_head h u (by rw [hh]; exact hu)))
    | .tuple ts => "#(" ++ ", ".intercalate (ts.attach.map fun ⟨u, hu⟩ => showTy u (within_head h u (by rw [hh]; exact hu)))
      ++ ")"
    | .fn ps r => "fn(" ++ ", ".intercalate (ps.attach.map fun ⟨u, hu⟩ =>
        showTy u (within_head h u (by rw [hh]; exact List.mem_cons_of_mem _ hu))) ++ ") -> " ++
      showTy r (within_head h r (by rw [hh]; exact List.mem_cons_self))
    | .param k => s!"param{k}"
termination_by sizeOf t
decreasing_by all_goals first | (simp; omega) | exact Ty.sizeOf_head _ _ (by simp_all [TyHead.parts])

/-- The type a name other than `Int`, `String`, `Bool` and `List` names at these arguments: an opaque type, or a
declared one at as many arguments as it has parameters. -/
def conTy (n : String) (args : List Ty) : Except String Ty := do
  if let some t := opaqueTy? n args then return t
  let some i := typeIndex T n | throw s!"unknown type {n}"
  let some d := T[i]? | throw s!"unknown type {n}"
  if builtinName n || d.params.length != args.length then
    throw s!"type {n} takes {d.params.length} arguments, given {args.length}"
  return .adt i args (d.alts args)

/-- How many arguments the name takes as a type, `none` when it names no type: `Int`, `String`, `Bool`, `List`, an opaque
type, or a declaration of the table. -/
def conArity (n : String) : Option Nat :=
  if n == "Int" || n == "String" || n == "Bool" then some 0
  else if n == "List" then some 1
  else match opaqueTypes.find? (·.qualified == n) with
    | some o => some o.params.length
    | none => (T.find? (·.name == n)).map (·.params.length)

/-- What is wrong with a type the source writes: a name that names no type, or names one at another number of
arguments, or, where `holes` is false, a hole. -/
def writtenTyError (holes : Bool) : SurfaceTy → Option String
  | .con n args => match conArity T n with
    | none => some s!"unknown type {n}"
    | some k => if k != args.length then some s!"type {n} takes {k} arguments, given {args.length}"
      else args.attach.findSome? fun ⟨a, _⟩ => writtenTyError holes a
  | .fn ps r => (ps.attach.findSome? fun ⟨p, _⟩ => writtenTyError holes p).or (writtenTyError holes r)
  | .tuple ts => ts.attach.findSome? fun ⟨t, _⟩ => writtenTyError holes t
  | .var _ => none
  | .hole h => if holes then none else some s!"a written type has a hole {h}"

def toTy (σ : List (String × Ty)) : SurfaceTy → Except String Ty
  | .con "Int" [] => pure .int
  | .con "String" [] => pure .str
  | .con "Bool" [] => pure .bool
  | .con "List" [t] => return .list (← toTy σ t)
  | .con n args => do conTy T n (← args.attach.mapM fun ⟨a, _⟩ => toTy σ a)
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

/-- Each label's argument: the labelled one, else the next of `rest`, else none. -/
def placeAll {α} (labelled : List (String × Placed α)) :
    (labels : List (Option String)) → List α → {out : List (Option α) // out.length = labels.length}
  | [], _ => ⟨[], rfl⟩
  | l :: ls, rest => match l.bind fun l => labelled.lookup l with
    | some a => let ⟨o, h⟩ := placeAll labelled ls rest; ⟨some a.value :: o, by simp [h]⟩
    | none => match rest with
      | x :: xs => let ⟨o, h⟩ := placeAll labelled ls xs; ⟨some x :: o, by simp [h]⟩
      | [] => let ⟨o, h⟩ := placeAll labelled ls []; ⟨none :: o, by simp [h]⟩

def place {α} (pos : At) (what : String) (labels : List (Option String)) (first : List α) (args : List (Placed α))
    (last : List α) (spread : Bool) : E {out : List (Option α) // out.length = labels.length} := do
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
  return placeAll labelled labels rest

end Tazuna.Ir.Elab
