import Tazuna.Ir.Core
import Tazuna.Ir.Literal
import Tazuna.Ir.Restricted
import Tazuna.Ir.Surface

/-! Elaboration of the converter's IR into typed terms. This is where Gleam's surface syntax gets its meaning:

- Arguments: labelled arguments go to the parameter or field with that label; unlabelled ones fill the remaining
  places in order. Positional arguments must appear in source order.
- `a |> f(b)` is `f(a, b)` when `f` takes one more argument than given, and `f(b)(a)` otherwise; `a |> f` is `f(a)`.
- `use p <- f(a)` followed by the rest of the block is `f(a, fn(p) { rest })`, the callback filling a place like an
  unlabelled argument written last. A `use` call node's type is the type of that whole call; so is the type of a call
  node a pipe inserts into.
- `let p = e` followed by the rest of the block matches `e` against `p`, which must match every value. A block that ends
  with `let p = e` has the value of `e`.
- `case a, b { p, q | r, s -> .. }` matches the tuple `#(a, b)`; each alternative is its own clause.
- A labelled argument or pattern without a value is the variable named by the label. -/

namespace Tazuna.Ir.Elab

open Surface (SurfaceTy At)

inductive Cause where
  | restricted (k : Restricted)
  | converterBug
deriving Inhabited

structure Failure where
  pos : Option At
  message : String
  cause : Cause
deriving Inhabited

abbrev E := Except Failure

def fail {α} (pos : At) (msg : String) : E α := throw ⟨some pos, msg, .converterBug⟩

def refuse {α} (k : Restricted) (pos : At) (msg : String) : E α := throw ⟨some pos, msg, .restricted k⟩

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

structure Sig where
  tvars : List String
  labels : Option (List (Option String))
  ty : SurfaceTy

def tvarsOf (acc : List String) : SurfaceTy → List String
  | .var n => if acc.contains n then acc else acc ++ [n]
  | .con _ args | .tuple args => args.attach.foldl (fun acc ⟨a, _⟩ => tvarsOf acc a) acc
  | .fn ps r => tvarsOf (ps.attach.foldl (fun acc ⟨p, _⟩ => tvarsOf acc p) acc) r
  | .hole _ => acc

def builtinName (n : String) : Bool := n == "Int" || n == "String" || n == "List"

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
  | .con "List" [t] => return .list (← toTy σ t)
  | .con n args => do
    let args ← args.attach.mapM fun ⟨a, _⟩ => toTy σ a
    if let some t := opaqueTy? n args then return t
    let some i := typeIndex T n | throw s!"unknown type {n}"
    let some d := T[i]? | throw s!"unknown type {n}"
    if builtinName n || d.params.length != args.length then
      throw s!"type {n} takes {d.params.length} arguments, given {args.length}"
    return if i == PreludeTy.bool.index then .bool else .adt i args (d.alts args)
  | .fn ps r => do
    let ps ← ps.attach.mapM fun ⟨p, _⟩ => toTy σ p
    return .fn ps (← toTy σ r)
  | .tuple ts => return .tuple (← ts.attach.mapM fun ⟨t, _⟩ => toTy σ t)
  | .var n => match σ.lookup n with
    | some t => pure t
    | none => throw s!"unbound type variable {n}"
  | .hole h => throw s!"a node's type has a hole {h}"

def annotationFits (σ : List (String × Ty)) (a : SurfaceTy) (t : Ty) : Bool :=
  match a, t with
  | .hole _, _ => true
  | a, .dsl .closure [t] | a, .dsl .effectClosure [t] => annotationFits σ a t
  | .var n, t => match σ.lookup n with
    | some u => (Ty.same u t).isSome
    | none => true
  | .con n args, t =>
    let fits (ts : List Ty) := args.length == ts.length && (args.attach.zip ts).all fun (⟨a, _⟩, t) => annotationFits σ a t
    match t.head with
    | .named m ts => n == m && fits ts
    | .decl i ts => typeIndex T n == some i && fits ts
    | .tuple _ | .fn .. | .param _ => false
  | .fn ps r, .fn qs u =>
    ps.length == qs.length && (ps.attach.zip qs).all (fun (⟨a, _⟩, t) => annotationFits σ a t) && annotationFits σ r u
  | .tuple as, .tuple ts => as.length == ts.length && (as.attach.zip ts).all fun (⟨a, _⟩, t) => annotationFits σ a t
  | _, _ => false
termination_by (sizeOf a, sizeOf t)
decreasing_by all_goals first
  | (apply Prod.Lex.left; simp_all; first | omega | (have := List.sizeOf_lt_of_mem ‹_›; omega))
  | (apply Prod.Lex.right; simp; omega)

end

abbrev Scope := List (String × Ty)

def ctx (sc : Scope) : List Ty := sc.map Prod.snd

/-- The first binding whose type holds a function, in a scope that holds one. -/
def firstHoldingFn : (sc : Scope) → Ty.holdsFns (ctx sc) = true → String
  | (n, t) :: sc, h => if ht : t.holdsFn then n else firstHoldingFn sc (by simpa [ctx, Ty.holdsFns, ht] using h)
  | [], h => absurd h (by simp [ctx, Ty.holdsFns])

/-- The first binding whose type is no data, with that type, in a scope that is no data. -/
def firstNonData : (sc : Scope) → Ty.isDatas (ctx sc) = false → String × Ty
  | (n, t) :: sc, h => if ht : t.isData then firstNonData sc (by simpa [ctx, Ty.isDatas, ht] using h) else (n, t)
  | [], h => absurd h (by simp [ctx, Ty.isDatas])

def lookupVar : (sc : Scope) → String → Option ((t : Ty) × Var (ctx sc) t)
  | [], _ => none
  | (n, t) :: sc, x =>
    if n == x then some ⟨t, .here⟩ else (lookupVar sc x).map fun ⟨u, v⟩ => ⟨u, .there v⟩

def castList {F : List Ty → Type} {a b : List Ty} (pos : At) (x : F a) : E (F b) :=
  match Ty.sames a b with
  | some ⟨h⟩ => pure (h ▸ x)
  | none => fail pos "internal: context mismatch"

section Patterns
variable (T : List TypeDecl) (σ : List (String × Ty))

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

def castPat {Δ : List Ty} (pos : At) (u t : Ty) (p : Pat u Δ) : E (Pat t Δ) :=
  match Ty.same u t with
  | some ⟨h⟩ => pure (h ▸ p)
  | none => do fail pos s!"pattern for {← showTy T u} on {← showTy T t}"

def checkPatTy (pos : At) (ann : SurfaceTy) (t : Ty) : E Unit := do
  unless annotationFits T σ ann t do fail pos s!"pattern annotated with a type that is not {← showTy T t}"

def lookupDecl (pos : At) (name : String) : E ((i : Nat) × (d : TypeDecl) × PLift (T[i]? = some d)) := do
  let some i := typeIndex T name | fail pos s!"unknown type {name}"
  match h : T[i]? with
  | some d => pure ⟨i, d, ⟨h⟩⟩
  | none => fail pos s!"unknown type {name}"

def variantIndex (pos : At) (d : TypeDecl) (vs : List (Alt Ty)) (name : String) :
    E (Fin vs.length × List (Option String)) :=
  match d.variants.findIdx? (·.name == name) with
  | some k => match d.variants[k]? with
    | some v => if hk : k < vs.length then pure (⟨k, hk⟩, v.fields.map (·.label)) else fail pos "internal: variant index"
    | none => fail pos "internal: variant index"
  | none => fail pos s!"{d.name} has no variant {name}"

-- Open (L2): recursion on patterns `place` reorders; no measure states that it passes on only the given ones.
set_option linter.tazuna.partialDef false in
mutual
partial def elabPat (t : Ty) : Surface.Pat → E ((Δ : Scope) × Pat t (ctx Δ))
  | .mk pos ann node => do
    checkPatTy T σ pos ann t
    match node with
    | .discard _ => pure ⟨[], .wild⟩
    | .var n => pure ⟨[(n, t)], .bind⟩
    | .int text =>
      let some n := Literal.parseInt text | fail pos s!"not a Gleam Int literal: {text}"
      match Ty.same .int t with
      | some ⟨h⟩ => pure ⟨[], h ▸ .int n⟩
      | none => fail pos s!"Int pattern on {← showTy T t}"
    | .str text =>
      let s ← strLit pos text
      match Ty.same .str t with
      | some ⟨h⟩ => pure ⟨[], h ▸ .str s⟩
      | none => fail pos s!"String pattern on {← showTy T t}"
    | .tuple items =>
      match t with
      | .tuple ts =>
        unless ts.length == items.length do fail pos s!"tuple pattern of {items.length} on {← showTy T (.tuple ts)}"
        let ⟨Δ, ps⟩ ← elabPats ts items
        pure ⟨Δ, ← castPat T pos (.tuple ts) t (.tuple ps)⟩
      | t => fail pos s!"tuple pattern on {← showTy T t}"
    | .ctor type variant args spread =>
      let ⟨i, d, _⟩ ← lookupDecl T pos type
      match t with
      | .bool =>
      unless i == PreludeTy.bool.index && args.isEmpty && !spread do fail pos s!"{type}.{variant} pattern on Bool"
      let (v, _) ← variantIndex pos d Ty.boolAlts variant
      pure ⟨[], ← castPat T pos .bool t (.bool (v.val == 0))⟩
      | .adt j targs vs =>
      unless i == j do fail pos s!"{type}.{variant} pattern on {← showTy T t}"
      let (v, labels) ← variantIndex pos d vs variant
      let placed := args.map fun | .mk p l pat => ({ pos := p, label := l, value := pat } : Placed _)
      let slots ← place pos s!"pattern {variant}" labels [] placed [] spread
      let pats := (slots.zip labels).map fun
        | (some (some p), _) => p
        | (some none, some l) => .mk pos (.hole "_") (.var l)
        | _ => .mk pos (.hole "_") (.discard "_")
      let ⟨Δ, ps⟩ ← elabPats (vs.get v).fields pats
      pure ⟨Δ, ← castPat T pos (.adt j targs vs) t (.ctor v ps)⟩
      | t => fail pos s!"{type}.{variant} pattern on {← showTy T t}"
    | .as p n =>
      let ⟨Δ, p'⟩ ← elabPat t p
      let p'' ← castList (F := Pat t) pos (Pat.as p')
      pure ⟨Δ ++ [(n, t)], p''⟩

partial def elabPats : (ts : List Ty) → List Surface.Pat → E ((Δ : Scope) × Pats ts (ctx Δ))
  | [], [] => pure ⟨[], .nil⟩
  | t :: ts, p :: ps => do
    let ⟨Δ, p'⟩ ← elabPat t p
    let ⟨Δ', ps'⟩ ← elabPats ts ps
    let r ← castList (F := Pats (t :: ts)) (match p with | .mk pos .. => pos) (Pats.cons p' ps')
    pure ⟨Δ ++ Δ', r⟩
  | _, _ => throw ⟨none, "internal: pattern count", .converterBug⟩
end

def elabPatTop (pos : At) (t : Ty) (p : Surface.Pat) : E ((Δ : Scope) × Pat t (ctx Δ)) := do
  let r ← elabPat T σ t p
  if let some n := nodup (r.1.map (·.1) |>.filter (· != "")) then fail pos s!"pattern binds {n} twice"
  return r

end Patterns

def irrefutable {t : Ty} {Δ : List Ty} (pos : At) (p : Pat t Δ) : E (PLift (Exhaustive t [p.shape])) :=
  match exhaustive? t [p.shape] with
  | some h => pure h
  | none => fail pos "let pattern can fail to match"

mutual
def usesE {G Γ : List Ty} {t : Ty} (d : Nat) : ExprAt At G Γ t → List Nat
  | .var v => if d ≤ v.idx then [v.idx - d] else []
  | .int _ | .str _ | .bool _ | .global _ | .prim .. => []
  | .ctor _ es | .tuple es => usesEs d es
  | .field _ _ _ e | .index e _ | .not e | .neg e => usesE d e
  | .update e p => usesE d e ++ usesP d p
  | .call f args => usesE d f ++ usesEs d args
  | @ExprAt.lam _ _ _ ps _ body => usesE (d + ps.length) body
  | .let_ e body => usesE d e ++ usesE (d + 1) body
  | .case e cs _ => usesE d e ++ usesC d cs
  | .list items => usesI d items
  | .bin _ l r => usesE d l ++ usesE d r
  | .close _ env _ _ _ _ | .closeEffect _ env _ _ _ _ _ => usesEs d env
def usesEs {G Γ : List Ty} {ts : List Ty} (d : Nat) : ExprsAt At G Γ ts → List Nat
  | .nil => []
  | .cons e es => usesE d e ++ usesEs d es
def usesI {G Γ : List Ty} {t : Ty} (d : Nat) : ItemsAt At G Γ t → List Nat
  | .nil => []
  | .cons e es => usesE d e ++ usesI d es
def usesP {G Γ : List Ty} {ts : List Ty} (d : Nat) : PatchAt At G Γ ts → List Nat
  | .nil => []
  | .keep rest => usesP d rest
  | .set e rest => usesE d e ++ usesP d rest
def usesC {G Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (d : Nat) : ClausesAt At G Γ t r sh ne → List Nat
  | .nil => []
  | @ClausesAt.cons _ _ _ _ _ _ _ Δ _ body rest => usesE (d + Δ.length) body ++ usesC d rest
  | @ClausesAt.guarded _ _ _ _ _ _ _ Δ _ g body rest => usesE (d + Δ.length) g ++ usesE (d + Δ.length) body ++ usesC d rest
end

def varsAt {G Γ : List Ty} (pos : At) : (bs : List ((String × Ty) × Nat)) → E (ExprsAt At G Γ (bs.map (·.1.2)))
  | [] => pure .nil
  | ((_, t), i) :: bs => do
    let some v := Var.at? Γ i t | fail pos "internal: a captured variable is not in scope"
    pure (.cons (.var v) (← varsAt pos bs))

structure ElabContext (T : List TypeDecl) (G : List Ty) where
  σ : List (String × Ty)
  sigs : List (String × Sig)
  glob : String → List Ty → Option ((t : Ty) × Var G t)

inductive Slot where
  | expr (e : Surface.Expr)
  | callback (pos : At) (patterns : List (Surface.Pat × Option SurfaceTy)) (rest : List Surface.Stmt)

section Exprs
variable {T : List TypeDecl} {G : List Ty} (cx : ElabContext T G)

def toTyAt (pos : At) (t : SurfaceTy) : E Ty :=
  match toTy T cx.σ t with
  | .ok t => pure t
  | .error e => fail pos e

def typeArgs (pos : At) (n : String) (tvars : List String) (targs : List (String × SurfaceTy)) :
    E {args : List Ty // args.length = tvars.length} := do
  let keys := targs.map (·.1)
  unless keys.length == tvars.length && tvars.all keys.contains && (nodup keys).isNone do
    fail pos s!"{n} takes type arguments for [{", ".intercalate tvars}], given [{", ".intercalate keys}]"
  let rec go : (vs : List String) → E {args : List Ty // args.length = vs.length}
    | [] => pure ⟨[], rfl⟩
    | v :: vs => do
      let t ← match targs.lookup v with
        | some t => toTyAt cx pos t
        | none => fail pos s!"missing type argument {v}"
      let ⟨ts, h⟩ ← go vs
      pure ⟨t :: ts, by simp [h]⟩
  go tvars

def coerce {Γ : List Ty} (pos : At) (want got : Ty) (e : ExprAt At G Γ got) : E (ExprAt At G Γ want) :=
  let _ := cx
  match Ty.same got want with
  | some ⟨h⟩ => pure (h ▸ e)
  | none => do fail pos s!"expected {← showTy T want}, found {← showTy T got}"

def gleamTy : Ty → Ty
  | .dsl .closure [t] | .dsl .effectClosure [t] => gleamTy t
  | .list t => .list (gleamTy t)
  | .tuple ts => .tuple (ts.attach.map fun ⟨t, _⟩ => gleamTy t)
  | .fn ps r => .fn (ps.attach.map fun ⟨p, _⟩ => gleamTy p) (gleamTy r)
  | .adt i args vs => .adt i (args.attach.map fun ⟨t, _⟩ => gleamTy t)
      (vs.attach.map fun ⟨a, _ha⟩ => { a with fields := a.fields.attach.map fun ⟨f, _hf⟩ => gleamTy f })
  | .bag t => .bag (gleamTy t)
  | .table k v => .table (gleamTy k) (gleamTy v)
  | .dsl k args => .dsl k (args.attach.map fun ⟨t, _⟩ => gleamTy t)
  | t => t
termination_by t => sizeOf t
decreasing_by all_goals first
  | (have h1 := List.sizeOf_lt_of_mem _hf; have h2 := List.sizeOf_lt_of_mem _ha
     have h3 : sizeOf a.fields < sizeOf a := by cases a; simp only [Alt.mk.sizeOf_spec]; omega
     simp only [Ty.adt.sizeOf_spec]; omega)
  | (simp; done)
  | (simp; omega)
  | (simp_all; have := List.sizeOf_lt_of_mem ‹_›; omega)

def annotated {Γ : List Ty} (pos : At) (ann : SurfaceTy) (r : (t : Ty) × ExprAt At G Γ t) : E ((t : Ty) × ExprAt At G Γ t) := do
  if let .hole _ := ann then return r
  let want ← toTyAt cx pos ann
  match Ty.same (gleamTy r.1) want with
  | some _ => pure r
  | none => fail pos s!"annotated {← showTy T want}, computed {← showTy T r.1}"

def elabBin {Γ : List Ty} (pos : At) (op : String) (a : Ty) (l : ExprAt At G Γ a) (b : Ty) (r : ExprAt At G Γ b) :
    E ((c : Ty) × ExprAt At G Γ c) := do
  let ints (o : BinOp .int .int .int) : E ((c : Ty) × ExprAt At G Γ c) := do
    return ⟨.int, ExprAt.bin o (← coerce cx pos .int a l) (← coerce cx pos .int b r)⟩
  let cmp (o : BinOp .int .int .bool) : E ((c : Ty) × ExprAt At G Γ c) := do
    return ⟨.bool, ExprAt.bin o (← coerce cx pos .int a l) (← coerce cx pos .int b r)⟩
  let logic (o : BinOp .bool .bool .bool) : E ((c : Ty) × ExprAt At G Γ c) := do
    return ⟨.bool, ExprAt.bin o (← coerce cx pos .bool a l) (← coerce cx pos .bool b r)⟩
  match op with
  | "+" => ints .add | "-" => ints .sub | "*" => ints .mul | "/" => ints .div | "%" => ints .mod
  | "<" => cmp .lt | "<=" => cmp .le | ">" => cmp .gt | ">=" => cmp .ge
  | "&&" => logic .and | "||" => logic .or
  | "<>" => return ⟨.str, ExprAt.bin .concat (← coerce cx pos .str a l) (← coerce cx pos .str b r)⟩
  | "==" | "!=" =>
    if h : a.comparable = true then
      let r ← coerce cx pos a b r
      return ⟨.bool, ExprAt.bin (if op == "==" then .eq h else .ne h) l r⟩
    else refuse .incomparable pos s!"`{op}` on {← showTy T a}, which holds functions: Gleam compares functions by \
      reference, which means nothing in a spec"
  | _ => fail pos s!"unknown operator {op}"

def shorthand (pos : At) (label : String) : Surface.Expr := .mk pos (.hole "_") (.var label)

/-! Eta expansion: a constructor used as a value and a function capture mean the functions Lean writes here. Their
parameters are named with `$`, which no Gleam name contains. -/

def etaCtor (pos : At) (ann : SurfaceTy) (type variant : String) (ps : List SurfaceTy) (r : SurfaceTy) : Surface.Expr :=
  let names := ps.mapIdx fun k _ => s!"${k}"
  let at_ (k : Nat) : At := ⟨pos.line, pos.col + k⟩
  .mk pos ann (.lam ((names.zip ps).map fun (n, p) => .mk n p none) none
    (.mk pos r (.ctor type variant ((names.zip ps).zipIdx.map fun ((n, p), k) =>
      .value (at_ k) none (.mk (at_ k) p (.var n))))))

def etaCapture (pos : At) (ann p r : SurfaceTy) (label : Option String) (f : Surface.Expr)
    (before after : List Surface.Arg) : Surface.Expr :=
  let holePos := match before.getLast? with
    | some (.value ⟨l, c⟩ ..) | some (.shorthand ⟨l, c⟩ _) => ⟨l, c + 1⟩
    | none => pos
  let args := before ++ [.value holePos label (.mk holePos p (.var "$"))] ++ after
  let body : Surface.Node := match f with
    | .mk _ _ (.ctor type variant []) => .ctor type variant args
    | _ => .call f args
  .mk pos ann (.lam [.mk "$" p none] none (.mk pos r body))

def placedArgs (args : List Surface.Arg) : List (Placed Slot) :=
  args.map fun
    | .value pos label v => { pos, label, value := .expr v }
    | .shorthand pos label => { pos, label := some label, value := .expr (shorthand pos label) }

/-- The function a global name refers to, with the parameter labels its declaration gives, if it gives them. -/
def elabRef (sc : Scope) (pos : At) (n : String) (targs : List (String × SurfaceTy)) :
    E (((t : Ty) × ExprAt At G (ctx sc) t) × Option (List (Option String))) := do
  if let some p := Prim.byName? n then
    let ⟨args, hl⟩ ← typeArgs cx pos n p.sig.tvars targs
    if h : p.ok args = true then return (⟨_, .prim p args h⟩, some p.labels) else
    let arg (k : Fin p.sig.tvars.length) : Ty := args[k.val]'(by have := k.isLt; omega)
    match hk : p.sig.needsEq.find? fun k => !(arg k).comparable with
    | some k =>
      refuse .incomparable pos s!"{n} compares values of its type {p.sig.tvars[k]}, here {← showTy T (arg k)}, \
        which holds functions"
    | none =>
    match ht : args.find? (!·.isData) with
    | some t =>
      let named ← (p.sig.tvars.zip args).mapM fun (v, t) => do pure s!"{v} = {← showTy T t}"
      refuse .structureValue pos s!"{n} keeps its values as data, but {← showTy T t} holds a structure value, \
        which has no constant ({", ".intercalate named})"
    | none =>
      have h1 := List.find?_eq_none.1 hk
      have h2 := List.find?_eq_none.1 ht
      absurd (Prim.ok_iff.2 ⟨hl, fun k hk => by simpa using h1 k hk, fun _ t ht => by simpa using h2 t ht⟩) h
  let some sig := cx.sigs.lookup n | fail pos s!"unknown global {n}"
  let ⟨args, _⟩ ← typeArgs cx pos n sig.tvars targs
  let some ⟨t, v⟩ := cx.glob n args | fail pos s!"internal: {n} is not elaborated"
  return (⟨t, .global v⟩, sig.labels)

-- Open (L2): recursion on expressions `place`, pipes and `use` rewrite; no measure states it yet.
set_option linter.tazuna.partialDef false in
mutual
partial def elabExpr (sc : Scope) : Surface.Expr → E ((t : Ty) × ExprAt At G (ctx sc) t)
  | .mk pos ann node => do
    let r : (t : Ty) × ExprAt At G (ctx sc) t ← match node with
    | .int text =>
      let some n := Literal.parseInt text | fail pos s!"not a Gleam Int literal: {text}"
      pure ⟨.int, .int n⟩
    | .str text =>
      let s ← strLit pos text
      pure ⟨.str, .str s⟩
    | .var n =>
      let some ⟨t, v⟩ := lookupVar sc n | fail pos s!"unbound variable {n}"
      pure ⟨t, .var v⟩
    | .ref n targs => (·.1) <$> elabRef cx sc pos n targs
    | .ctor type variant [] =>
      match ann with
      | .fn ps r => elabExpr sc (etaCtor pos ann type variant ps r)
      | _ => elabCtor sc pos ann type variant []
    | .ctor type variant args => elabCtor sc pos ann type variant args
    | .capture label f before after =>
      let .fn [p] r := ann | fail pos "a capture annotated with a type that is no function of one argument"
      elabExpr sc (etaCapture pos ann p r label f before after)
    | .field record label =>
      let ⟨rt, re⟩ ← elabExpr sc record
      let .adt i targs vs := rt | fail pos s!"field {label} of {← showTy T rt}"
      let re ← coerce cx pos (.adt i targs vs) rt re
      let some d := T[i]? | fail pos "internal: type index"
      let some (k, ft) := d.accessor label
        | fail pos s!"{d.name} has no field labelled {label} shared by every variant"
      let ft := ft.inst targs
      let some ⟨hk⟩ := Ty.fieldAt k ft vs | fail pos s!"internal: field {label} of {← showTy T rt}"
      pure ⟨ft, .field label k hk re⟩
    | .index tuple k =>
      let ⟨tt, te⟩ ← elabExpr sc tuple
      let .tuple ts := tt | fail pos s!"index {k} of {← showTy T tt}"
      let te ← coerce cx pos (.tuple ts) tt te
      if hk : k < ts.length then pure ⟨ts.get ⟨k, hk⟩, .index te ⟨k, hk⟩⟩
      else fail pos s!"index {k} of a tuple of {ts.length}"
    | .update type variant record fields =>
      let ⟨i, d, _⟩ ← lookupDecl T pos type
      let ⟨rt, re⟩ ← elabExpr sc record
      let .adt j targs vs := rt | fail pos s!"record update of {← showTy T rt}"
      unless i == j do fail pos s!"{variant} update of {← showTy T rt}"
      let (_, labels) ← variantIndex pos d vs variant
      let [fs] := vs | fail pos s!"record update on {type}, which has several variants"
      let given ← fields.mapM fun
        | .value _ (some l) e => pure (l, Slot.expr e)
        | .shorthand p l => pure (l, Slot.expr (shorthand p l))
        | .value p none _ => fail p "a record update field needs a label"
      if let some l := nodup (given.map (·.1)) then fail pos s!"record update sets {l} twice"
      for (l, _) in given do
        unless labels.contains (some l) do fail pos s!"{variant} has no field labelled {l}"
      let re ← coerce cx pos (.adt i targs [fs]) rt re
      let p ← elabPatch sc pos labels fs.fields given
      pure ⟨.adt i targs [fs], .update re p⟩
    | .call f args => elabCall sc pos f args [] []
    | .pipe left right =>
      let piped := Slot.expr left
      match right with
      | .mk rpos rann (.call f args) =>
        let ⟨ft, _⟩ ← elabExpr sc f
        match ft with
        | .fn ps _ =>
          if ps.length == args.length + 1 then
            annotated cx rpos rann (← elabCall sc rpos f args [piped] [])
          else applyTo sc pos right piped
        | _ => applyTo sc pos right piped
      | _ => applyTo sc pos right piped
    | .lam params ret body =>
      let tys ← params.mapM fun | .mk _ t _ => toTyAt cx pos t
      for (p, t) in params.zip tys do
        let .mk n _ a := p
        if let some a := a then
          unless annotationFits T cx.σ a t do fail pos s!"parameter {n} annotated with a type that is not {← showTy T t}"
      let pl : Scope := (params.map fun | .mk n _ _ => n).zip tys
      let ⟨bt, be⟩ ← elabExpr (pl ++ sc) body
      if let some a := ret then
        unless annotationFits T cx.σ a bt do fail pos s!"return annotated with a type that is not {← showTy T bt}"
      let be ← castList (F := fun Γ => ExprAt At G Γ bt) pos be (b := tys ++ ctx sc)
      pure ⟨.fn tys bt, .lam be⟩
    | .block stmts => elabBlock sc pos stmts
    | .case subjects clauses =>
      let want ← toTyAt cx pos ann
      match subjects with
      | [s] =>
        let ⟨st, se⟩ ← elabExpr sc s
        let ⟨sh, true, cs⟩ ← elabClauses sc pos st want (fun alt => match alt with
          | [p] => elabPatTop T cx.σ pos st p
          | _ => fail pos "a clause alternative has a pattern per subject") clauses
          | fail pos "a case has no clauses"
        let some ⟨hc⟩ := exhaustive? st sh | fail pos "case is not exhaustive"
        pure ⟨want, .case se cs hc⟩
      | _ =>
        let ⟨sts, ses⟩ ← elabExprs sc subjects
        let ⟨sh, true, cs⟩ ← elabClauses sc pos (.tuple sts) want (fun alt => do
          unless alt.length == sts.length do fail pos "a clause alternative has a pattern per subject"
          let ⟨Δ, ps⟩ ← elabPats T cx.σ sts alt
          if let some n := nodup (Δ.map (·.1) |>.filter (· != "")) then fail pos s!"pattern binds {n} twice"
          pure ⟨Δ, .tuple ps⟩) clauses
          | fail pos "a case has no clauses"
        let some ⟨hc⟩ := exhaustive? (.tuple sts) sh | fail pos "case is not exhaustive"
        pure ⟨want, .case (.tuple ses) cs hc⟩
    | .list items =>
      let want ← toTyAt cx pos ann
      let .list t := want | fail pos s!"list annotated {← showTy T want}"
      pure ⟨.list t, .list (← elabItems sc t items)⟩
    | .tuple items =>
      let ⟨ts, es⟩ ← elabExprs sc items
      pure ⟨.tuple ts, .tuple es⟩
    | .bin op l r =>
      let ⟨lt, le⟩ ← elabExpr sc l
      let ⟨rt, re⟩ ← elabExpr sc r
      elabBin cx pos op lt le rt re
    | .un op e =>
      let ⟨t, e⟩ ← elabExpr sc e
      match op with
      | "!" => pure ⟨.bool, .not (← coerce cx pos .bool t e)⟩
      | "-" => pure ⟨.int, .neg (← coerce cx pos .int t e)⟩
      | _ => fail pos s!"unknown operator {op}"
    annotated cx pos ann r

partial def elabCtor (sc : Scope) (pos : At) (ann : SurfaceTy) (type variant : String) (args : List Surface.Arg) :
    E ((t : Ty) × ExprAt At G (ctx sc) t) := do
  let ⟨i, d, _⟩ ← lookupDecl T pos type
  let want ← toTyAt cx pos ann
  if want matches .bool then
    unless i == PreludeTy.bool.index && args.isEmpty do fail pos s!"{type}.{variant} annotated Bool"
    let (v, _) ← variantIndex pos d Ty.boolAlts variant
    return ⟨.bool, .bool (v.val == 0)⟩
  let .adt j targs vs := want | fail pos s!"{type}.{variant} annotated {← showTy T want}"
  unless i == j do fail pos s!"{type}.{variant} annotated {← showTy T want}"
  let (v, labels) ← variantIndex pos d vs variant
  if args.isEmpty && !labels.isEmpty then
    fail pos s!"{variant} used as a function value"
  let slots ← place pos s!"constructor {variant}" labels [] (placedArgs args) [] false
  let es ← elabSlots sc pos (vs.get v).fields slots
  pure ⟨.adt i targs vs, .ctor v es⟩

partial def elabCall (sc : Scope) (pos : At) (f : Surface.Expr) (args : List Surface.Arg)
    (first last : List Slot) : E ((t : Ty) × ExprAt At G (ctx sc) t) := do
  let (⟨ft, fe⟩, callee) ← match f with
    | .mk fpos fann (.ref n targs) => do
      let (r, labels) ← elabRef cx sc fpos n targs
      pure (← annotated cx fpos fann r, some (n, labels))
    | _ => pure (← elabExpr sc f, none)
  let .fn ps r := ft | fail pos s!"call of {← showTy T ft}"
  let fe ← coerce cx pos (.fn ps r) ft fe
  -- A constant holding a function, and a function value, take every argument by position.
  let (what, labels) := match callee with
    | some (n, some labels) => (n, labels)
    | some (n, none) => (n, ps.map fun _ => none)
    | none => ("the function", ps.map fun _ => none)
  let slots ← place pos what labels first (placedArgs args) last false
  pure ⟨r, .call fe (← elabSlots sc pos ps slots)⟩

partial def applyTo (sc : Scope) (pos : At) (f : Surface.Expr) (arg : Slot) :
    E ((t : Ty) × ExprAt At G (ctx sc) t) := do
  let ⟨ft, fe⟩ ← elabExpr sc f
  let .fn [p] r := ft | fail pos s!"pipe into {← showTy T ft}, which does not take one argument"
  let fe ← coerce cx pos (.fn [p] r) ft fe
  pure ⟨r, .call fe (.cons (← elabSlot sc p arg) .nil)⟩

partial def elabKept {r : Ty} (sc : Scope) (u : Ty) (pos : At) (src : Slot)
    (close : {Γ' : List Ty} → At → ExprsAt At G (ctx sc) Γ' → (Ty.tuple Γ').isData = true →
      (Ty.tuple Γ').holdsFn = false → ExprAt At G Γ' u → E (ExprAt At G (ctx sc) r)) : E (ExprAt At G (ctx sc) r) := do
  let source (sc : Scope) : E (ExprAt At G (ctx sc) u) := match src with
    | .expr e => do
      let ⟨u0, x⟩ ← elabExpr sc e
      coerce cx e.pos u u0 x
    | .callback pos pats rest => do
      let .fn ps ret := u | fail pos s!"use callback where {← showTy T u} is expected"
      coerce cx pos u (.fn ps ret) (← elabUse sc pos pats rest ps ret)
  let used := usesE 0 (← source sc)
  let bs := sc.zipIdx.filter fun (_, i) => used.contains i
  let sc' : Scope := bs.map (·.1)
  let body ← source sc'
  let env ← varsAt pos bs
  let env ← castList (F := fun Γ' => ExprsAt At G (ctx sc) Γ') pos env (b := ctx sc')
  if hF : (Ty.tuple (ctx sc')).holdsFn = true then
    if let .expr (.mk _ _ (.var x)) := src then
      refuse .keptCapture pos s!"the function kept here is the local function `{x}`, which Lean cannot keep as \
        data: define it at the top level and pass it by name"
    let n := firstHoldingFn sc' (by simpa [Ty.holdsFn] using hF)
    refuse .keptCapture pos s!"a function the spec keeps captures `{n}`, which holds a function Lean cannot keep as \
      data: define the function at the top level and call it by name"
  else if hΓ : (Ty.tuple (ctx sc')).isData = true then close pos env hΓ (by simpa using hF) body
  else
    let (n, t) := firstNonData sc' (by simpa [Ty.isData] using hΓ)
    refuse .keptCapture pos s!"a function the spec keeps captures `{n}`, which holds a {← showTy T t}, a structure \
      value Lean cannot keep as data: capture only the data the function reads"

partial def elabUse (sc : Scope) (pos : At) (pats : List (Surface.Pat × Option SurfaceTy)) (rest : List Surface.Stmt)
    (ps : List Ty) (r : Ty) : E (ExprAt At G (ctx sc) (.fn ps r)) := do
  unless ps.length == pats.length do fail pos s!"use binds {pats.length} values; the callback takes {ps.length}"
  for ((_, ann), t) in pats.zip ps do
    if let some a := ann then
      unless annotationFits T cx.σ a t do fail pos s!"use pattern annotated with a type that is not {← showTy T t}"
  let named := pats.mapIdx fun k (p, _) => match p with
    | .mk _ _ (.var n) => (n, none)
    | .mk _ _ (.discard _) => ("", none)
    | p => (s!"use pattern {k}", some p)
  let lets := named.filterMap fun (n, p) => p.map fun p => Surface.Stmt.let_ pos p none (.mk pos (.hole "_") (.var n))
  let pl : Scope := (named.map (·.1)).zip ps
  let ⟨bt, be⟩ ← elabBlock (pl ++ sc) pos (lets ++ rest)
  let be ← coerce cx pos r bt be
  let be ← castList (F := fun Γ => ExprAt At G Γ r) pos be (b := ps ++ ctx sc)
  pure (.lam be)

partial def elabSlot (sc : Scope) (t : Ty) (src : Slot) : E (ExprAt At G (ctx sc) t) := do
  let pos := match src with
    | .expr e => e.pos
    | .callback pos .. => pos
  if let .dsl .closure [u] := t then
    let k ← elabKept sc u pos src fun site env hΓ hF body =>
      if ht : u.isData = true then pure (.close site env hΓ hF ht body)
      else do refuse .structureValue pos s!"a function the spec keeps has the type {← showTy T u}, which holds a \
        structure value, and a structure value has no constant"
    return ← coerce cx pos t (.dsl .closure [u]) k
  if let .dsl .effectClosure [.fn ps r] := t then
    let k ← elabKept sc (.fn ps r) pos src fun site env hΓ hF body =>
      if hps : (Ty.tuple ps).isData = true then
        if hr : r.isData = false then pure (.closeEffect site env hΓ hF hps hr body)
        else do fail pos s!"internal: a kept function returning effects returns {← showTy T r}, which is data"
      else do refuse .structureValue pos s!"a function the spec keeps takes {← showTy T (.tuple ps)}, which holds a \
        structure value, and a structure value has no constant"
    return ← coerce cx pos t (.dsl .effectClosure [.fn ps r]) k
  match src with
  | .expr e =>
    let ⟨u, x⟩ ← elabExpr sc e
    coerce cx e.pos t u x
  | .callback pos pats rest =>
    let .fn ps r := t | fail pos s!"use callback where {← showTy T t} is expected"
    coerce cx pos t (.fn ps r) (← elabUse sc pos pats rest ps r)

partial def elabSlots (sc : Scope) (pos : At) :
    (ts : List Ty) → List (Option Slot) → E (ExprsAt At G (ctx sc) ts)
  | [], [] => pure .nil
  | t :: ts, some s :: ss => do pure (.cons (← elabSlot sc t s) (← elabSlots sc pos ts ss))
  | _ :: _, none :: _ => fail pos "an argument is missing"
  | _, _ => fail pos "internal: argument count"

partial def elabPatch (sc : Scope) (pos : At) :
    List (Option String) → (ts : List Ty) → List (String × Slot) → E (PatchAt At G (ctx sc) ts)
  | l :: ls, t :: ts, given => do
    let rest ← elabPatch sc pos ls ts given
    match l.bind fun l => given.lookup l with
    | some s => pure (.set (← elabSlot sc t s) rest)
    | none => pure (.keep rest)
  | [], [], _ => pure .nil
  | _, _, _ => fail pos "internal: field count"

partial def elabExprs (sc : Scope) : List Surface.Expr → E ((ts : List Ty) × ExprsAt At G (ctx sc) ts)
  | [] => pure ⟨[], .nil⟩
  | e :: es => do
    let ⟨t, x⟩ ← elabExpr sc e
    let ⟨ts, xs⟩ ← elabExprs sc es
    pure ⟨t :: ts, .cons x xs⟩

partial def elabItems (sc : Scope) (t : Ty) : List Surface.Expr → E (ItemsAt At G (ctx sc) t)
  | [] => pure .nil
  | e :: es => do
    let ⟨u, x⟩ ← elabExpr sc e
    pure (.cons (← coerce cx e.pos t u x) (← elabItems sc t es))

partial def elabLetValue (sc : Scope) (pos : At) (ann : Option SurfaceTy) (value : Surface.Expr) :
    E ((t : Ty) × ExprAt At G (ctx sc) t) := do
  let ⟨t, x⟩ ← elabExpr sc value
  if let some a := ann then
    unless annotationFits T cx.σ a t do fail pos s!"let annotated with a type that is not {← showTy T t}"
  pure ⟨t, x⟩

partial def elabBlock (sc : Scope) (pos : At) : List Surface.Stmt → E ((t : Ty) × ExprAt At G (ctx sc) t)
  | [] => fail pos "empty block"
  | [.expr e] => elabExpr sc e
  | [.let_ p pat ann value] => do
    let ⟨t, x⟩ ← elabLetValue sc p ann value
    let ⟨_, pat'⟩ ← elabPatTop T cx.σ p t pat
    let _ ← irrefutable p pat'
    pure ⟨t, x⟩
  | [.use p ..] => fail p "a block ends with use"
  | .expr e :: rest => do
    let ⟨t, x⟩ ← elabExpr sc e
    let ⟨r, body⟩ ← elabBlock (("", t) :: sc) pos rest
    pure ⟨r, .let_ x body⟩
  | .let_ p pat ann value :: rest => do
    let ⟨t, x⟩ ← elabLetValue sc p ann value
    match pat with
    | .mk ppos pann (.var n) =>
      checkPatTy T cx.σ ppos pann t
      let ⟨r, body⟩ ← elabBlock ((n, t) :: sc) pos rest
      pure ⟨r, .let_ x body⟩
    | _ =>
      let ⟨Δ, pat'⟩ ← elabPatTop T cx.σ p t pat
      let ⟨hc⟩ ← irrefutable p pat'
      let ⟨r, body⟩ ← elabBlock (Δ ++ sc) pos rest
      let body ← castList (F := fun Γ => ExprAt At G Γ r) p body (b := ctx Δ ++ ctx sc)
      pure ⟨r, .case x (.cons pat' body .nil) hc⟩
  | .use p pats call :: rest => do
    let cb := Slot.callback p pats rest
    match call with
    | .mk cpos cann (.call f args) => annotated cx cpos cann (← elabCall sc cpos f args [] [cb])
    | f => elabCall sc p f [] [] [cb]

partial def elabClauses (sc : Scope) (pos : At) (st r : Ty)
    (pat : List Surface.Pat → E ((Δ : Scope) × Pat st (ctx Δ))) :
    List Surface.Clause → E ((sh : List Shape) × (ne : Bool) × ClausesAt At G (ctx sc) st r sh ne)
  | [] => pure ⟨[], _, .nil⟩
  | .mk alts guard body :: rest => do
    let rest ← elabClauses sc pos st r pat rest
    let elabAlt (alt : List Surface.Pat) (rest : (sh : List Shape) × (ne : Bool) × ClausesAt At G (ctx sc) st r sh ne) :
        E ((sh : List Shape) × (ne : Bool) × ClausesAt At G (ctx sc) st r sh ne) := do
      let ⟨Δ, p⟩ ← pat alt
      let ⟨bt, be⟩ ← elabExpr (Δ ++ sc) body
      let be ← coerce cx body.pos r bt be
      let be ← castList (F := fun Γ => ExprAt At G Γ r) pos be (b := ctx Δ ++ ctx sc)
      match guard with
      | none => pure ⟨_, _, .cons p be rest.2.2⟩
      | some g =>
        let ⟨gt, ge⟩ ← elabExpr (Δ ++ sc) g
        let ge ← coerce cx g.pos .bool gt ge
        let ge ← castList (F := fun Γ => ExprAt At G Γ .bool) pos ge (b := ctx Δ ++ ctx sc)
        pure ⟨_, _, .guarded p ge be rest.2.2⟩
    let bound ← alts.mapM fun alt => do
      let ⟨Δ, _⟩ ← pat alt
      pure ((← (Δ.filter (·.1 != "")).mapM fun (n, t) => do pure (n, ← showTy T t)).mergeSort fun a b => a.1 ≤ b.1)
    if let b :: bs := bound then
      unless bs.all (· == b) do fail pos "alternatives bind different variables"
    else fail pos "a clause has no pattern"
    alts.foldrM elabAlt rest
end

end Exprs

end Tazuna.Ir.Elab
