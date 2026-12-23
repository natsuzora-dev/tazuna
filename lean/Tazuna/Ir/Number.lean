import Tazuna.Ir.Place
import Tazuna.Ir.Surface

/-! Numbers a program's constructs, and keeps where each is written apart from the numbered program. What reads the
numbered program cannot see a position, so a position reaches no typed value, key or script. -/

namespace Tazuna.Ir.Surface

/-- A piece of `definition` numbered after the constructs at `before`. The piece is built last, when the places of the
whole IR are known: its constructs' names then hold of whatever `W` holds of the places here. -/
structure NumberedAfter (definition : DefinitionName) (before : Array At) (F : (NodeRef → Prop) → Type) where
  places : Array At
  grows : before.size ≤ places.size
  build : (W : NodeRef → Prop) → (∀ i < places.size, W ⟨definition, ⟨i⟩⟩) → F W

/-- Numbers a piece of `definition`, given the places of the constructs numbered so far. It fails at a construct written
before the one numbered ahead of it: a number says where a construct stands in the text. -/
def NumberM (definition : DefinitionName) (F : (NodeRef → Prop) → Type) : Type :=
  (before : Array At) → Except At (NumberedAfter definition before F)

variable {definition : DefinitionName}

def NumberM.pure {F : (NodeRef → Prop) → Type} (value : (W : NodeRef → Prop) → F W) : NumberM definition F :=
  fun before => .ok ⟨before, Nat.le_refl _, fun W _ => value W⟩

def NumberM.seq {F G : (NodeRef → Prop) → Type} (f : NumberM definition fun W => F W → G W)
    (x : NumberM definition F) : NumberM definition G := fun before => do
  let f ← f before
  let x ← x f.places
  return ⟨x.places, Nat.le_trans f.grows x.grows, fun W h =>
    f.build W (fun i hi => h i (Nat.lt_of_lt_of_le hi x.grows)) (x.build W h)⟩

local infixl:60 " ⊛ " => NumberM.seq

def NumberM.list {α : Type} {F : (NodeRef → Prop) → Type} (number : α → NumberM definition F) :
    List α → NumberM definition fun W => List (F W)
  | [] => .pure fun _ => []
  | x :: xs => .pure (fun _ a b => a :: b) ⊛ number x ⊛ NumberM.list number xs

def number (pos : At) : NumberM definition RefIn := fun before =>
  if before.back?.any pos.lt then .error pos
  else .ok ⟨before.push pos, by simp, fun _ h => ⟨⟨definition, ⟨before.size⟩⟩, h _ (by simp)⟩⟩

mutual
def Pat.number : Pat At → NumberM definition fun W => Pat (RefIn W)
  | .mk pos node => .pure (fun _ => .mk) ⊛ Surface.number pos ⊛ node.number
def PatNode.number : PatNode At → NumberM definition fun W => PatNode (RefIn W)
  | .discard name => .pure fun _ => .discard name
  | .var name => .pure fun _ => .var name
  | .int text => .pure fun _ => .int text
  | .str text => .pure fun _ => .str text
  | .tuple items => .pure (fun _ => .tuple) ⊛ Pat.numberAll items
  | .ctor type variant args spread => .pure (fun _ a => .ctor type variant a spread) ⊛ PatArg.numberAll args
  | .as pattern name => .pure (fun _ a => .as a name) ⊛ pattern.number
def Pat.numberAll : List (Pat At) → NumberM definition fun W => List (Pat (RefIn W))
  | [] => .pure fun _ => []
  | p :: ps => .pure (fun _ a b => a :: b) ⊛ p.number ⊛ Pat.numberAll ps
def PatArg.numberAll : List (PatArg At) → NumberM definition fun W => List (PatArg (RefIn W))
  | [] => .pure fun _ => []
  | .pattern label p :: as => .pure (fun _ a b => .pattern label a :: b) ⊛ p.number ⊛ PatArg.numberAll as
  | .shorthand pos label :: as =>
    .pure (fun _ a b => .shorthand a label :: b) ⊛ Surface.number pos ⊛ PatArg.numberAll as
end

mutual
def Expr.number : Expr At → NumberM definition fun W => Expr (RefIn W)
  | .mk pos node => .pure (fun _ => .mk) ⊛ Surface.number pos ⊛ node.number
def Node.number : Node At → NumberM definition fun W => Node (RefIn W)
  | .int text => .pure fun _ => .int text
  | .str text => .pure fun _ => .str text
  | .var name => .pure fun _ => .var name
  | .ref name => .pure fun _ => .ref name
  | .ctor type variant args => .pure (fun _ => .ctor type variant) ⊛ Arg.numberAll args
  | .field record label => .pure (fun _ a => .field a label) ⊛ record.number
  | .index tuple k => .pure (fun _ a => .index a k) ⊛ tuple.number
  | .update type variant record fields =>
    .pure (fun _ => .update type variant) ⊛ record.number ⊛ FieldUpdate.numberAll fields
  | .call fn args => .pure (fun _ => .call) ⊛ fn.number ⊛ Arg.numberAll args
  | .capture label fn before after =>
    .pure (fun _ => .capture label) ⊛ fn.number ⊛ Arg.numberAll before ⊛ Arg.numberAll after
  | .pipe left right => .pure (fun _ => .pipe) ⊛ left.number ⊛ right.number
  | .lam params ret body => .pure (fun _ => .lam params ret) ⊛ body.number
  | .block stmts => .pure (fun _ => .block) ⊛ Stmt.numberAll stmts
  | .case subjects clauses => .pure (fun _ => .case) ⊛ Expr.numberAll subjects ⊛ Clause.numberAll clauses
  | .list items => .pure (fun _ => .list) ⊛ Expr.numberAll items
  | .tuple items => .pure (fun _ => .tuple) ⊛ Expr.numberAll items
  | .bin op left right => .pure (fun _ => .bin op) ⊛ left.number ⊛ right.number
  | .un op arg => .pure (fun _ => .un op) ⊛ arg.number
def Expr.numberAll : List (Expr At) → NumberM definition fun W => List (Expr (RefIn W))
  | [] => .pure fun _ => []
  | e :: es => .pure (fun _ a b => a :: b) ⊛ e.number ⊛ Expr.numberAll es
def Arg.numberAll : List (Arg At) → NumberM definition fun W => List (Arg (RefIn W))
  | [] => .pure fun _ => []
  | .value label v :: as => .pure (fun _ a b => .value label a :: b) ⊛ v.number ⊛ Arg.numberAll as
  | .shorthand pos label :: as => .pure (fun _ a b => .shorthand a label :: b) ⊛ Surface.number pos ⊛ Arg.numberAll as
def FieldUpdate.numberAll : List (FieldUpdate At) → NumberM definition fun W => List (FieldUpdate (RefIn W))
  | [] => .pure fun _ => []
  | .mk label none :: fs => .pure (fun _ a => .mk label none :: a) ⊛ FieldUpdate.numberAll fs
  | .mk label (some v) :: fs => .pure (fun _ a b => .mk label (some a) :: b) ⊛ v.number ⊛ FieldUpdate.numberAll fs
def Stmt.numberAll : List (Stmt At) → NumberM definition fun W => List (Stmt (RefIn W))
  | [] => .pure fun _ => []
  | .let_ pos p annotation v :: ss =>
    .pure (fun _ a b c d => .let_ a b annotation c :: d) ⊛ Surface.number pos ⊛ p.number ⊛ v.number ⊛ Stmt.numberAll ss
  | .use pos ps call :: ss =>
    .pure (fun _ a b c d => .use a b c :: d) ⊛ Surface.number pos ⊛
      .list (fun (p, annotation) => .pure (fun _ a => (a, annotation)) ⊛ p.number) ps ⊛ call.number ⊛ Stmt.numberAll ss
  | .expr v :: ss => .pure (fun _ a b => .expr a :: b) ⊛ v.number ⊛ Stmt.numberAll ss
def Clause.numberAll : List (Clause At) → NumberM definition fun W => List (Clause (RefIn W))
  | [] => .pure fun _ => []
  | .mk alternatives none body :: cs =>
    .pure (fun _ a b c => .mk a none b :: c) ⊛ .list Pat.numberAll alternatives ⊛ body.number ⊛ Clause.numberAll cs
  | .mk alternatives (some guard) body :: cs =>
    .pure (fun _ a b c d => .mk a (some b) c :: d) ⊛ .list Pat.numberAll alternatives ⊛ guard.number ⊛ body.number ⊛
      Clause.numberAll cs
end

/-- A kind of top-level definition: its name, and its constructs numbered. -/
class Definition (D : Type → Type) where
  name {α : Type} : D α → DefinitionName
  number (d : D At) : NumberM (name d) fun W => {d' : D (RefIn W) // name d' = name d}

instance : Definition TypeDef where
  name t := .type t.name
  number t := .pure (fun _ a => ⟨{ t with pos := a }, rfl⟩) ⊛ Surface.number t.pos

instance : Definition FunDef where
  name f := .value f.name
  number f := .pure (fun _ a b => ⟨{ f with pos := a, body := b }, rfl⟩) ⊛ Surface.number f.pos ⊛ f.body.number

instance : Definition ConstDef where
  name c := .value c.name
  number c := .pure (fun _ a b => ⟨{ c with pos := a, value := b }, rfl⟩) ⊛ Surface.number c.pos ⊛ c.value.number

end Tazuna.Ir.Surface

namespace Tazuna.Ir

/-- Where one definition's constructs are written, each at the index its number is. -/
structure DefinitionPlaces where
  file : String
  constructs : Array Surface.At

/-- Where each definition of the IR and its constructs are written. Only a line for the spec's author looks a place
up. -/
abbrev SourceMap := List (DefinitionName × DefinitionPlaces)

def SourceMap.place (places : SourceMap) (ref : NodeRef) : Option SpecPlace := do
  let d ← places.lookup ref.definition
  let pos ← d.constructs[ref.node.index]?
  return ⟨d.file, pos.line, pos.col⟩

/-- `ref` names a construct the IR writes. -/
def SourceMap.Writes (places : SourceMap) (ref : NodeRef) : Prop := (places.place ref).isSome = true

def SourceMap.at (places : SourceMap) (ref : RefIn places.Writes) : SpecPlace := (places.place ref.ref).get ref.holds

theorem SourceMap.writes : {places : SourceMap} → (places.map (·.1)).Nodup → {name : DefinitionName} →
    {d : DefinitionPlaces} → (name, d) ∈ places → ∀ i < d.constructs.size, places.Writes ⟨name, ⟨i⟩⟩
  | (n, d') :: rest, hn, name, d, hm, i, hi => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hm with h | h
    · cases h
      simp [SourceMap.Writes, SourceMap.place, hi]
    · have hne : (name == n) = false := by
        simpa using fun he : name = n => hn.1 (he ▸ List.mem_map_of_mem (f := (·.1)) h)
      have := SourceMap.writes hn.2 h i hi
      simpa [SourceMap.Writes, SourceMap.place, List.lookup, hne] using this

end Tazuna.Ir
