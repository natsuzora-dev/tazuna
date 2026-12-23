import Tazuna.Ir.Place
import Tazuna.Ir.Surface

/-! Numbers a program's constructs, and keeps where each is written apart from the numbered program. What reads the
numbered program cannot see a position, so a position reaches no typed value, key or script. -/

namespace Tazuna.Ir.Surface

section
variable {α β : Type} (f : α → β)

mutual
def Pat.map : Pat α → Pat β
  | .mk pos node => .mk (f pos) node.map
def PatNode.map : PatNode α → PatNode β
  | .discard name => .discard name
  | .var name => .var name
  | .int text => .int text
  | .str text => .str text
  | .tuple items => .tuple (Pat.mapAll items)
  | .ctor type variant args spread => .ctor type variant (PatArg.mapAll args) spread
  | .as pattern name => .as pattern.map name
def Pat.mapAll : List (Pat α) → List (Pat β)
  | [] => []
  | p :: ps => p.map :: Pat.mapAll ps
def PatArg.mapAll : List (PatArg α) → List (PatArg β)
  | [] => []
  | .pattern label p :: as => .pattern label p.map :: PatArg.mapAll as
  | .shorthand pos label :: as => .shorthand (f pos) label :: PatArg.mapAll as
end

mutual
def Expr.map : Expr α → Expr β
  | .mk pos node => .mk (f pos) node.map
def Node.map : Node α → Node β
  | .int text => .int text
  | .str text => .str text
  | .var name => .var name
  | .ref name => .ref name
  | .ctor type variant args => .ctor type variant (Arg.mapAll args)
  | .field record label => .field record.map label
  | .index tuple k => .index tuple.map k
  | .update type variant record fields => .update type variant record.map (FieldUpdate.mapAll fields)
  | .call fn args => .call fn.map (Arg.mapAll args)
  | .capture label fn before after => .capture label fn.map (Arg.mapAll before) (Arg.mapAll after)
  | .pipe left right => .pipe left.map right.map
  | .lam params ret body => .lam params ret body.map
  | .block stmts => .block (Stmt.mapAll stmts)
  | .case subjects clauses => .case (Expr.mapAll subjects) (Clause.mapAll clauses)
  | .list items => .list (Expr.mapAll items)
  | .tuple items => .tuple (Expr.mapAll items)
  | .bin op left right => .bin op left.map right.map
  | .un op arg => .un op arg.map
def Expr.mapAll : List (Expr α) → List (Expr β)
  | [] => []
  | e :: es => e.map :: Expr.mapAll es
def Arg.mapAll : List (Arg α) → List (Arg β)
  | [] => []
  | .value label v :: as => .value label v.map :: Arg.mapAll as
  | .shorthand pos label :: as => .shorthand (f pos) label :: Arg.mapAll as
def FieldUpdate.mapAll : List (FieldUpdate α) → List (FieldUpdate β)
  | [] => []
  | .mk label none :: fs => .mk label none :: FieldUpdate.mapAll fs
  | .mk label (some v) :: fs => .mk label (some v.map) :: FieldUpdate.mapAll fs
def Stmt.mapAll : List (Stmt α) → List (Stmt β)
  | [] => []
  | .let_ pos p annotation v :: ss => .let_ (f pos) (p.map f) annotation v.map :: Stmt.mapAll ss
  | .use pos ps call :: ss => .use (f pos) (ps.map fun p => (p.1.map f, p.2)) call.map :: Stmt.mapAll ss
  | .expr v :: ss => .expr v.map :: Stmt.mapAll ss
def Clause.mapAll : List (Clause α) → List (Clause β)
  | [] => []
  | .mk alternatives none body :: cs => .mk (alternatives.map (Pat.mapAll f)) none body.map :: Clause.mapAll cs
  | .mk alternatives (some guard) body :: cs =>
    .mk (alternatives.map (Pat.mapAll f)) (some guard.map) body.map :: Clause.mapAll cs
end

def TypeDef.map (t : TypeDef α) : TypeDef β := { t with pos := f t.pos }
def FunDef.map (d : FunDef α) : FunDef β := { d with pos := f d.pos, body := d.body.map f }
def ConstDef.map (d : ConstDef α) : ConstDef β := { d with pos := f d.pos, value := d.value.map f }
end

/-- How a tree `F` over names of constructs renames them. -/
abbrev Renames (F : Type → Type) := {α β : Type} → (α → β) → F α → F β

/-- `written`, a piece of `definition`, numbered after the constructs at `before`. The piece is built last, when the
places of the whole IR are known: its constructs' names then hold of whatever `W` holds of the places here. -/
structure NumberedAfter (definition : DefinitionName) (before : Array At) {F : Type → Type} (map : Renames F)
    (written : F At) where
  places : Array At
  grows : ∃ added, places = before ++ added
  build : (W : NodeRef → Prop) → (∀ i < places.size, W ⟨definition, ⟨i⟩⟩) → F (RefIn W)
  /-- With each number read as the place at its index, the piece is the one written. -/
  build_written : ∀ W hW {β : Type} (read : RefIn W → β) (at_ : At → β),
    (∀ i h, read ⟨⟨definition, ⟨i⟩⟩, hW i h⟩ = at_ places[i]) → map read (build W hW) = map at_ written

/-- Numbers a piece of `definition`, given the places of the constructs numbered so far. It fails at a construct written
before the one numbered ahead of it: a number says where a construct stands in the text. -/
def NumberM (definition : DefinitionName) {F : Type → Type} (map : Renames F) (written : F At) : Type :=
  (before : Array At) → Except At (NumberedAfter definition before map written)

namespace NumberM

variable {definition : DefinitionName} {F G : Type → Type} {mapF : Renames F} {mapG : Renames G}

def pure (value : (α : Type) → F α)
    (h : ∀ {α β : Type} (f : α → β), mapF f (value α) = value β := by intros; rfl) : NumberM definition mapF
    (value At) :=
  fun before => .ok ⟨before, ⟨#[], by simp⟩, fun W _ => value (RefIn W), fun _ _ _ _ _ _ => (h _).trans (h _).symm⟩

def and {x : F At} {y : G At} (a : NumberM definition mapF x) (b : NumberM definition mapG y) :
    NumberM definition (F := fun α => F α × G α) (fun f p => (mapF f p.1, mapG f p.2)) (x, y) := fun before => do
  let a ← a before
  let b ← b a.places
  have hl : a.places.size ≤ b.places.size := by obtain ⟨_, h⟩ := b.grows; simp [h]
  return {
    places := b.places
    grows := by
      obtain ⟨u, hu⟩ := a.grows
      obtain ⟨v, hv⟩ := b.grows
      exact ⟨u ++ v, by rw [hv, hu, Array.append_assoc]⟩
    build := fun W hW => (a.build W fun i hi => hW i (Nat.lt_of_lt_of_le hi hl), b.build W hW)
    build_written := fun W hW _ read at_ h => by
      refine Prod.ext (a.build_written W _ read at_ fun i hi => ?_) (b.build_written W hW read at_ h)
      rw [h i (Nat.lt_of_lt_of_le hi hl)]
      obtain ⟨v, hv⟩ := b.grows
      simp only [hv, Array.getElem_append_left hi] }

def as {x : F At} (a : NumberM definition mapF x) (value : {α : Type} → F α → G α)
    (h : ∀ {α β : Type} (f : α → β) (x : F α), mapG f (value x) = value (mapF f x) := by intros; rfl) :
    NumberM definition mapG (value x) := fun before => do
  let a ← a before
  return ⟨a.places, a.grows, fun W hW => value (a.build W hW), fun W hW _ read at_ hr =>
    (h _ _).trans ((congrArg value (a.build_written W hW read at_ hr)).trans (h _ _).symm)⟩

def list (number : (x : F At) → NumberM definition mapF x) :
    (xs : List (F At)) → NumberM definition (F := fun α => List (F α)) (fun f => List.map (mapF f)) xs
  | [] => pure fun _ => []
  | x :: xs => ((number x).and (list number xs)).as fun p => p.1 :: p.2

end NumberM

variable {definition : DefinitionName}

def number (pos : At) : NumberM definition (F := fun α => α) (fun f => f) pos := fun before =>
  if before.back?.any pos.lt then .error pos
  else .ok ⟨before.push pos, ⟨#[pos], by simp⟩, fun _ h => ⟨⟨definition, ⟨before.size⟩⟩, h _ (by simp)⟩,
    fun _ _ _ _ _ h => (h before.size (by simp)).trans (by simp)⟩

local infixr:60 " ⊗ " => NumberM.and

mutual
def Pat.number : (p : Pat At) → NumberM definition Pat.map p
  | .mk pos node => (Surface.number pos ⊗ node.number).as fun x => Pat.mk x.1 x.2
def PatNode.number : (p : PatNode At) → NumberM definition PatNode.map p
  | .discard name => .pure fun _ => PatNode.discard name
  | .var name => .pure fun _ => PatNode.var name
  | .int text => .pure fun _ => PatNode.int text
  | .str text => .pure fun _ => PatNode.str text
  | .tuple items => (Pat.numberAll items).as fun x => PatNode.tuple x
  | .ctor type variant args spread => (PatArg.numberAll args).as fun x => PatNode.ctor type variant x spread
  | .as pattern name => pattern.number.as fun x => PatNode.as x name
def Pat.numberAll : (ps : List (Pat At)) → NumberM definition (F := fun α => List (Pat α)) Pat.mapAll ps
  | [] => .pure fun _ => []
  | p :: ps => (p.number ⊗ Pat.numberAll ps).as fun x => x.1 :: x.2
def PatArg.numberAll : (as : List (PatArg At)) → NumberM definition (F := fun α => List (PatArg α)) PatArg.mapAll as
  | [] => .pure fun _ => []
  | .pattern label p :: as => (p.number ⊗ PatArg.numberAll as).as fun x => PatArg.pattern label x.1 :: x.2
  | .shorthand pos label :: as => (Surface.number pos ⊗ PatArg.numberAll as).as fun x => PatArg.shorthand x.1 label :: x.2
end

mutual
def Expr.number : (e : Expr At) → NumberM definition Expr.map e
  | .mk pos node => (Surface.number pos ⊗ node.number).as fun x => Expr.mk x.1 x.2
def Node.number : (n : Node At) → NumberM definition Node.map n
  | .int text => .pure fun _ => Node.int text
  | .str text => .pure fun _ => Node.str text
  | .var name => .pure fun _ => Node.var name
  | .ref name => .pure fun _ => Node.ref name
  | .ctor type variant args => (Arg.numberAll args).as fun x => Node.ctor type variant x
  | .field record label => record.number.as fun x => Node.field x label
  | .index tuple k => tuple.number.as fun x => Node.index x k
  | .update type variant record fields =>
    (record.number ⊗ FieldUpdate.numberAll fields).as fun x => Node.update type variant x.1 x.2
  | .call fn args => (fn.number ⊗ Arg.numberAll args).as fun x => Node.call x.1 x.2
  | .capture label fn before after =>
    (fn.number ⊗ Arg.numberAll before ⊗ Arg.numberAll after).as fun x => Node.capture label x.1 x.2.1 x.2.2
  | .pipe left right => (left.number ⊗ right.number).as fun x => Node.pipe x.1 x.2
  | .lam params ret body => body.number.as fun x => Node.lam params ret x
  | .block stmts => (Stmt.numberAll stmts).as fun x => Node.block x
  | .case subjects clauses => (Expr.numberAll subjects ⊗ Clause.numberAll clauses).as fun x => Node.case x.1 x.2
  | .list items => (Expr.numberAll items).as fun x => Node.list x
  | .tuple items => (Expr.numberAll items).as fun x => Node.tuple x
  | .bin op left right => (left.number ⊗ right.number).as fun x => Node.bin op x.1 x.2
  | .un op arg => arg.number.as fun x => Node.un op x
def Expr.numberAll : (es : List (Expr At)) → NumberM definition (F := fun α => List (Expr α)) Expr.mapAll es
  | [] => .pure fun _ => []
  | e :: es => (e.number ⊗ Expr.numberAll es).as fun x => x.1 :: x.2
def Arg.numberAll : (as : List (Arg At)) → NumberM definition (F := fun α => List (Arg α)) Arg.mapAll as
  | [] => .pure fun _ => []
  | .value label v :: as => (v.number ⊗ Arg.numberAll as).as fun x => Arg.value label x.1 :: x.2
  | .shorthand pos label :: as => (Surface.number pos ⊗ Arg.numberAll as).as fun x => Arg.shorthand x.1 label :: x.2
def FieldUpdate.numberAll :
    (fs : List (FieldUpdate At)) → NumberM definition (F := fun α => List (FieldUpdate α)) FieldUpdate.mapAll fs
  | [] => .pure fun _ => []
  | .mk label none :: fs => (FieldUpdate.numberAll fs).as fun x => FieldUpdate.mk label none :: x
  | .mk label (some v) :: fs => (v.number ⊗ FieldUpdate.numberAll fs).as fun x => FieldUpdate.mk label (some x.1) :: x.2
def Stmt.numberAll : (ss : List (Stmt At)) → NumberM definition (F := fun α => List (Stmt α)) Stmt.mapAll ss
  | [] => .pure fun _ => []
  | .let_ pos p annotation v :: ss => (Surface.number pos ⊗ p.number ⊗ v.number ⊗ Stmt.numberAll ss).as fun x =>
    Stmt.let_ x.1 x.2.1 annotation x.2.2.1 :: x.2.2.2
  | .use pos ps call :: ss =>
    (Surface.number pos ⊗
      .list (F := fun α => Pat α × Option SurfaceTy) (mapF := fun f p => (p.1.map f, p.2))
        (fun p => p.1.number.as fun x => (x, p.2)) ps ⊗
      call.number ⊗ Stmt.numberAll ss).as fun x => Stmt.use x.1 x.2.1 x.2.2.1 :: x.2.2.2
  | .expr v :: ss => (v.number ⊗ Stmt.numberAll ss).as fun x => Stmt.expr x.1 :: x.2
def Clause.numberAll : (cs : List (Clause At)) → NumberM definition (F := fun α => List (Clause α)) Clause.mapAll cs
  | [] => .pure fun _ => []
  | .mk alternatives none body :: cs =>
    (NumberM.list Pat.numberAll alternatives ⊗ body.number ⊗ Clause.numberAll cs).as fun x =>
      Clause.mk x.1 none x.2.1 :: x.2.2
  | .mk alternatives (some guard) body :: cs =>
    (NumberM.list Pat.numberAll alternatives ⊗ guard.number ⊗ body.number ⊗ Clause.numberAll cs).as fun x =>
      Clause.mk x.1 (some x.2.1) x.2.2.1 :: x.2.2.2
end

/-- A kind of top-level definition: its name, and its constructs numbered. -/
class Definition (D : Type → Type) where
  name {α : Type} : D α → DefinitionName
  map : Renames D
  name_map {α β : Type} (f : α → β) (d : D α) : name (map f d) = name d := by intros; rfl
  number (d : D At) : NumberM (name d) map d

instance : Definition TypeDef where
  name t := .type t.name
  map := TypeDef.map
  number t := (Surface.number t.pos).as fun x => { t with pos := x }

instance : Definition FunDef where
  name d := .value d.name
  map := FunDef.map
  number d := (Surface.number d.pos ⊗ d.body.number).as fun x => { d with pos := x.1, body := x.2 }

instance : Definition ConstDef where
  name d := .value d.name
  map := ConstDef.map
  number d := (Surface.number d.pos ⊗ d.value.number).as fun x => { d with pos := x.1, value := x.2 }

end Tazuna.Ir.Surface

namespace Tazuna.Ir

def Surface.At.inFile (pos : Surface.At) (file : String) : SpecPlace := ⟨file, pos.line, pos.col⟩

/-- Where one definition's constructs are written, each at the index its number is. -/
structure DefinitionPlaces where
  file : String
  constructs : Array Surface.At

/-- Where each definition of the IR and its constructs are written. Only a line for the spec's author looks a place
up. -/
structure SourceMap where
  entries : List (DefinitionName × DefinitionPlaces)
  once : (entries.map (·.1)).Nodup

namespace SourceMap

def empty : SourceMap := ⟨[], List.nodup_nil⟩

def place (places : SourceMap) (ref : NodeRef) : Option SpecPlace := do
  let d ← places.entries.lookup ref.definition
  let pos ← d.constructs[ref.node.index]?
  return pos.inFile d.file

/-- `ref` names a construct the IR writes. -/
def Writes (places : SourceMap) (ref : NodeRef) : Prop := (places.place ref).isSome = true

def «at» (places : SourceMap) (ref : RefIn places.Writes) : SpecPlace := (places.place ref.ref).get ref.holds

theorem lookup_of_mem {name : DefinitionName} {d : DefinitionPlaces} :
    {entries : List (DefinitionName × DefinitionPlaces)} →
    (entries.map (·.1)).Nodup → (name, d) ∈ entries → entries.lookup name = some d
  | (n, d') :: rest, hn, hm => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hm with h | h
    · cases h; simp [List.lookup]
    · have hne : (name == n) = false := by
        simpa using fun he : name = n => hn.1 (he ▸ List.mem_map_of_mem (f := (·.1)) h)
      simpa [List.lookup, hne] using lookup_of_mem hn.2 h

theorem place_of_mem {places : SourceMap} {name : DefinitionName} {d : DefinitionPlaces}
    (h : (name, d) ∈ places.entries)
    (i : Nat) (hi : i < d.constructs.size) : places.place ⟨name, ⟨i⟩⟩ = some (d.constructs[i].inFile d.file) := by
  simp [place, lookup_of_mem places.once h, hi]

end SourceMap

end Tazuna.Ir
