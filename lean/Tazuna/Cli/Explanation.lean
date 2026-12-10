import Tazuna.Cli.LineOf

namespace Tazuna

open Lean (Name)
open Trace (Wire)

def Basis.names : Basis → List Name
  | .theorems ns | .definitional _ ns => ns
  | .notAVerdict => []

namespace Kind

#guard all.all fun k => (Shape.slotProblems k.info.slots).isEmpty

#guard let used := all.flatMap fun k => (Shape.obj k.info.slots).fields
  LineField.all.all used.contains

def backing : List Name := all.flatMap (·.info.basis.names)

def bare : List String := all.filterMap fun k =>
  let backsNothing (b : Basis) (exit : Exit) : Bool := match b, exit with
    | .theorems [], _ | .definitional "" _, _ | .notAVerdict, .violation => true
    | _, _ => false
  if backsNothing k.info.basis k.info.exit then some k.name else none

/-- What is wrong with `j` as a line: its kind's fields, their shapes and their presence. -/
def validate (j : Wire) : List String :=
  match strAt j "kind" with
  | none => ["no kind"]
  | some name => match all.find? (·.name == name) with
    | none => [s!"no kind is named {name}"]
    | some k => checkSlots k "" ["kind"] k.info.slots j

def _root_.Tazuna.Presence.json : Presence → Trace.CanonicalWire
  | .always => .str "always"
  | .when [(path, tags)] => cond path tags
  | .when conds => .arr (conds.map fun (path, tags) => cond path tags)
  | .forKinds ks => .obj [("kinds", .arr (ks.map (.str ·.name)))] (by simp)
  | .optional c => .obj [("optional", .str c)] (by simp)
where
  cond (path : List LineField) (tags : List String) : Trace.CanonicalWire :=
    .obj [("when", .str (".".intercalate (path.map (·.toKey)))), ("is", .arr (tags.map .str))] (by simp)

theorem keys_attach_map {α β : Type} (l : List α) (f : α → String) (g : {x // x ∈ l} → β) :
    ((l.attach.map fun x => (f x.1, g x)).map (·.1)) = l.map f := by
  rw [List.map_map]; exact List.attach_map_val

mutual

def _root_.Tazuna.Shape.jsonUnder (narrow : Option (List String)) (n : Nat) :
    (s : Shape) → s.Under n → s.wellFormed = true → Trace.CanonicalWire
  | .str, _, _ => .str "string"
  | .int, _, _ => .str "integer"
  | .wire, _, _ => .str "wire"
  | .schema, _, _ => .str "schema"
  | .enum tags, _, _ => .obj [("enum", .arr ((Shape.narrowTo narrow tags).map .str))] (by simp)
  | .list s, h, hw => .obj [("list", Shape.jsonUnder none n s h hw)] (by simp)
  | .obj slots, h, hw =>
    let o := slotsJsonUnder n slots h (Slot.nodup_of_wellFormedAfter hw).1
    .obj [("object", ⟨.obj o.1, o.2⟩)] (by simp)
  | .union arms, h, hw =>
    have hw' : (arms.map (·.1)).Nodup ∧ ∀ a ∈ arms, Slot.wellFormedAfter [.tag] a.2 = true := by
      simpa [Shape.wellFormed] using hw
    let val (x : {a // a ∈ arms}) : Trace.CanonicalWire :=
      let o := slotsJsonUnder n x.1.2 (Shape.under_arm h x.2) (Slot.nodup_of_wellFormedAfter (hw'.2 _ x.2)).1
      ⟨.obj o.1, o.2⟩
    .obj [("union", .obj (arms.attach.map fun x => (x.1.1, val x))
      (by rw [keys_attach_map arms (·.1) val]; exact hw'.1))] (by simp)
termination_by s => (n, sizeOf s)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; simp; omega)
    | (apply Prod.Lex.right
       obtain ⟨⟨t, sl⟩, ha⟩ := x
       have := List.sizeOf_lt_of_mem ha; simp at this ⊢; omega)
    | (apply Prod.Lex.right; simp)

/-- Each slot's field by its key, with what it holds, its shape and its presence. -/
def slotsJsonUnder (n : Nat) (slots : List Slot) (h : (Shape.obj slots).Under n) (hn : (slots.map (·.field)).Nodup) :
    Trace.CanonicalObj :=
  let val (x : {s // s ∈ slots}) : Trace.CanonicalWire :=
    have := Shape.under_obj h x.2
    .obj [("holds", .str (LineField.spec x.1.field).holds),
      ("shape", Shape.jsonUnder x.1.narrow x.1.field.rank (LineField.spec x.1.field).shape (Shape.under_spec x.1.field)
        (LineField.shape_wellFormed x.1.field)),
      ("presence", x.1.presence.json)] (by simp)
  Trace.CanonicalObj.of (slots.attach.map fun x => (x.1.field.toKey, val x)) (by
    rw [keys_attach_map slots (·.field.toKey) val]
    have := List.Pairwise.map (S := (· ≠ ·)) LineField.toKey (fun _ _ hab he => hab (LineField.toKey_inj he)) hn
    simpa [List.Nodup, List.map_map, Function.comp_def] using this)
termination_by (n, sizeOf slots)
decreasing_by all_goals exact Prod.Lex.left _ _ this

end

def slotsJson (slots : List Slot) (hn : (slots.map (·.field)).Nodup) : Trace.CanonicalObj :=
  let b := (Shape.obj slots).bound
  slotsJsonUnder b.1 slots b.2 hn

end Kind

namespace LineOf

variable {n : Nat} {k : Kind}

def backedBy (ns : List Name) : List String := ns.map (·.toString)

/-- What backs a kind's lines, as `basis` gives it. -/
def basis (b : Basis) : FieldEl n 2 k basisShape :=
  match b with
  | .theorems ns => obj% basisShape "theorems" { backedBy := backedBy ns }
  | .definitional why ns => obj% basisShape "definitional"
    { reason := why, backedBy := if ns.isEmpty then none else some (backedBy ns) }
  | .notAVerdict => obj% basisShape "notAVerdict" {}

/-- The line `explain` prints for the kind. -/
def explainKind (k : Kind) : LineOf .explainKind :=
  let e := k.info
  line% .explainKind { explained := ⟨k.name, List.mem_map_of_mem (Kind.mem_all k)⟩,
    unit := e.units.map fun u => ⟨u.ctorName, by cases u <;> decide⟩, means := e.means, next := e.next,
    contract := e.contract, exit := (e.exit.code.toNat : Int), basis := basis e.basis,
    fields := Kind.slotsJson e.slots (Slot.nodup_of_wellFormedAfter (Kind.slots_wellFormed k)).1 }

end LineOf

end Tazuna
