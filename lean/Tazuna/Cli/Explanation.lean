import Tazuna.Cli.LineOf

namespace Tazuna

open Lean (Name)
open Trace (Wire)

def Basis.names : Basis → List Name
  | .theorems ns | .definitional _ ns => ns
  | .notAVerdict => []

def Backing.names : Backing → List Name
  | .basis b => b.names
  | .ofVerdict byVerdict => Verdict.all.flatMap fun v => Cli.Target.Tag.all.flatMap fun t =>
    ((byVerdict t v).map (·.names)).toList.flatten

namespace Kind

#guard all.all fun k => (Shape.slotProblems k.info.slots).isEmpty

#guard let used := all.flatMap fun k => (Shape.obj k.info.slots).fields
  LineField.all.all used.contains

def backing : List Name := all.flatMap (·.info.basis.names)

def bare : List String := all.filterMap fun k =>
  let backsNothing (b : Basis) (exit : Exit) : Bool := match b, exit with
    | .theorems [], _ | .definitional "" _, _ | .notAVerdict, .violation => true
    | _, _ => false
  let bare := match k.info.basis with
    | .basis b => backsNothing b k.info.exit
    | .ofVerdict byVerdict => Verdict.all.any fun v => Cli.Target.Tag.all.any fun t =>
      (byVerdict t v).any (backsNothing · v.kind.info.exit)
  if bare then some k.name else none

/-- What is wrong with `j` as a line: its kind's fields, their shapes and their presence. A `Target.final` line's
fields are present as on a line of its verdict's kind, whose `scope` and `assumes` it repeats. -/
def validate (j : Wire) : List String :=
  match strAt j "kind" with
  | none => ["no kind"]
  | some name => match all.find? (·.name == name) with
    | none => [s!"no kind is named {name}"]
    | some k =>
      let verdict := (strAt j LineField.verdict.toKey).bind fun v => all.find? (·.name == v)
      let presence := match k, verdict with
        | .targetFinal, some v => v
        | _, _ => k
      checkSlots presence "" ["kind"] k.info.slots j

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

/-- The tags a line's target carries for a target of the kind. -/
def targetTagsOf (t : Cli.Target.Tag) : List {s // s ∈ Cli.targetTags} :=
  (targetArmsOf t).attach.map fun ⟨a, h⟩ =>
    ⟨a.1, List.mem_map.2 ⟨a, List.mem_flatMap.2 ⟨t, by cases t <;> decide, h⟩, rfl⟩⟩

/-- What backs a `Target.final` line with the verdict, for the target tags, as `byVerdict` gives it. -/
def backing (v : {v // v ∈ Verdict.all}) (tags : List {s // s ∈ Cli.targetTags}) (b : Basis) :
    FieldEl n 2 k (.union (Basis.Tag.all.map fun t => (t.name, Slot.req .verdict :: Slot.req .targetTags :: t.slots))) :=
  let verdict : {s // s ∈ verdictNames} := ⟨v.1.kind.name, List.mem_map_of_mem v.2⟩
  match b with
  | .theorems ns => obj% (LineField.spec .byVerdict).shape "theorems"
    { verdict := verdict, targetTags := tags, backedBy := backedBy ns }
  | .definitional why ns => obj% (LineField.spec .byVerdict).shape "definitional"
    { verdict := verdict, targetTags := tags, reason := why,
      backedBy := if ns.isEmpty then none else some (backedBy ns) }
  | .notAVerdict => obj% (LineField.spec .byVerdict).shape "notAVerdict" { verdict := verdict, targetTags := tags }

def backingOf (kind : Kind) : FieldEl n 3 k basisShape :=
  match kind.info.basis with
  | .basis b => basis b
  | .ofVerdict byVerdict => obj% basisShape "ofVerdict" { byVerdict := Verdict.all.attach.flatMap fun v =>
      let backed := Cli.Target.Tag.all.filterMap fun t => (byVerdict t v.1).map (t, ·)
      (backed.map (·.2)).eraseDups.map fun b =>
        backing v ((backed.filter (·.2 == b)).flatMap fun (t, _) => targetTagsOf t) b }

/-- The line `explain` prints for the kind. -/
def explainKind (k : Kind) : LineOf .explainKind :=
  let e := k.info
  line% .explainKind { explained := ⟨k.name, List.mem_map_of_mem (Kind.mem_all k)⟩,
    unit := e.units.map fun u => ⟨u.ctorName, by cases u <;> decide⟩, means := e.means, next := e.next,
    contract := e.contract, exit := (e.exit.code.toNat : Int), basis := backingOf k,
    fields := Kind.slotsJson e.slots (Slot.nodup_of_wellFormedAfter (Kind.slots_wellFormed k)).1 }

end LineOf

end Tazuna
