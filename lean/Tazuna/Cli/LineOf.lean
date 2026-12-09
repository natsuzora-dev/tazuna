import Tazuna.Cli.KindInfo

/-! A line's type, computed from its kind's slots: the slots `explain` prints are the one description of a line, and
a value of `LineOf k` carries exactly the fields they give a line of `k`. A slot's presence is decided on the fields
before it, so a field whose condition fails has room only for `⟨⟩` and a line with a missing or extra field does not
type. -/

namespace Tazuna

open Trace (Wire)

/-- How a slot is on an object, given the fields before it. -/
inductive Mode where
  | present | optional | absent

/-- Whether the presence holds on the object `j` of a line of `kind`; an optional field's is decided by its value. -/
def Presence.on (kind : Kind) (j : Wire) : Presence → Bool
  | .always | .optional _ => true
  | .when conds => conds.any fun (path, tags) => (tagAt j path).any tags.contains
  | .forKinds ks => ks.any (·.name == kind.name)

def Slot.mode (kind : Kind) (j : Wire) (s : Slot) : Mode :=
  match s.presence with
  | .optional _ => .optional
  | p => bif p.on kind j then .present else .absent

/-- The room a slot of the mode leaves for a value of `α`. -/
def Mode.El : Mode → Type → Type
  | .present, α => α
  | .optional, α => Option α
  | .absent, _ => PUnit

def Mode.render {α : Type} (key : String) (r : α → Wire) : (m : Mode) → m.El α → List (String × Wire)
  | .present, x => [(key, r x)]
  | .optional, x => (x.map fun x => (key, r x)).toList
  | .absent, _ => []

/-- The values of the shapes whose fields nest at most so deep, and how each is written. -/
structure Universe where
  El : Kind → Option (List String) → Shape → Type
  render : (kind : Kind) → (narrow : Option (List String)) → (s : Shape) → El kind narrow s → Wire

namespace Universe

variable (U : Universe) (kind : Kind)

/-- The room for a slot's value on an object whose fields so far are `kvs`. -/
def SlotEl (kvs : List (String × Wire)) (s : Slot) : Type :=
  (s.mode kind (.obj kvs)).El (U.El kind s.narrow (LineField.spec s.field).shape)

def renderSlot (kvs : List (String × Wire)) (s : Slot) (v : U.SlotEl kind kvs s) : List (String × Wire) :=
  Mode.render s.field.toKey (U.render kind s.narrow _) (s.mode kind (.obj kvs)) v

/-- The values of the slots on an object whose fields so far are `kvs`: each slot's room depends on the ones before. -/
def SlotsEl : List (String × Wire) → List Slot → Type
  | _, [] => PUnit
  | kvs, s :: rest => (v : U.SlotEl kind kvs s) × SlotsEl (kvs ++ U.renderSlot kind kvs s v) rest

/-- The object's fields: those so far, then the slots' in order. -/
def renderSlots : (kvs : List (String × Wire)) → (slots : List Slot) → U.SlotsEl kind kvs slots → List (String × Wire)
  | kvs, [], _ => kvs
  | kvs, s :: rest, ⟨v, vs⟩ => renderSlots (kvs ++ U.renderSlot kind kvs s v) rest vs

/-- An arm of a union: its tag names its slots, and a tag of no arm leaves no value. -/
def ArmEl (arms : List (String × List Slot)) (t : String) : Type :=
  match arms.lookup t with
  | some slots => U.SlotsEl kind [(LineField.tag.toKey, .str t)] slots
  | none => Empty

def renderArm (arms : List (String × List Slot)) (t : String) (v : U.ArmEl kind arms t) : Wire :=
  match h : arms.lookup t with
  | some slots => .obj (U.renderSlots kind [(LineField.tag.toKey, .str t)] slots (by unfold ArmEl at v; rw [h] at v; exact v))
  | none => by unfold ArmEl at v; rw [h] at v; exact nomatch v

/-- The values one level deeper: a field's own shape is `U`'s. -/
def StepEl (narrow : Option (List String)) : Shape → Type
  | .str => String
  | .int => Int
  | .wire | .schema => Wire
  | .enum tags => {t : String // t ∈ Shape.narrowTo narrow tags}
  | .list s => List (StepEl none s)
  | .obj slots => U.SlotsEl kind [] slots
  | .union arms => (t : String) × U.ArmEl kind arms t

def stepRender (narrow : Option (List String)) : (s : Shape) → U.StepEl kind narrow s → Wire
  | .str, v => .str v
  | .int, v => .num v
  | .wire, v | .schema, v => v
  | .enum _, v => .str v.1
  | .list s, vs => .arr (vs.map (stepRender none s))
  | .obj slots, v => .obj (U.renderSlots kind [] slots v)
  | .union arms, ⟨t, v⟩ => U.renderArm kind arms t v

end Universe

/-- The values whose fields nest at most `n` deep: none at depth 0. -/
def Universe.upTo : Nat → Universe
  | 0 => ⟨fun _ _ _ => Empty, fun _ _ _ e => nomatch e⟩
  | n + 1 => ⟨(upTo n).StepEl, (upTo n).stepRender⟩

/-- How deep a line's fields nest at most. -/
def LineOf.depth : Nat := 8

#guard LineField.all.all (·.rank < LineOf.depth)

/-- A line of the kind: exactly the fields its slots give it, each of its shape. -/
def LineOf (kind : Kind) : Type := (Universe.upTo LineOf.depth).SlotsEl kind [] kind.info.slots

/-- The line's fields, keyed, in its slots' order. -/
def LineOf.fields {kind : Kind} (v : LineOf kind) : List (String × Wire) :=
  (Universe.upTo LineOf.depth).renderSlots kind [] kind.info.slots v

end Tazuna
