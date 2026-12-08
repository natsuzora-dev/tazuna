import Tazuna.Cli.KindInfo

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

def _root_.Tazuna.Presence.json : Presence → Wire
  | .always => Wire.str "always"
  | .when [(path, tags)] => cond path tags
  | .when conds => Wire.arr (conds.map fun (path, tags) => cond path tags)
  | .forKinds ks => Wire.obj [("kinds", Wire.arr (ks.map (Wire.str ·.name)))]
  | .optional c => Wire.obj [("optional", Wire.str c)]
where
  cond (path : List LineField) (tags : List String) : Wire :=
    Wire.obj [("when", Wire.str (".".intercalate (path.map (·.toKey)))), ("is", Wire.arr (tags.map Wire.str))]

mutual

def _root_.Tazuna.Shape.jsonUnder (narrow : Option (List String)) (n : Nat) : (s : Shape) → s.Under n → Wire
  | .str, _ => Wire.str "string"
  | .int, _ => Wire.str "integer"
  | .wire, _ => Wire.str "wire"
  | .schema, _ => Wire.str "schema"
  | .enum tags, _ => Wire.obj [("enum", Wire.arr ((Shape.narrowTo narrow tags).map Wire.str))]
  | .list s, h => Wire.obj [("list", Shape.jsonUnder none n s h)]
  | .obj slots, h => Wire.obj [("object", slotsJsonUnder n slots h)]
  | .union arms, h => Wire.obj [("union", Wire.obj (arms.attach.map fun ⟨(t, slots), ha⟩ =>
    have : sizeOf slots < sizeOf arms := by have := List.sizeOf_lt_of_mem ha; simp at this; omega
    (t, slotsJsonUnder n slots (Shape.under_arm h ha))))]
termination_by s => (n, sizeOf s)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; simp; omega)
    | (apply Prod.Lex.right; simp)

/-- Each slot's field by its key, with what it holds, its shape and its presence. -/
def slotsJsonUnder (n : Nat) (slots : List Slot) (h : (Shape.obj slots).Under n) : Wire :=
  Wire.obj (slots.attach.map fun ⟨s, hs⟩ =>
    have := Shape.under_obj h hs
    (s.field.toKey, Wire.obj [("holds", Wire.str (LineField.spec s.field).holds),
      ("shape", Shape.jsonUnder s.narrow s.field.rank (LineField.spec s.field).shape (Shape.under_spec s.field)),
      ("presence", s.presence.json)]))
termination_by (n, sizeOf slots)
decreasing_by all_goals exact Prod.Lex.left _ _ this

end

def slotsJson (slots : List Slot) : Wire :=
  let b := (Shape.obj slots).bound
  slotsJsonUnder b.1 slots b.2

def explainFields (k : Kind) : LineFields :=
  let e := k.info
  let basisFields (b : Basis) : LineFields := (.tag, Wire.str b.tag.name) :: match b with
    | .theorems ns => [(.backedBy, Wire.arr (ns.map (Wire.str ·.toString)))]
    | .definitional why [] => [(.reason, Wire.str why)]
    | .definitional why ns => [(.reason, Wire.str why), (.backedBy, Wire.arr (ns.map (Wire.str ·.toString)))]
    | .notAVerdict => []
  let basis := match e.basis with
    | .basis b => basisFields b
    | .ofVerdict byVerdict => [(.tag, Wire.str Backing.Tag.ofVerdict.name),
        (.byVerdict, Wire.arr (Verdict.all.flatMap (fun v =>
          let backed := Cli.Target.Tag.all.filterMap fun t => (byVerdict t v).map (t, ·)
          (backed.map (·.2)).eraseDups.map fun b =>
            let tags := (backed.filter (·.2 == b)).flatMap fun (t, _) => (targetArmsOf t).map (·.1)
            LineField.object ((.verdict, Wire.str v.kind.name) ::
              (.targetTags, Wire.arr (tags.map Wire.str)) :: basisFields b))))]
  [(.explained, Wire.str k.name), (.unit, Wire.arr (e.units.map (Wire.str ·.ctorName))), (.means, Wire.str e.means), (.next, Wire.str e.next),
    (.contract, Wire.str e.contract), (.exit, Wire.num e.exit.code.toNat),
    (.basis, LineField.object basis), (.fields, slotsJson e.slots)]

end Kind

end Tazuna
