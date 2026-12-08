import Tazuna.Cli.KindInfo

namespace Tazuna

open Lean (Json Name)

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
def validate (j : Json) : List String :=
  match j.getObjValAs? String "kind" with
  | .error _ => ["no kind"]
  | .ok name => match all.find? (·.name == name) with
    | none => [s!"no kind is named {name}"]
    | some k =>
      let verdict := (j.getObjValAs? String LineField.verdict.toKey).toOption.bind fun v => all.find? (·.name == v)
      let presence := match k, verdict with
        | .targetFinal, some v => v
        | _, _ => k
      checkSlots presence "" ["kind"] k.info.slots j

def _root_.Tazuna.Presence.json : Presence → Json
  | .always => Json.str "always"
  | .when [(path, tags)] => cond path tags
  | .when conds => Json.arr (conds.map fun (path, tags) => cond path tags).toArray
  | .forKinds ks => Json.mkObj [("kinds", Json.arr (ks.map (Json.str ·.name)).toArray)]
  | .optional c => Json.mkObj [("optional", Json.str c)]
where
  cond (path : List LineField) (tags : List String) : Json :=
    Json.mkObj [("when", Json.str (".".intercalate (path.map (·.toKey)))), ("is", Json.arr (tags.map Json.str).toArray)]

mutual

def _root_.Tazuna.Shape.jsonUnder (narrow : Option (List String)) (n : Nat) : (s : Shape) → s.Under n → Json
  | .str, _ => Json.str "string"
  | .int, _ => Json.str "integer"
  | .wire, _ => Json.str "wire"
  | .schema, _ => Json.str "schema"
  | .enum tags, _ => Json.mkObj [("enum", Json.arr ((Shape.narrowTo narrow tags).map Json.str).toArray)]
  | .list s, h => Json.mkObj [("list", Shape.jsonUnder none n s h)]
  | .obj slots, h => Json.mkObj [("object", slotsJsonUnder n slots h)]
  | .union arms, h => Json.mkObj [("union", Json.mkObj (arms.attach.map fun ⟨(t, slots), ha⟩ =>
    have : sizeOf slots < sizeOf arms := by have := List.sizeOf_lt_of_mem ha; simp at this; omega
    (t, slotsJsonUnder n slots (Shape.under_arm h ha))))]
termination_by s => (n, sizeOf s)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; simp; omega)
    | (apply Prod.Lex.right; simp)

/-- Each slot's field by its key, with what it holds, its shape and its presence. -/
def slotsJsonUnder (n : Nat) (slots : List Slot) (h : (Shape.obj slots).Under n) : Json :=
  Json.mkObj (slots.attach.map fun ⟨s, hs⟩ =>
    have := Shape.under_obj h hs
    (s.field.toKey, Json.mkObj [("holds", Json.str (LineField.spec s.field).holds),
      ("shape", Shape.jsonUnder s.narrow s.field.rank (LineField.spec s.field).shape (Shape.under_spec s.field)),
      ("presence", s.presence.json)]))
termination_by (n, sizeOf slots)
decreasing_by all_goals exact Prod.Lex.left _ _ this

end

def slotsJson (slots : List Slot) : Json :=
  let b := (Shape.obj slots).bound
  slotsJsonUnder b.1 slots b.2

def explainFields (k : Kind) : List (LineField × Json) :=
  let e := k.info
  let basisFields (b : Basis) : List (LineField × Json) := (.tag, Json.str b.tag.name) :: match b with
    | .theorems ns => [(.backedBy, Json.arr (ns.map (Json.str ·.toString)).toArray)]
    | .definitional why [] => [(.reason, Json.str why)]
    | .definitional why ns => [(.reason, Json.str why), (.backedBy, Json.arr (ns.map (Json.str ·.toString)).toArray)]
    | .notAVerdict => []
  let basis := match e.basis with
    | .basis b => basisFields b
    | .ofVerdict byVerdict => [(.tag, Json.str Backing.Tag.ofVerdict.name),
        (.byVerdict, Json.arr (Verdict.all.flatMap (fun v =>
          let backed := Cli.Target.Tag.all.filterMap fun t => (byVerdict t v).map (t, ·)
          (backed.map (·.2)).eraseDups.map fun b =>
            let tags := (backed.filter (·.2 == b)).flatMap fun (t, _) => (targetArmsOf t).map (·.1)
            LineField.object ((.verdict, Json.str v.kind.name) ::
              (.targetTags, Json.arr (tags.map Json.str).toArray) :: basisFields b))).toArray)]
  [(.explained, Json.str k.name), (.unit, Json.arr (e.units.map (Json.str ·.ctorName)).toArray), (.means, Json.str e.means), (.next, Json.str e.next),
    (.contract, Json.str e.contract), (.exit, Json.num e.exit.code.toNat),
    (.basis, LineField.object basis), (.fields, slotsJson e.slots)]

end Kind

end Tazuna
