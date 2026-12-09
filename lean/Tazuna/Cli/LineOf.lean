import Tazuna.Cli.KindInfo

/-! A line's type, computed from its kind's slots: the slots `explain` prints are the one description of a line, and
a value of `LineOf k` carries exactly the fields they give a line of `k`. A slot's presence is decided on the fields
before it, so a field whose condition fails has room only for `⟨⟩` and a line with a missing or extra field does not
type. -/

namespace Tazuna

open Trace (Wire)

/-- The fields before a slot, the nearest first: one entry per slot, keyed by its field, holding its value where the
field is present. Built by consing, since a chain of appends costs exponential reduction in a type.
An entry per slot, present or not, keeps the keys known while values are not, so a condition on a tag reduces once the
tag's value is known. -/
abbrev Before := List (LineField × Option Wire)

/-- The tag at `path` from an object whose fields so far are `env`, as `tagAt` reads it on the whole object. -/
def Before.tagAt (env : Before) : List LineField → Option String
  | [] => none
  | [f] => (env.lookup f).join.bind Wire.str?
  | f :: rest => (env.lookup f).join.bind (Tazuna.tagAt · rest)

/-- How a slot is on an object, given the fields before it. -/
inductive Mode where
  | present | optional | absent
deriving DecidableEq

def Slot.mode (kind : Kind) (env : Before) (s : Slot) : Mode :=
  match s.presence with
  | .optional _ => .optional
  | .always => .present
  | .when conds => bif conds.any fun (path, tags) => (env.tagAt path).any tags.contains then .present else .absent
  | .forKinds ks => bif ks.any (·.name == kind.name) then .present else .absent

/-- The room a slot of the mode leaves for a value of `α`. -/
def Mode.El : Mode → Type → Type
  | .present, α => α
  | .optional, α => Option α
  | .absent, _ => PUnit

def Mode.render {α : Type} (r : α → Wire) : (m : Mode) → m.El α → Option Wire
  | .present, x => some (r x)
  | .optional, x => x.map r
  | .absent, _ => none

/-- The values of the shapes whose fields nest at most so deep, and how each is written. -/
structure Universe where
  El : Kind → Option (List String) → Shape → Type
  render : (kind : Kind) → (narrow : Option (List String)) → (s : Shape) → El kind narrow s → Wire

namespace Universe

variable (U : Universe) (kind : Kind)

/-- The room for a value of the slot's field, in the mode. -/
def SlotEl (s : Slot) (m : Mode) : Type := m.El (U.El kind s.narrow (LineField.spec s.field).shape)

def renderSlot (s : Slot) (m : Mode) (v : U.SlotEl kind s m) : LineField × Option Wire :=
  (s.field, Mode.render (U.render kind s.narrow _) m v)

/-- The values of the slots on an object whose fields so far are `env`: each slot's mode, which the fields before it
decide, and a value in that mode. The mode is a component of its own, which a value names and a proof checks, so the
fields after it see the mode named and not the computation that decided it. -/
def SlotsEl : Before → List Slot → Type
  | _, [] => PUnit
  | env, s :: rest =>
    (m : Mode) × (_ : s.mode kind env = m) ×' (v : U.SlotEl kind s m) × SlotsEl (U.renderSlot kind s m v :: env) rest

/-- The object's entries, the last first: one per slot, then those so far. -/
def renderSlots : (env : Before) → (slots : List Slot) → U.SlotsEl kind env slots → Before
  | env, [], _ => env
  | env, s :: rest, ⟨m, _, v, vs⟩ => renderSlots (U.renderSlot kind s m v :: env) rest vs

/-- The fields an object's entries give it, in slot order: those present. -/
def present (env : Before) : List (String × Wire) := env.reverse.filterMap fun (f, v) => v.map (f.toKey, ·)

/-- An arm of a union: its tag names its slots, and a tag of no arm leaves no value. -/
def ArmEl (arms : List (String × List Slot)) (t : String) : Type :=
  match arms.lookup t with
  | some slots => U.SlotsEl kind [(LineField.tag, some (.str t))] slots
  | none => Empty

def renderArm (arms : List (String × List Slot)) (t : String) (v : U.ArmEl kind arms t) : Wire :=
  match h : arms.lookup t with
  | some slots => .obj (present (U.renderSlots kind [(LineField.tag, some (.str t))] slots
      (by unfold ArmEl at v; rw [h] at v; exact v)))
  | none => by unfold ArmEl at v; rw [h] at v; exact nomatch v

/-- The values one level deeper: a field's own shape is `U`'s. -/
def StepEl (narrow : Option (List String)) : Shape → Type
  | .str => String
  | .int => Int
  | .wire => Trace.CanonicalWire
  | .schema => Trace.CanonicalObj
  | .enum tags => {t : String // t ∈ Shape.narrowTo narrow tags}
  | .list s => List (StepEl none s)
  | .obj slots => U.SlotsEl kind [] slots
  | .union arms => (t : String) × U.ArmEl kind arms t

def stepRender (narrow : Option (List String)) : (s : Shape) → U.StepEl kind narrow s → Wire
  | .str, v => .str v
  | .int, v => .num v
  | .wire, v => v.1
  | .schema, v => .obj v.1
  | .enum _, v => .str v.1
  | .list s, vs => .arr (vs.map (stepRender none s))
  | .obj slots, v => .obj (present (U.renderSlots kind [] slots v))
  | .union arms, ⟨t, v⟩ => U.renderArm kind arms t v

end Universe

/-- The values whose fields nest at most `n` deep: none at depth 0. -/
def Universe.upTo : Nat → Universe
  | 0 => ⟨fun _ _ _ => Empty, fun _ _ _ e => nomatch e⟩
  | n + 1 => ⟨(upTo n).StepEl, (upTo n).stepRender⟩

/-- How deep a line's fields nest at most. -/
def LineOf.depth : Nat := 8

#guard LineField.all.all (·.rank < LineOf.depth)

/-- Whether each condition of the slot reads a field of `before`. -/
def Slot.readsBefore (s : Slot) (before : List LineField) : Bool :=
  match s.presence with
  | .when conds => conds.all fun (path, _) => match path with
    | f :: _ => before.contains f
    | [] => false
  | .always | .forKinds _ | .optional _ => true

/-- Whether each slot's field is none of `before` and no earlier slot's, and each condition reads a field of `before`
or of an earlier slot: an object names each key once, and a line's type decides a slot's presence on the fields
before it. -/
def Slot.wellFormedAfter : List LineField → List Slot → Bool
  | _, [] => true
  | before, s :: rest => !before.contains s.field && s.readsBefore before && wellFormedAfter (s.field :: before) rest

/-- Whether each object of the shape is well formed: a union's arms after its tag, and named once. -/
def Shape.wellFormed : Shape → Bool
  | .obj slots => Slot.wellFormedAfter [] slots
  | .union arms => decide ((arms.map (·.1)).Nodup) && arms.all fun (_, slots) => Slot.wellFormedAfter [.tag] slots
  | .list s => s.wellFormed
  | .str | .int | .wire | .schema | .enum _ => true

theorem Slot.nodup_of_wellFormedAfter : {before : List LineField} → {slots : List Slot} →
    Slot.wellFormedAfter before slots = true → (slots.map (·.field)).Nodup ∧ ∀ s ∈ slots, s.field ∉ before
  | _, [], _ => by simp
  | before, s :: rest, h => by
    simp only [wellFormedAfter, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hc, -⟩, hr⟩ := h
    have hs : s.field ∉ before := fun hm => by rw [List.contains_iff_mem.2 hm] at hc; cases hc
    obtain ⟨hn, hb⟩ := nodup_of_wellFormedAfter hr
    refine ⟨List.nodup_cons.2 ⟨fun hm => ?_, hn⟩, fun x hx => ?_⟩
    · obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
      exact hb y hy (he ▸ List.mem_cons_self)
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact hs
      · exact fun hm => hb x hx (List.mem_cons_of_mem _ hm)

set_option maxRecDepth 100000 in
theorem Kind.slots_wellFormed (k : Kind) : Slot.wellFormedAfter [] k.info.slots = true :=
  all k (Kind.mem_all k)
where
  all : ∀ k ∈ Kind.all, Slot.wellFormedAfter [] k.info.slots = true := by decide

set_option maxRecDepth 100000 in
theorem LineField.shape_wellFormed (f : LineField) : (LineField.spec f).shape.wellFormed = true :=
  all f (LineField.mem_all f)
where
  all : ∀ f ∈ LineField.all, (LineField.spec f).shape.wellFormed = true := by decide

/-- A `Target.final` line: its verdict, and fields whose presence is its verdict's kind's, the verdict field naming
that kind. -/
structure LineOf.FinalLine where
  verdict : Verdict
  line : (Universe.upTo LineOf.depth).SlotsEl verdict.kind [] Kind.targetFinal.info.slots
  named : Before.tagAt ((Universe.upTo LineOf.depth).renderSlots verdict.kind [] _ line) [.verdict] =
    some verdict.kind.name

/-- A line of the kind: exactly the fields its slots give it, each of its shape, present as its kind's presence says,
which for `Target.final` is its verdict's kind's. -/
def LineOf : Kind → Type
  | .targetFinal => LineOf.FinalLine
  | kind => (Universe.upTo LineOf.depth).SlotsEl kind [] kind.info.slots

/-- The kind that decides which of a line's fields are present, and the fields. -/
def LineOf.presence : {kind : Kind} → LineOf kind →
    (p : Kind) × (Universe.upTo LineOf.depth).SlotsEl p [] kind.info.slots
  | .targetFinal, l => ⟨l.verdict.kind, l.line⟩
  | .internal k, v => ⟨.internal k, v⟩
  | .usage k, v => ⟨.usage k, v⟩
  | .buildFailed, v => ⟨.buildFailed, v⟩
  | .restricted k, v => ⟨.restricted k, v⟩
  | .illegal k, v => ⟨.illegal k, v⟩
  | .checkPassed, v => ⟨.checkPassed, v⟩
  | .fault k, v => ⟨.fault k, v⟩
  | .test k, v => ⟨.test k, v⟩
  | .verifyPassed, v => ⟨.verifyPassed, v⟩
  | .verifyDiffers, v => ⟨.verifyDiffers, v⟩
  | .traceInvalid, v => ⟨.traceInvalid, v⟩
  | .prove k, v => ⟨.prove k, v⟩
  | .search k, v => ⟨.search k, v⟩
  | .explore k, v => ⟨.explore k, v⟩
  | .undecided k, v => ⟨.undecided k, v⟩
  | .explainKind, v => ⟨.explainKind, v⟩
  | .engineVersion, v => ⟨.engineVersion, v⟩
  | .budgetWithin, v => ⟨.budgetWithin, v⟩
  | .budgetOver, v => ⟨.budgetOver, v⟩

/-- The line's fields, keyed, in its slots' order. -/
def LineOf.fields {kind : Kind} (v : LineOf kind) : List (String × Wire) :=
  Universe.present ((Universe.upTo LineOf.depth).renderSlots v.presence.1 [] kind.info.slots v.presence.2)

/-- A field's value on an object nested `n + d` deep, for a renderer that serves every depth with room for its shape. -/
abbrev FieldEl (n d : Nat) (kind : Kind) (s : Shape) : Type := (Universe.upTo (n + d)).El kind none s

/-! `line%` and `obj%` name a line's or an object's fields, so an emitter does not count positions. -/

/-- The slots of an object shape, or of a union's arm by its tag, or those of a list's entries; none for another
shape. -/
def Shape.slotsAt (s : Shape) (tag : Option String) : List Slot :=
  match s, tag with
  | .obj slots, none => slots
  | .union arms, some t => (arms.lookup t).toList.flatten
  | .list s, tag => s.slotsAt tag
  | _, _ => []

open Lean Elab Term Meta in
/-- The value of `slots` (a term of type `List Slot`) with the fields `args` names, in slot order: an optional slot
left out is `none`; each slot names its mode, which `rfl` checks against the fields before it, so a field given where
the slots leave it out, or left out where they give it, does not type. -/
def elabSlotsTerm (slots : Term) (args : Array Syntax) (tac : Option (TSyntax ``Lean.Parser.Tactic.tacticSeq) := none) :
    TermElabM Term := do
  let e ← instantiateMVars (← elabTermEnsuringType slots (mkApp (mkConst ``List [.zero]) (mkConst ``Tazuna.Slot)))
  let keys ← (← elems 64 e).mapM fun s => do
    let f ← whnf (mkApp (mkConst ``Tazuna.Slot.field) s)
    let p ← whnf (mkApp (mkConst ``Tazuna.Slot.presence) s)
    let some name := f.constName? | throwError "a slot's field does not reduce to a constructor: {f}"
    pure (name.getString!, p.isAppOf ``Tazuna.Presence.optional)
  let given ← args.mapM fun a => do
    let n : Ident := ⟨a[0]⟩
    pure (n.getId.eraseMacroScopes.toString (escape := false), n, (⟨a[2]⟩ : Term))
  for (k, n, _) in given do
    unless keys.any (·.1 == k) do throwErrorAt n "no slot is named {k}; the slots are {keys.map (·.1)}"
  let parts : List (Term × Term) ← keys.mapM fun (k, opt) => match given.find? (·.1 == k), opt with
    | some (_, _, v), true => return (← `(Mode.optional), v)
    | some (_, _, v), false => return (← `(Mode.present), v)
    | none, true => return (← `(Mode.optional), ← `(none))
    | none, false => return (← `(Mode.absent), ← `(PUnit.unit))
  let proof ← match tac with
    | some t => `(by first | rfl | ($t))
    | none => `(rfl)
  parts.foldrM (fun (m, v) acc => `(⟨$m, $proof, $v, $acc⟩)) (← `(PUnit.unit))
where
  /-- The elements of a list term, reduced to its constructors. -/
  elems : Nat → Expr → MetaM (List Expr)
    | 0, _ => throwError "the slots are longer than elabSlotsTerm reads"
    | fuel + 1, e => do
      let e ← whnf e
      if e.isAppOfArity ``List.cons 3 then return e.appFn!.appArg! :: (← elems fuel e.appArg!)
      else if e.isAppOfArity ``List.nil 1 then return []
      else throwError "the slots do not reduce to a list: {e}"

syntax lineFieldArg := ident " := " term

open Lean Elab Term in
/-- A line of the kind by field name; see `elabSlotsTerm`. With `by tac`, `tac` proves each mode `rfl` does not: one
whose condition reads a tag the emitter holds as a variable. -/
elab "line% " kind:term:max tac:(Lean.Parser.Term.byTactic)? " {" args:sepBy(lineFieldArg, ", ") "}" : term => do
  let stx ← elabSlotsTerm (← `(Kind.info $kind |>.slots)) (args.getElems.map (·.raw)) (tac.map fun t => ⟨t.raw[1]⟩)
  elabTerm (← `(($stx : LineOf $kind))) none

open Lean Elab Term in
/-- An object of the shape, or with a tag, an arm of the union shape, by field name, as `line%` names a line's, and
with `by tac` as `line%` takes it. -/
elab "obj% " shape:term:max tag:(str)? tac:(Lean.Parser.Term.byTactic)? " {" args:sepBy(lineFieldArg, ", ") "}" :
    term <= expected => do
  let fields := args.getElems.map (·.raw)
  let tac := tac.map fun t => ⟨t.raw[1]⟩
  match tag with
  | some t => elabTerm (← `(⟨$t, $(← elabSlotsTerm (← `(Shape.slotsAt $shape (some $t))) fields tac)⟩)) expected
  | none => elabTerm (← elabSlotsTerm (← `(Shape.slotsAt $shape none)) fields tac) expected

end Tazuna
