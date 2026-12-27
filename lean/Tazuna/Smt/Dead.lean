import Tazuna.Smt.Shows
import Tazuna.Smt.Safe
import Tazuna.Smt.Cone

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

section
variable {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

def _root_.Tazuna.Ir.StepKind.silent : StepKind v → Bool
  | .query _ => true
  | _ => false

/-- The events a step of the kind `k` may emit (`StepKind.evs`), none where the service's event type is not the spec's
own. The kind is in the type, so a test of `k` reads no other kind's. -/
def EmitsOf (lf : LayoutFacts v) (k : StepKind v) : Type :=
  {evs : Option (Option (List Nat)) // evs = (eventDecl v).map (k.evs lf ·)}

def _root_.Tazuna.Ir.StepKind.emits (lf : LayoutFacts v) (k : StepKind v) : EmitsOf lf k := ⟨_, rfl⟩

/-- Whether a step of the kind `k` may show the target. -/
def EmitsOf.mayShow {k : StepKind v} (evs : EmitsOf lf k) : BehaviorTarget → Bool
  | .event V => !k.silent && match evs.val, v.event with
    | some (some ns), .adt i a => ns.any fun n => variantName (TypeDecl.altsAt T i a) n == V
    | _, _ => true
  | .request _ _ => !k.silent && (k.isClock || match evs.val with
    | some e => e != some []
    | none => true)
  | _ => true

end

section
variable (L : Layout T) {v : ServiceV T}
open TermTable

/-- The hits of the targets `gs` at one step, built in a fork of the step's table: each the kind test where the step
may show the target, and false elsewhere; the step's events are read once. -/
-- Irreducible: types name it, and `simp` would otherwise evaluate it.
@[irreducible] def showsHits {lf : LayoutFacts v} (gs : List BehaviorTarget) {n : Nat}
    (inp : SymInput lf n) (a : StepAsk L v lf inp.kind) : Build a.kind.tab GoalsIn :=
  let evs := inp.kind.emits lf
  (G.mapT TmIn.plain (t := a.kind.tab.fork) gs fun hle g _ =>
    if evs.mayShow g then kindHitT L g (a.step.lift ((TermTable.le_fork _).trans hle))
    else G.lit false).weaken (TermTable.le_fork _)

variable {L} in
/-- Each hit holds where the step, from a state whose terms are its own, hits its target and may show it. -/
theorem showsHits_keeps [Runnable v] {lf : LayoutFacts v} (gs : List BehaviorTarget) {n : Nat}
    (inp : SymInput lf n) (a : StepAsk L v lf inp.kind) :
    (showsHits L gs inp a).Keeps fun X r => Forall2 (fun g hit => (inp.kind.emits lf).mayShow g = true → ∀ hc M s x,
      inp.decode M L hc = some x → a.t.val.out.Rel X M L lf s x (step v s x) →
      (∀ f, (step v s x).outcome ≠ .halted (.fault f)) → Hits v g x (step v s x) → X.Holds M hit) gs r.val := by
  unfold showsHits
  exact G.mapT_keeps gs _ fun g _ _ hle => by
    split
    · rename_i hm
      exact (kindHitT_hits g _).mono fun X _ hc hmay => hc
    · rename_i hm
      exact fun X _ hmay => absurd hmay hm

/-- The goal of each target in `gs` at one step: the targets' hits (`showsHits`) judged false together
(`TermTable.falses`); none where the target's hit folds to false. -/
def showsGoals {lf : LayoutFacts v} (gs : List BehaviorTarget) {n : Nat}
    (inp : SymInput lf n) (a : StepAsk L v lf inp.kind) : List (Option (Build a.kind.tab (TmIn · .bool))) :=
  let r := showsHits L gs inp a
  (r.val.val.attach.zip (r.tab.falses r.val.val)).map fun p =>
    if p.2 then none else some ⟨r.tab, r.le, ⟨p.1.1.id, r.val.valid _ p.1.2⟩⟩

/-- The dead question of each target in `gs` at one step, which asks its goal (`showsGoals`). -/
def showsAsks {lf : LayoutFacts v} (gs : List BehaviorTarget) {n : Nat}
    (inp : SymInput lf n) (a : StepAsk L v lf inp.kind) : List (Option Posed) :=
  (showsGoals L gs inp a).map (·.map a.pose)

variable {L} in
theorem showsGoals_length [Runnable v] {lf : LayoutFacts v} (gs : List BehaviorTarget) {n : Nat} (inp : SymInput lf n)
    (a : StepAsk L v lf inp.kind) : (showsGoals L gs inp a).length = gs.length := by
  have := forall2_length (showsHits_keeps gs inp a _ (.refl _))
  simp [showsGoals, TermTable.falses, this]

variable {L} in
theorem showsAsks_get [Runnable v] {lf : LayoutFacts v} (gs : List BehaviorTarget) {n : Nat} {inp : SymInput lf n}
    (a : StepAsk L v lf inp.kind) {j : Nat} (hj : j < gs.length) :
    ∃ r : Build a.kind.tab (TmIn · .bool), ((inp.kind.emits lf).mayShow gs[j] = true →
      ∀ hc M s x, inp.decode M L hc = some x →
        a.t.val.out.Rel r.tab M L lf s x (step v s x) → (∀ f, (step v s x).outcome ≠ .halted (.fault f)) →
        Hits v gs[j] x (step v s x) → r.tab.Holds M r.val.tm) ∧
      ((showsAsks L gs inp a)[j]? = some none ∧ (∀ M, ¬ r.tab.Holds M r.val.tm) ∨
        (showsAsks L gs inp a)[j]? = some (some (a.pose r))) := by
  let R := showsHits L gs inp a
  have hm := showsHits_keeps gs inp a R.tab (.refl _)
  simp only [] at hm
  obtain ⟨hit, hhj, hR⟩ := forall2_getElem? hm (List.getElem?_eq_getElem hj)
  have hjl : j < R.val.val.length := (List.getElem?_eq_some_iff.1 hhj).1
  refine ⟨⟨R.tab, R.le, ⟨hit.id, R.val.valid hit (List.mem_of_getElem? hhj)⟩⟩, hR, ?_⟩
  unfold showsAsks showsGoals
  simp only [List.getElem?_map, TermTable.falses]
  rw [List.getElem?_eq_getElem (by simpa using hjl)]
  simp only [Option.map_some, List.getElem_zip, List.getElem_attach, List.getElem_map]
  obtain ⟨_, e⟩ := List.getElem_of_getElem? hhj
  split
  · rename_i hf
    exact .inl ⟨rfl, fun M => TermTable.not_holds_of_folds (e ▸ hf) M⟩
  · exact .inr (by simp only [e]; rfl)

end

section
variable (L : Layout T) {v : ServiceV T}

/-- The `j`th target of `gs` is not shown by the step `inp`: its bound holds or `F` does, and its dead question is
unsatisfiable where asked. -/
def ShowsObligation (gs : List BehaviorTarget) (j : Nat) {lf : LayoutFacts v} 
    [Runnable v]
    (chk : Checked v) (senv : ServiceEnv L v lf) (coded : StateCoded L lf) (F : Prop)
    (inp : SymInput lf senv.nT) : Prop :=
  BoundObligation L v chk senv coded F inp ∧
    ∀ a, stepAsk L v senv chk coded inp = a → ∀ q, (showsAsks L gs inp a)[j]? = some (some q) →
      q.Unsat L lf.table

end

section
variable {L : Layout T} {M : SolverModel} {v : ServiceV T} 

theorem query_unshown [Runnable v] {g : BehaviorTarget} (hg : g.byQuery = false) (s : State v)
    (i : Fin v.queries.length) (c : v.caller.den0 T) (y : (v.queries.get i).payload.den0 T) :
    ¬ Hits v g (.query i c y) (step v s (.query i c y)) := by
  rintro ⟨cl, hcl, hcov⟩
  obtain ⟨hl, hb, hs⟩ := Step.query_done s i c y
  simp only [classes, hs, Input.shownEvents_nil, List.map_nil, List.append_nil] at hcl
  rcases Step.done_inv hb with ⟨w, rfl, -⟩ | ⟨o, rfl, -⟩
  · cases w <;>
    · simp only [responseClasses, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hcl
      first
      | (subst hcl
         cases g <;> simp_all [BehaviorTarget.byQuery])
      | (obtain ⟨r, -, rfl⟩ := hcl
         cases hcov
         simp [BehaviorTarget.byQuery] at hg)
  · simp only [responseClasses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    subst hcl
    cases g <;> simp_all [BehaviorTarget.byQuery]

section
variable {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {M : SolverModel} {L : Layout T} 
    

theorem silent_step [Runnable v] {inp : SymInput lf n} (h : inp.kind.silent = true) {hc : v.caller.isStructureFree T = true} {x : Input v}
    (hx : inp.decode M L hc = some x) (s : State v) : (step v s x).events = [] ∧ (step v s x).out = [] := by
  obtain ⟨⟨kd, slot⟩, b⟩ := inp
  cases kd with
  | query k =>
    simp only [SymInput.decode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
    obtain ⟨c, -, y, -, rfl⟩ := hx
    obtain ⟨_, -, hs⟩ := Step.query_done s k _ _
    rw [hs]; exact ⟨rfl, rfl⟩
  | _ => simp [StepKind.silent] at h

theorem EmitsOf.mayShow_sound [Runnable v] {g : BehaviorTarget} {inp : SymInput lf n}
    (h : (inp.kind.emits lf).mayShow g = false) {hc : v.caller.isStructureFree T = true} {x : Input v}
    (hx : inp.decode M L hc = some x)
    {s : State v} : ¬ Hits v g x (step v s x) := by
  have hed := v.event_isStructureFree
  have noEvents : ∀ i, eventDecl v = some i → inp.kind.evs lf i = some [] → (step v s x).events = [] := by
    intro i hi hns
    obtain ⟨a, hev⟩ := eventDecl_some hi
    obtain ⟨hq, hcas, hent, -⟩ := evs_row hns hx
    have hst := Step.step_events hq hcas s x hent
    cases he : (step v s x).events with
    | nil => rfl
    | cons ev _ =>
      exact (ok_variant (V := variantOf v.event ev) v.event hed ev hev
        (hst.1 ev (by simp [he]) hed) rfl rfl).elim
  cases g with
  | event V =>
    simp only [EmitsOf.mayShow, StepKind.emits, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
    rw [hits_event]
    rintro ⟨ev, hev, hv⟩
    replace hev := x.shownEvents_sub hev
    rcases h with hsil | hm
    · rw [(silent_step hsil hx s).1] at hev; cases hev
    · split at hm
      · rename_i ns i' _ _ hns hevt'
        obtain ⟨i, hi, hns⟩ := Option.map_eq_some_iff.1 hns
        obtain ⟨a, hevt⟩ := eventDecl_some hi
        rw [hevt] at hevt'
        cases hevt'
        obtain ⟨hq, hcas, hent, -⟩ := evs_row hns hx
        exact ok_variant v.event hed ev hevt
          ((Step.step_events hq hcas s x hent).1 ev hev hed) hm hv
      · cases hm
  | request e m =>
    simp only [EmitsOf.mayShow, StepKind.emits, Bool.and_eq_false_iff, Bool.not_eq_false', Bool.or_eq_false_iff] at h
    rw [hits_request]
    rintro ⟨o, ho, -⟩
    rcases h with hsil | ⟨hcl, hm⟩
    · rw [(silent_step hsil hx s).2] at ho; cases ho
    · split at hm
      · rename_i e hns
        obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 hns
        have hns : inp.kind.evs lf i = some [] := by simpa using hm
        obtain ⟨hq, hcas, hent, hclk⟩ := evs_row hns hx
        have hout := (Step.step_events hq hcas s x hent).2 (by rw [hclk, hcl])
        rcases hout with hout | hout
        · rw [hout] at ho; cases ho
        · exact hout (noEvents i hi hns)
      · cases hm
  | _ => simp [EmitsOf.mayShow] at h

end

/-- A step whose `j`th dead question has no model where it is asked does not hit the target `gs[j]`. -/
theorem step_unshown {lf : LayoutFacts v} [Runnable v] (chk : Checked v) (senv : ServiceEnv L v lf)
    {coded : StateCoded L lf} (gs : List BehaviorTarget) {j : Nat} (hj : j < gs.length)
    {inp : SymInput lf senv.nT} {a : StepAsk L v lf inp.kind} (ha : stepAsk L v senv chk coded inp = a)
    (hshow : ∀ q, (showsAsks L gs inp a)[j]? = some (some q) → q.full.Refuted M)
    {s : State v} (hS : a.S.val.decode a.kind.tab M L lf = some s)
    (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s) (hheld : Step.invariants s = [])
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : a.t.val.out.Hit a.kind.tab M) (hsb : L.written.state s = true) (hxb : L.written.input x = true)
    (hb : a.bound.Refuted M ∨ StepFits L v s x)
    (hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f)) : ¬ Hits v gs[j] x (step v s x) := by
  cases hmay : (inp.kind.emits lf).mayShow gs[j]
  · exact EmitsOf.mayShow_sound hmay hx
  intro hhit
  obtain ⟨hside, hheldH, hcond, -⟩ := stepAsk_step chk senv ha hS hsupp hkeys hheld hx hcase hsb hxb hb
  obtain ⟨hit, hmean, hq⟩ := showsAsks_get gs a hj
  have hh := hmean hmay hc M s x hx (stepAsk_rel_at chk senv ha hS hsupp hkeys hheld hx hcase hsb hxb hb hit.le)
    hno hhit
  rcases hq with ⟨-, hf⟩ | hq
  · exact hf M hh
  · exact stepAsk_goal chk senv ha hS hsupp hkeys hx hcase hsb hxb hside hheldH hcond (hshow _ hq) hh

theorem hits_front [Runnable v] {g : BehaviorTarget} {s : State v} {x : Input v} :
    Hits v g x (step v (s.front x) x) ↔ Hits v g x (step v s x) := by
  obtain ⟨ho, hev, hout, -⟩ := Step.step_front s x
  simp only [Hits, classes, ho, hev, hout]

/-- The step shows the target only by faulting. -/
def Unshown (g : BehaviorTarget) [Runnable v] (s : State v) (x : Input v) : Prop :=
  (∀ f, (step v s x).outcome ≠ .halted (.fault f)) → ¬ Hits v g x (step v s x)

theorem unshown_idle [Runnable v] {g : BehaviorTarget} (hg : g.byQuery = false) {s : State v} {x : Input v}
    (h : (∃ i c y, x = .query i c y) ∨ ∃ w, step v s x = ⟨s, .halted (.notEnabled w), [], []⟩) : Unshown g s x := by
  rintro -
  rcases h with ⟨i, c, y, rfl⟩ | ⟨w, h⟩
  · exact query_unshown hg _ i c y
  · rw [h]; rintro ⟨c, hc, -⟩; simp [classes, responseClasses] at hc

theorem unshown_of_questions {lf : LayoutFacts v} [Runnable v] {chk : Checked v} {senv : ServiceEnv L v lf} {coded : StateCoded L lf}
    {inp : SymInput lf senv.nT} (hm : inp ∈ proveInputs v lf senv.nT (stateWidth v)) {gs : List BehaviorTarget} {j : Nat} (hj : j < gs.length)
    (hg : gs[j].byQuery = false) {A : State v → Input v → Prop}
    (hl : ∀ s x, A s x → ShowsObligation L gs j chk senv coded (StepFits L v s x) inp) :
    inp.kind.Safe L.count L.written A (Unshown gs[j]) := by
  intro s x h hof hA hno
  rcases inputVals_of_fits chk coded h.kept h.fits with hv | hu
  case inr => exact unshown_idle hg (.inr ⟨_, hu⟩) hno
  obtain ⟨_, hivs⟩ := Option.isSome_iff_exists.1 hv
  rcases reached_kind chk senv h.kept h.within x hivs h.written with ⟨inp', hm', hof', M, r⟩ | ⟨-, -, -, halt⟩
  · cases proveInputs_unique hm hm' (hof.unique hof')
    obtain ⟨hor, hshow⟩ := hl s x hA
    have ha : stepAsk L v senv chk coded inp = _ := rfl
    replace hshow := hshow _ ha
    obtain ⟨ho, -⟩ := Step.step_front s x
    rw [← hits_front]
    have hfs := stepAsk_fields L v senv chk coded inp
    refine step_unshown chk senv gs hj ha (fun q hq => ?_) r.state r.kept.below r.kept.keys r.kept.held
      r.input r.case r.bounded r.inBounds (hor.imp (r.ask ha) stepFits_front.2) (fun f => ho ▸ hno f)
    obtain ⟨hit, -, hq'⟩ := showsAsks_get gs (stepAsk L v senv chk coded inp) hj
    obtain rfl : q = (stepAsk L v senv chk coded inp).pose hit := by
      rcases hq' with ⟨h, -⟩ | h <;> rw [h] at hq <;> cases hq; rfl
    refine r.unsat _ hfs.2.1 (hfs.1.symm ▸ senv.hdatatypes :
      L.datatypes? lf.table = some (stepAsk L v senv chk coded inp).datatypes) ?_ (hshow _ hq)
    show (stepAsk L v senv chk coded inp).tys.mapM L.sort? = some (stepAsk L v senv chk coded inp).vars
    rw [hfs.2.1, hfs.2.2, List.mapM_append, stateSorts_eq, SymInput.tys, StepKind.sorts_eq senv.inputs]
    rfl
  · exact unshown_idle hg halt hno

theorem unshown_of_kinds [Runnable v] {S : Ty → Nat} {w : Written} {g : BehaviorTarget} (hg : g.byQuery = false)
    {A : State v → Input v → Prop} (hl : ∀ k : StepKind v, k.writes = true → k.Safe S w A (Unshown g))
    {s : State v} {x : Input v} (h : InScope S w s x) (hA : A s x) : Unshown g s x := by
  rcases step_covered h.kept x with ⟨k, hk, hof⟩ | ⟨-, -, halt⟩
  · exact hl k hk s x h hof hA
  · exact unshown_idle hg halt

end

end Tazuna.Smt
