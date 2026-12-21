import Tazuna.Smt.SearchGoal
import Tazuna.Smt.Reached
import Tazuna.Smt.Cone

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

def SymInput.silent : SymInput L v lf n → Bool
  | .query .. => true
  | _ => false

def mayShow (P : List (AnySite T)) : BehaviorTarget → SymInput L v lf n → Bool
  | .event V, inp => !inp.silent && match eventDecl v with
    | some i => match inp.evs P i, v.event with
      | some ns, .adt i a => ns.any fun k => variantName (TypeDecl.altsAt T i a) k == V
      | _, _ => true
    | none => true
  | .request _ _, inp => !inp.silent && (inp.isClock || match eventDecl v with
    | some i => inp.evs P i != some []
    | none => true)
  | _, _ => true

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

/-- `mayShow` with the events the step may emit read beforehand: `ev` is the step's `evs` of the service's event
type, none where the type is not the spec's own (`mayShowBy_eq`). -/
def mayShowBy (ev : Option (Option (List Nat))) : BehaviorTarget → SymInput L v lf n → Bool
  | .event V, inp => !inp.silent && match ev, v.event with
    | some (some ns), .adt i a => ns.any fun k => variantName (TypeDecl.altsAt T i a) k == V
    | _, _ => true
  | .request _ _, inp => !inp.silent && (inp.isClock || match ev with
    | some e => e != some []
    | none => true)
  | _, _ => true

theorem mayShowBy_eq (g : BehaviorTarget) (inp : SymInput L v lf n) :
    mayShowBy ((eventDecl v).map (inp.evs P ·)) g inp = mayShow P g inp := by
  cases g <;> simp only [mayShowBy, mayShow] <;> cases eventDecl v <;> try rfl
  simp only [Option.map_some]
  generalize SymInput.evs P _ inp = e
  generalize v.event = t
  cases e <;> cases t <;> rfl

end

section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T}
open TermTable

/-- The hits of the targets `gs` at one step, built in a fork of the step's table: each the kind test where the step
may show the target, and false elsewhere; the step's events are read once. -/
-- Irreducible: types name it, and `simp` would otherwise evaluate it.
@[irreducible] def showsHits {lf : LayoutFacts v} (P : List (AnySite T)) (gs : List BehaviorTarget) {n : Nat}
    (inp : SymInput L v lf n) (a : StepAsk L v lf inp.stepKind) : Grown a.kind.tab GoalsIn :=
  let ev := (eventDecl v).map (inp.evs P ·)
  (G.mapT TmIn.plain Tm.Valid.le (t := a.kind.tab.fork) gs fun hle g _ =>
    if mayShowBy ev g inp then kindHitT L g inp ⟨a.t.val.out, a.t.valid.1.le ((TermTable.le_fork _).trans hle)⟩
    else G.lit false).weaken (TermTable.le_fork _)

variable {L} in
/-- Each hit holds where the step, from a state whose terms are its own, hits its target and may show it. -/
theorem showsHits_keeps [Runnable v] {lf : LayoutFacts v} (gs : List BehaviorTarget) {n : Nat}
    (inp : SymInput L v lf n) (a : StepAsk L v lf inp.stepKind) :
    (showsHits L P gs inp a).Keeps fun X r => Forall2 (fun g hit => mayShow P g inp = true → ∀ hc M s x,
      inp.decode M L hc = some x → a.t.val.out.Rel X M L lf s x (step v s x) →
      (∀ f, (step v s x).outcome ≠ .halted (.fault f)) → Hits v g x (step v s x) → X.Holds M hit) gs r.ids := by
  unfold showsHits
  exact G.mapT_keeps gs _ fun g _ _ hle => by
    split
    · rename_i hm
      exact (kindHitT_hits g _).mono fun X _ hc hmay => hc
    · rename_i hm
      exact fun X _ hmay => absurd (by rw [mayShowBy_eq]; exact hmay) hm

/-- The dead question of each target in `gs` at one step: the targets' hits (`showsHits`) judged false together
(`TermTable.falses`); none where the target's hit folds to false. -/
def showsAsks {lf : LayoutFacts v} (P : List (AnySite T)) (gs : List BehaviorTarget) {n : Nat}
    (inp : SymInput L v lf n) (a : StepAsk L v lf inp.stepKind) : List (Option TypedScript) :=
  let r := showsHits L P gs inp a
  (r.val.ids.attach.zip (r.tab.falses r.val.ids r.val.valid)).map fun p =>
    if p.2 then none else some (a.ask ⟨r.tab, r.le, ⟨p.1.1.id, r.val.valid _ p.1.2⟩⟩)

variable {L} in
/-- The `j`th dead question at a step is none where its hit holds in no model, or the question of its hit: a term
built in a table that keeps the step's, which holds where the step hits the target and may show it. -/
theorem showsAsks_get [Runnable v] {lf : LayoutFacts v} (gs : List BehaviorTarget) {n : Nat} {inp : SymInput L v lf n}
    (a : StepAsk L v lf inp.stepKind) {j : Nat} (hj : j < gs.length) :
    ∃ r : Grown a.kind.tab (TmIn · .bool), (mayShow P gs[j] inp = true → ∀ hc M s x, inp.decode M L hc = some x →
        a.t.val.out.Rel r.tab M L lf s x (step v s x) → (∀ f, (step v s x).outcome ≠ .halted (.fault f)) →
        Hits v gs[j] x (step v s x) → r.tab.Holds M r.val.tm) ∧
      ((showsAsks L P gs inp a)[j]? = some none ∧ (∀ M, ¬ r.tab.Holds M r.val.tm) ∨
        (showsAsks L P gs inp a)[j]? = some (some (a.ask r))) := by
  let R := showsHits L P gs inp a
  have hm := showsHits_keeps (P := P) gs inp a R.tab (.refl _)
  simp only [] at hm
  obtain ⟨hit, hhj, hR⟩ := forall2_getElem? hm (List.getElem?_eq_getElem hj)
  have hjl : j < R.val.ids.length := (List.getElem?_eq_some_iff.1 hhj).1
  refine ⟨⟨R.tab, R.le, ⟨hit.id, R.val.valid hit (List.mem_of_getElem? hhj)⟩⟩, hR, ?_⟩
  unfold showsAsks
  simp only [List.getElem?_map, TermTable.falses_eq]
  rw [List.getElem?_eq_getElem (by simpa using hjl)]
  simp only [Option.map_some, List.getElem_zip, List.getElem_attach, List.getElem_map]
  obtain ⟨_, e⟩ := List.getElem_of_getElem? hhj
  split
  · rename_i hf
    exact .inl ⟨rfl, fun M => TermTable.not_holds_of_folds (e ▸ hf) M⟩
  · exact .inr (by simp only [e]; rfl)

variable {L} in
theorem showsAsks_length [Runnable v] {lf : LayoutFacts v} (gs : List BehaviorTarget) {n : Nat}
    (inp : SymInput L v lf n) (a : StepAsk L v lf inp.stepKind) : (showsAsks L P gs inp a).length = gs.length := by
  unfold showsAsks
  simp only [List.length_map, List.length_zip, List.length_attach, TermTable.falses_eq, Nat.min_self]
  exact (forall2_length (showsHits_keeps (P := P) gs inp a _ (.refl _))).symm

end

section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T}

/-- The `j`th target of `gs` is not shown by the step `inp`: its bound holds or `F` does, and its dead question is
unsatisfiable where asked. -/
def ShowsObligation (gs : List BehaviorTarget) (j : Nat) {lf : LayoutFacts v} (P : List (AnySite T)) [Runnable v]
    (chk : Checked P v) (senv : ServiceEnv L P v lf) (coded : StateCoded L lf) (F : Prop)
    (inp : SymInput L v lf senv.nT) : Prop :=
  BoundObligation L P v chk senv coded F inp ∧
    ∀ a, stepAsk L P v senv chk coded inp = a → ∀ q, (showsAsks L P gs inp a)[j]? = some (some q) →
      Unsat L lf.table q

end

section
variable {L : Layout} {M : SolverModel} {v : ServiceV T} {P : List (AnySite T)}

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
variable {v : ServiceV T} {lf : LayoutFacts v} {n : Nat} {M : SolverModel} {L : Layout} {P : List (AnySite T)}

theorem silent_step [Runnable v] {inp : SymInput L v lf n} (h : inp.silent = true) {hc : v.caller.isStructureFree T = true} {x : Input v}
    (hx : inp.decode M L hc = some x) (s : State v) : (step v s x).events = [] ∧ (step v s x).out = [] := by
  cases inp with
  | query k caller payload =>
    simp only [SymInput.decode, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
    obtain ⟨c, -, y, -, rfl⟩ := hx
    obtain ⟨_, -, hs⟩ := Step.query_done s k _ _
    rw [hs]; exact ⟨rfl, rfl⟩
  | _ => simp [SymInput.silent] at h

theorem mayShow_sound [Runnable v] {P : List (AnySite T)} {g : BehaviorTarget} {inp : SymInput L v lf n}
    (h : mayShow P g inp = false) {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    {s : State v} (hs : Step.PendingInv P s) : ¬ Hits v g x (step v s x) := by
  have hed : v.event.isStructureFree T = true := by
    have := v.apply.ht
    simp only [Ty.isStructureFree_fn, Ty.isStructureFrees_cons, Ty.isStructureFrees_nil, Bool.and_true, Bool.and_eq_true] at this
    exact this.1.2
  have noEvents : ∀ i, eventDecl v = some i → inp.evs P i = some [] → (step v s x).events = [] := by
    intro i hi hns
    obtain ⟨hUser, a, hev⟩ := eventDecl_some hi
    obtain ⟨hq, hcas, hent, -⟩ := evs_entry hns hx
    have hst := Step.step_events hUser hq hcas s hs x hent
    cases he : (step v s x).events with
    | nil => rfl
    | cons ev _ =>
      exact (ok_variant (V := variantOf v.event ev) v.event hed ev hev
        (hst.1 ev (by simp [he]) hed) rfl rfl).elim
  cases g with
  | event V =>
    simp only [mayShow, Bool.and_eq_false_iff, Bool.not_eq_false'] at h
    rw [hits_event]
    rintro ⟨ev, hev, hv⟩
    replace hev := x.shownEvents_sub hev
    rcases h with hsil | hm
    · rw [(silent_step hsil hx s).1] at hev; cases hev
    · split at hm
      · rename_i i hi
        split at hm
        · rename_i ns _ _ _ hns hevt'
          obtain ⟨hUser, a, hevt⟩ := eventDecl_some hi
          rw [hevt] at hevt'
          cases hevt'
          obtain ⟨hq, hcas, hent, -⟩ := evs_entry hns hx
          exact ok_variant v.event hed ev hevt
            ((Step.step_events hUser hq hcas s hs x hent).1 ev hev hed) hm hv
        · cases hm
      · cases hm
  | request e m =>
    simp only [mayShow, Bool.and_eq_false_iff, Bool.not_eq_false', Bool.or_eq_false_iff] at h
    rw [hits_request]
    rintro ⟨o, ho, -⟩
    rcases h with hsil | ⟨hcl, hm⟩
    · rw [(silent_step hsil hx s).2] at ho; cases ho
    · split at hm
      · rename_i i hi
        have hns : inp.evs P i = some [] := by simpa using hm
        obtain ⟨hUser, -, -⟩ := eventDecl_some hi
        obtain ⟨hq, hcas, hent, hclk⟩ := evs_entry hns hx
        have hout := (Step.step_events hUser hq hcas s hs x hent).2 (by rw [hclk, hcl])
        rcases hout with hout | hout
        · rw [hout] at ho; cases ho
        · exact hout (noEvents i hi hns)
      · cases hm
  | _ => simp [mayShow] at h

end

/-- A step whose `j`th dead question has no model where it is asked does not hit the target `gs[j]`. -/
theorem step_unshown {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf)
    {coded : StateCoded L lf} (gs : List BehaviorTarget) {j : Nat} (hj : j < gs.length)
    {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind} (ha : stepAsk L P v senv chk coded inp = a)
    (hshow : ∀ q, (showsAsks L P gs inp a)[j]? = some (some q) → q.Refuted M)
    {s : State v} (hS : a.S.val.decode a.kind.tab M L lf = some s)
    (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s) (hheld : Step.invariants s = [])
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : a.t.val.out.Hit a.kind.tab M) (hsb : L.written.state s = true) (hxb : L.written.input x = true)
    (hb : a.bound.Refuted M ∨ StepFits L P v s x)
    (hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f)) : ¬ Hits v gs[j] x (step v s x) := by
  cases hmay : mayShow P gs[j] inp
  · exact mayShow_sound hmay hx hinv
  intro hhit
  obtain ⟨hside, hheldH, hcond, -⟩ := stepAsk_step chk senv ha hS hinv hsupp hkeys hheld hx hcase hsb hxb hb
  obtain ⟨hit, hmean, hq⟩ := showsAsks_get gs a hj
  have hh := hmean hmay hc M s x hx (stepAsk_rel_at chk senv ha hS hinv hsupp hkeys hheld hx hcase hsb hxb hb hit.le)
    hno hhit
  rcases hq with ⟨-, hf⟩ | hq
  · exact hf M hh
  · exact stepAsk_goal chk senv ha hS hsupp hkeys hx hcase hsb hxb hside hheldH hcond (hshow _ hq) hh

theorem hits_front [Runnable v] {g : BehaviorTarget} {s : State v} {x : Input v} :
    Hits v g x (step v (s.front x) x) ↔ Hits v g x (step v s x) := by
  obtain ⟨ho, hev, hout, -⟩ := Step.step_front s x
  simp only [Hits, classes, ho, hev, hout]

theorem unshown_at {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L P v lf)
    {coded : StateCoded L lf} (gs : List BehaviorTarget) {j : Nat} (hj : j < gs.length) (hg : gs[j].byQuery = false)
    (hinit : Step.invariants (Step.State.init v) = [])
    (is : List (Input v)) (hvalid : Step.ValidRun (Step.State.init v) is) (x : Input v)
    {F : Prop} (hF : F → StepFits L P v (run v (Step.State.init v) is).1 x)
    (hl : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), ShowsObligation L gs j P chk senv coded F inp)
    (hs : Within L lf (run v (Step.State.init v) is).1) (hx : (inputVals L chk.callerStructureFree x).isSome)
    (hxb : L.written.input x = true)
    (hno : ∀ f, (step v (run v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f)) :
    ¬ Hits v gs[j] x (step v (run v (Step.State.init v) is).1 x) := by
  obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 hx
  have hord : ∀ m ∈ v.machines, m.key.comparable T = true := fun m hm => chk.keyComparable m hm
  have hsupp := Step.run_supp he chk.sites chk.reach _ Step.init_inv (Step.init_supp he) is hvalid
  have hkeys := run_keys _ (Step.init_keys hord chk.idle) is
  rcases reached_kind chk senv (run_inv chk.sites chk.reach _ Step.init_inv is) hsupp
      (Tazuna.Ir.run_invariants _ is hinit) hkeys hs x hivs hxb with
      ⟨inp, hmem, M, r⟩ | ⟨-, -, -, hq | hf⟩
  · obtain ⟨hor, hshow⟩ := hl inp hmem
    have ha : stepAsk L P v senv chk coded inp = _ := rfl
    replace hshow := hshow _ ha
    obtain ⟨ho, -⟩ := Step.step_front (run v (Step.State.init v) is).1 x
    rw [← hits_front]
    have hfs := stepAsk_fields L P v senv chk coded inp
    refine step_unshown chk senv gs hj ha (fun q hq => ?_) r.state r.inv r.supp r.keys r.held
      r.input r.case r.bounded r.inBounds (hor.imp (r.ask ha) (fun h => stepFits_front.2 (hF h))) (fun f => ho ▸ hno f)
    obtain ⟨hit, -, hq'⟩ := showsAsks_get (P := P) gs (stepAsk L P v senv chk coded inp) hj
    obtain rfl : q = (stepAsk L P v senv chk coded inp).ask hit := by
      rcases hq' with ⟨h, -⟩ | h <;> rw [h] at hq <;> cases hq; rfl
    refine r.unsat _ hfs.2.1 (hfs.1.symm ▸ senv.hdatatypes :
      L.datatypes? lf.table = some (stepAsk L P v senv chk coded inp).datatypes) ?_ (hshow _ hq)
    show (stepAsk L P v senv chk coded inp).tys.mapM L.sort? = some (stepAsk L P v senv chk coded inp).vars
    rw [hfs.2.1, hfs.2.2, List.mapM_append, stateSorts_eq, SymInput.sorts_eq senv.inputs]
    rfl
  · obtain ⟨i, c, y, rfl⟩ := hq
    exact query_unshown hg _ i c y
  · obtain ⟨w, hf⟩ := hf
    rw [hf]; rintro ⟨c, hc, -⟩; simp [classes, responseClasses] at hc

theorem unshown_within {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L P v lf)
    {coded : StateCoded L lf} (gs : List BehaviorTarget) {j : Nat} (hj : j < gs.length) (hg : gs[j].byQuery = false)
    (hinit : Step.invariants (Step.State.init v) = [])
    (is : List (Input v)) (hvalid : Step.ValidRun (Step.State.init v) is) (x : Input v)
    (hl : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v),
      ShowsObligation L gs j P chk senv coded (StepFits L P v (run v (Step.State.init v) is).1 x) inp)
    (hs : Within L lf (run v (Step.State.init v) is).1) (hx : (inputVals L chk.callerStructureFree x).isSome)
    (hxb : L.written.input x = true)
    (hno : ∀ f, (step v (run v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f)) :
    ¬ Hits v gs[j] x (step v (run v (Step.State.init v) is).1 x) :=
  unshown_at chk he senv gs hj hg hinit is hvalid x id hl hs hx hxb hno

theorem unshown_sound {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L P v lf)
    {coded : StateCoded L lf} (gs : List BehaviorTarget) {j : Nat} (hj : j < gs.length) (hg : gs[j].byQuery = false)
    (hinit : Step.invariants (Step.State.init v) = [])
    (h0 : initFits L lf = true) (hin : inputsFit L lf = true)
    (hl : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), ShowsObligation L gs j P chk senv coded False inp)
    (is : List (Input v)) (hvalid : Step.ValidRun (Step.State.init v) is) (hib : ∀ y ∈ is, L.written.input y = true)
    (x : Input v) (hxb : L.written.input x = true)
    (hno : ∀ f, (step v (run v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f)) :
    ¬ Hits v gs[j] x (step v (run v (Step.State.init v) is).1 x) := by
  have hb : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), BoundObligation L P v chk senv coded False inp :=
    fun inp hm => (hl inp hm).1
  have hW := run_within chk he senv hin hb hinit h0 is hvalid hib
  rcases inputs_fit chk hin hW x hxb with hx | hu
  · exact unshown_at chk he senv gs hj hg hinit is hvalid x False.elim hl hW hx hxb hno
  · rw [hu]; rintro ⟨c, hc, -⟩; simp [classes, responseClasses] at hc

end

end Tazuna.Smt
