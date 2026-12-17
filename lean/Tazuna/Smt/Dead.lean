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
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T} (g : BehaviorTarget)

def showsAsk {lf : LayoutFacts v} (P : List (AnySite T)) {n : Nat} (inp : SymInput L v lf n) (a : StepAsk L v lf inp.stepKind) : Option TypedScript :=
  if mayShow P g inp then
    let hit := kindHitT L g inp a.t.out
    if hit.isFalse then none else some (a.ask hit)
  else none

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

/-- `showsAsk` of each target in `gs` at one step: the step's events read once, and the targets' hits judged false
together (`Term.falses`). -/
def showsAsks {lf : LayoutFacts v} (P : List (AnySite T)) (gs : List BehaviorTarget) {n : Nat}
    (inp : SymInput L v lf n) (a : StepAsk L v lf inp.stepKind) : List (Option TypedScript) :=
  let ev := (eventDecl v).map (inp.evs P ·)
  let hits := gs.map fun g => if mayShowBy ev g inp then kindHitT L g inp a.t.out else ff
  (hits.zip (Term.falses hits)).map fun (hit, f) => if f then none else some (a.ask hit)

theorem showsAsks_eq {lf : LayoutFacts v} (gs : List BehaviorTarget) {n : Nat} (inp : SymInput L v lf n)
    (a : StepAsk L v lf inp.stepKind) : showsAsks L P gs inp a = gs.map fun g => showsAsk L g P inp a := by
  have hff : ff.isFalse = true := by simp [Term.isFalse, ff, Term.const?, Val.toBool]
  simp only [showsAsks, Term.falses_eq, map_zip_map, List.map_map, Function.comp_def, mayShowBy_eq]
  refine List.map_congr_left fun g _ => ?_
  unfold showsAsk
  cases mayShow P g inp <;> simp [hff]

end

section
variable (L : Layout) {P : List (AnySite T)} {v : ServiceV T} (g : BehaviorTarget)

def ShowsObligation {lf : LayoutFacts v} (P : List (AnySite T)) (senv : ServiceEnv L P v lf) (coded : StateCoded L lf) (F : Prop)
    (inp : SymInput L v lf senv.nT) :
    Prop :=
  BoundObligation L P v senv coded F inp ∧
    ∀ a, stepAsk L P v senv coded inp = a → ∀ q, showsAsk L g P inp a = some q → Unsat L lf.table q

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

theorem step_unshown {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf) {coded : StateCoded L lf}
    {g : BehaviorTarget}
    {inp : SymInput L v lf senv.nT} {a : StepAsk L v lf inp.stepKind} (ha : stepAsk L P v senv coded inp = a)
    (hshow : ∀ q, showsAsk L g P inp a = some q → ∃ c ∈ q.script.asserts, ¬ Holds M c)
    {s : State v} (hS : (SymState.vars (L := L) (v := v) 0).decode M L lf = some s)
    (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s) (hheld : Step.invariants s = [])
    {hc : v.caller.isStructureFree T = true} {x : Input v} (hx : inp.decode M L hc = some x)
    (hcase : Holds M (encodeStep L P v senv (SymState.vars (L := L) 0) inp).out.case)
    (hsb : L.written.state s = true) (hxb : L.written.input x = true)
    (hb : (∃ c ∈ a.bound.script.asserts, ¬ Holds M c) ∨ StepFits L P v s x)
    (hno : ∀ f, (step v s x).outcome ≠ .halted (.fault f)) : ¬ Hits v g x (step v s x) := by
  cases hmay : mayShow P g inp
  · exact mayShow_sound hmay hx hinv
  intro hhit
  obtain ⟨hside, hheldH, hcond, hrel⟩ := stepAsk_step chk senv ha hS hinv hsupp hkeys hheld hx hcase hsb hxb hb
  have hh := kindHitT_holds hx hrel hno hhit
  simp only [showsAsk, hmay, ite_true] at hshow
  split at hshow
  · rename_i hk
    exact Term.not_holds_of_isFalse M hk hh
  · exact stepAsk_goal chk senv ha hS hsupp hkeys hx hcase hsb hxb hside hheldH hcond (hshow _ rfl) hh

theorem hits_front [Runnable v] {g : BehaviorTarget} {s : State v} {x : Input v} :
    Hits v g x (step v (s.front x) x) ↔ Hits v g x (step v s x) := by
  obtain ⟨ho, hev, hout, -⟩ := Step.step_front s x
  simp only [Hits, classes, ho, hev, hout]

theorem unshown_at {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L P v lf)
    {coded : StateCoded L lf} 
    {g : BehaviorTarget} (hg : g.byQuery = false)
    (hinit : Step.invariants (Step.State.init v) = [])
    (is : List (Input v)) (hvalid : Step.ValidRun (Step.State.init v) is) (x : Input v)
    {F : Prop} (hF : F → StepFits L P v (run v (Step.State.init v) is).1 x)
    (hl : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), ShowsObligation L g P senv coded F inp)
    (hs : Within L lf (run v (Step.State.init v) is).1) (hx : (inputVals L chk.callerStructureFree x).isSome)
    (hxb : L.written.input x = true)
    (hno : ∀ f, (step v (run v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f)) :
    ¬ Hits v g x (step v (run v (Step.State.init v) is).1 x) := by
  obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 hx
  have hord : ∀ m ∈ v.machines, m.key.comparable T = true := fun m hm => chk.keyComparable m hm
  have hsupp := Step.run_supp he chk.sites chk.reach _ Step.init_inv (Step.init_supp he) is hvalid
  have hkeys := run_keys _ (Step.init_keys hord chk.idle) is
  rcases reached_kind chk senv (run_inv chk.sites chk.reach _ Step.init_inv is) hsupp
      (Tazuna.Ir.run_invariants _ is hinit) hkeys hs x hivs hxb with
      ⟨inp, hmem, M, r⟩ | ⟨-, -, -, hq | hf⟩
  · obtain ⟨hor, hshow⟩ := hl inp hmem
    have ha : stepAsk L P v senv coded inp = _ := rfl
    replace hshow := hshow _ ha
    obtain ⟨ho, -⟩ := Step.step_front (run v (Step.State.init v) is).1 x
    rw [← hits_front]
    refine step_unshown chk senv ha (fun q hq => r.unsat q ?_ ?_ ?_ (hshow q hq)) r.state r.inv r.supp r.keys r.held
      r.input r.case r.bounded r.inBounds (hor.imp (r.ask ha) (fun h => stepFits_front.2 (hF h))) (fun f => ho ▸ hno f)
    all_goals
      simp only [showsAsk] at hq
      split at hq
      · split at hq
        · cases hq
        · cases hq
          first
            | exact (stepAsk_ok ha).tys
            | exact (stepAsk_ok ha).dts
            | exact (stepAsk_ok ha).vars
      · cases hq
  · obtain ⟨i, c, y, rfl⟩ := hq
    exact query_unshown hg _ i c y
  · obtain ⟨w, hf⟩ := hf
    rw [hf]; rintro ⟨c, hc, -⟩; simp [classes, responseClasses] at hc

theorem unshown_within {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L P v lf)
    {coded : StateCoded L lf} 
    {g : BehaviorTarget} (hg : g.byQuery = false)
    (hinit : Step.invariants (Step.State.init v) = [])
    (is : List (Input v)) (hvalid : Step.ValidRun (Step.State.init v) is) (x : Input v)
    (hl : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v),
      ShowsObligation L g P senv coded (StepFits L P v (run v (Step.State.init v) is).1 x) inp)
    (hs : Within L lf (run v (Step.State.init v) is).1) (hx : (inputVals L chk.callerStructureFree x).isSome)
    (hxb : L.written.input x = true)
    (hno : ∀ f, (step v (run v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f)) :
    ¬ Hits v g x (step v (run v (Step.State.init v) is).1 x) :=
  unshown_at chk he senv hg hinit is hvalid x id hl hs hx hxb hno

theorem unshown_sound {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L P v lf)
    {coded : StateCoded L lf} 
    {g : BehaviorTarget} (hg : g.byQuery = false)
    (hinit : Step.invariants (Step.State.init v) = [])
    (h0 : initFits L lf = true) (hin : inputsFit L lf = true)
    (hl : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), ShowsObligation L g P senv coded False inp)
    (is : List (Input v)) (hvalid : Step.ValidRun (Step.State.init v) is) (hib : ∀ y ∈ is, L.written.input y = true)
    (x : Input v) (hxb : L.written.input x = true)
    (hno : ∀ f, (step v (run v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f)) :
    ¬ Hits v g x (step v (run v (Step.State.init v) is).1 x) := by
  have hb : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), BoundObligation L P v senv coded False inp :=
    fun inp hm => (hl inp hm).1
  have hW := run_within chk he senv hin hb hinit h0 is hvalid hib
  rcases inputs_fit chk hin hW x hxb with hx | hu
  · exact unshown_at chk he senv hg hinit is hvalid x False.elim hl hW hx hxb hno
  · rw [hu]; rintro ⟨c, hc, -⟩; simp [classes, responseClasses] at hc

end

end Tazuna.Smt
