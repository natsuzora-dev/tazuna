import Tazuna.Smt.Step
import Tazuna.Semantics.Run

/-! How far a step gets: admitted, decided, its finish reached, accepted. Each stage requires the one before. -/

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

section
open TermTable

def instHoldT {t : TermTable} (checks : InstanceChecks)
    (hv : AllIn InstanceCheck.Valid t checks.slots) : Build t (TmIn · .bool) :=
  G.allMap checks.slots fun hle c hc =>
    (G.not ⟨c.occupied.id, (hv c hc).occupied.le hle⟩).bind fun h1 n =>
    (RulesIn.all ⟨c.rules, fun p hp => ((hv c hc).rules p hp).le (by le_chain)⟩).bind fun h2 a =>
    G.or (n.lift h2) a

theorem PerMachine.mem_toList {β : Type} {d e : Ty} :
    {ms : List (MachineV T d e)} → (xs : PerMachine (fun _ => β) ms) → ∀ b ∈ xs.toList, ∃ p ∈ xs.toSigma, p.2 = b
  | _, .nil, _, h => by simp at h
  | _, .cons (m := m) x xs, b, h => by
    rcases List.mem_cons.1 h with he | h
    · exact ⟨⟨m, x⟩, by rw [PerMachine.toSigma_cons]; exact List.mem_cons_self, he.symm⟩
    · obtain ⟨p, hp, he⟩ := PerMachine.mem_toList xs b h
      exact ⟨p, by simp [hp], he⟩

/-- Whether no machine's instance checks are broken. -/
def ChecksIn.holdT {d e : Ty} {ms : List (MachineV T d e)} {t : TermTable} (cs : ChecksIn ms t) : Build t (TmIn · .bool) :=
  G.allMap cs.val.toList fun hle ic hic => instHoldT ic <| by
    obtain ⟨p, hp, rfl⟩ := PerMachine.mem_toList cs.val ic hic
    exact (cs.valid p hp).le hle

theorem instBroken_nil (X : TermTable) (M : SolverModel) (ic : InstanceChecks) :
    instBroken X M ic = [] ↔ ∀ c ∈ ic.slots, X.Holds M c.occupied → ∀ q ∈ c.rules, X.Holds M q.2 := by
  simp only [instBroken, List.flatMap_eq_nil_iff, List.mem_mergeSort, List.mem_filter, brokenIn_nil, and_imp, Holds]

theorem instHoldT_holds {t : TermTable} (ic : InstanceChecks)
    (hv : AllIn InstanceCheck.Valid t ic.slots) :
    (instHoldT ic hv).Keeps fun X h => ∀ M, (X.Holds M h.tm ↔ instBroken X M ic = []) := by
  unfold instHoldT
  refine (G.allMap_iff (fun (c : InstanceCheck ic.s) X M => X.Holds M c.occupied → ∀ q ∈ c.rules, X.Holds M q.2) _ _
    fun c hc _ hle => ?_).mono fun X _ h M => (h M).trans (instBroken_nil _ _ _).symm
  refine Build.Keeps.bind (G.not_holds _) fun h1 n hn => ?_
  refine Build.Keeps.bind (RulesIn.all_holds _) fun h2 a ha => ?_
  refine (G.or_holds _ _).mono fun X hX hr M => ?_
  have x2 := (G.or _ _).le.trans hX
  refine (hr M).trans ?_
  rw [TmIn.lift_tm, hn X (by le_chain) M, TmIn.tm_mk, ha X x2 M]
  simp only [Holds]
  exact Decidable.imp_iff_not_or.symm

theorem ChecksIn.holdT_holds {d e : Ty} {ms : List (MachineV T d e)} {t : TermTable} (cs : ChecksIn ms t) :
    cs.holdT.Keeps fun X h => ∀ M, (X.Holds M h.tm ↔ ∀ ic ∈ cs.val.toList, instBroken X M ic = []) :=
  G.allMap_iff (fun ic X M => instBroken X M ic = []) _ _ fun ic _ _ _ => instHoldT_holds ic _

theorem checksBroken_nil {X : TermTable} {M : SolverModel} {d e : Ty} : (ms : List (MachineV T d e)) →
    (checks : PerMachine (fun _ => InstanceChecks) ms) →
    (checksBroken X M ms checks = [] ↔ ∀ cs ∈ checks.toList, instBroken X M cs = [])
  | [], .nil => by simp [checksBroken, PerMachine.toList]
  | _ :: ms, .cons cs rest => by
    simp only [checksBroken, List.append_eq_nil_iff, List.map_eq_nil_iff, PerMachine.toList, List.mem_cons,
      forall_eq_or_imp, checksBroken_nil ms rest]

theorem AdmitIn.admitted_keeps {t : TermTable} (a : AdmitIn t) :
    a.admitted.Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ a.val.Ok X M) := by
  unfold AdmitIn.admitted
  refine Build.Keeps.bind (RulesIn.all_holds _) fun h1 al hal => ?_
  refine (G.and_holds _ _).mono fun X hX hc M => ?_
  rw [hc M, TmIn.tm_mk, hal X ((G.and _ _).le.trans hX) M]; rfl

end

section
variable {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v}
open TermTable

/-- The cascade neither faults nor overflows, every invariant holds and no instance check is broken. -/
def FinishOut.Ok (X : TermTable) (M : SolverModel) (fo : FinishOut L v lf) : Prop :=
  ¬ (X.Holds M fo.settle.terms.fault ∨ X.Holds M fo.settle.over) ∧
    (∀ p ∈ fo.invariants, X.Holds M p.2) ∧ ∀ cs ∈ fo.checks.toList, instBroken X M cs = []

def FinishIn.ok {t : TermTable} (fo : FinishIn L v lf t) : Build t (TmIn · .bool) :=
  (SettleIn.faultT ⟨fo.val.settle, fo.valid.settle⟩).bind fun h1 ft =>
  (G.not ft).bind fun h2 nf =>
  (RulesIn.all ⟨fo.val.invariants, fun p hp => (fo.valid.invariants p hp).le (by le_chain)⟩).bind fun h3 iv =>
  (ChecksIn.holdT ⟨fo.val.checks, (fo.valid.le (by le_chain)).checks⟩).bind fun h4 ck =>
  (G.and (iv.lift h4) ck).bind fun h5 r =>
  G.and (nf.lift (by le_chain)) r

theorem FinishIn.ok_holds {t : TermTable} (fo : FinishIn L v lf t) :
    fo.ok.Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ fo.val.Ok X M) := by
  unfold FinishIn.ok
  refine Build.Keeps.bind (SettleIn.faultT_holds _) fun h1 ft hft => ?_
  refine Build.Keeps.bind (G.not_holds _) fun h2 nf hnf => ?_
  refine Build.Keeps.bind (RulesIn.all_holds _) fun h3 iv hiv => ?_
  refine Build.Keeps.bind (ChecksIn.holdT_holds _) fun h4 ck hck => ?_
  refine Build.Keeps.bind (G.and_holds _ _) fun h5 r hr => ?_
  refine (G.and_holds _ _).mono fun X hX hc M => ?_
  have x5 := (G.and _ _).le.trans hX
  rw [hc M, TmIn.lift_tm, hnf X (by le_chain) M, hft X (by le_chain) M, hr X x5 M, TmIn.lift_tm, hiv X (by le_chain) M,
    hck X (by le_chain) M]
  rfl

def StepOut.finish? {k : StepKind v} : StepOut L v lf k → Option (FinishOut L v lf)
  | .command o => some o.finish
  | .response o => some o.finish
  | .event o => some o
  | .clock o | .timer o => some o.finish
  | .query _ => none

/-- The rules a decided command must keep before its finish, under its name. -/
def StepOut.ensures? {k : StepKind v} : StepOut L v lf k → Option (String × List (String × Tm .bool))
  | .command o => some (o.name, o.decided.ensures)
  | .query _ | .response _ | .event _ | .clock _ | .timer _ => none

theorem StepOut.ensures?_valid {k : StepKind v} {o : StepOut L v lf k} {X : TermTable} (ho : o.Valid X) {c : String}
    {rules : List (String × Tm .bool)} (h : o.ensures? = some (c, rules)) : ∀ p ∈ rules, p.2.Valid X := by
  cases o with
  | command o => cases h; exact ho.decided.ensures
  | _ => cases h

theorem StepOut.finish?_valid {k : StepKind v} {o : StepOut L v lf k} {X : TermTable} (ho : o.Valid X)
    {fo : FinishOut L v lf} (h : o.finish? = some fo) : fo.Valid X := by
  cases o with
  | command o => cases h; exact ho.finish
  | query o => cases h
  | response o => cases h; exact ho.finish
  | event o => cases h; exact ho
  | clock o | timer o => cases h; exact ho.finish

variable (X : TermTable) (M : SolverModel) {k : StepKind v}

/-- The caller may send the command or query and its rules hold. No other step asks for admission. -/
def StepOut.Admitted (o : StepOut L v lf k) : Prop :=
  match o with
  | .command c => c.toAdmitOut.Ok X M
  | .query q => q.toAdmitOut.Ok X M
  | .response _ | .event _ | .clock _ | .timer _ => True

/-- The step is admitted and goes on to change the state: a command's decision is ok. A query only answers. A response,
an event, a clock's advance or a timer always counts as decided. -/
def StepOut.Decided (o : StepOut L v lf k) : Prop :=
  o.Admitted X M ∧ match o with
  | .command c => X.Holds M c.decided.ok
  | .query _ => False
  | .response _ | .event _ | .clock _ | .timer _ => True

/-- The step has decided and its finish runs: a command's ensures hold, a response meets its query's, a clock's
advance or timer is due. -/
def StepOut.Reached (o : StepOut L v lf k) : Prop :=
  o.Decided X M ∧ match o with
  | .command c => ∀ p ∈ c.decided.ensures, X.Holds M p.2
  | .response r => X.Holds M r.holds
  | .clock c | .timer c => X.Holds M c.timely ∧ X.Holds M c.found
  | .query _ | .event _ => True

/-- The finish runs and breaks nothing. -/
def StepOut.Accepted (o : StepOut L v lf k) : Prop :=
  ∃ fo, o.finish? = some fo ∧ o.Reached X M ∧ fo.Ok X M

variable {X M} {t : TermTable}

def StepOutIn.admittedT (o : StepOutIn L v lf k t) : Build t (TmIn · .bool) :=
  match o.val, o.valid with
  | .command c, h => AdmitIn.admitted ⟨c.toAdmitOut, h.admit⟩
  | .query q, h => AdmitIn.admitted ⟨q.toAdmitOut, h.admit⟩
  | .response _, _ | .event _, _ | .clock _, _ | .timer _, _ => G.lit true

theorem StepOutIn.admittedT_keeps (o : StepOutIn L v lf k t) :
    o.admittedT.Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ o.val.Admitted X M) := by
  obtain ⟨o, ho⟩ := o
  cases o with
  | command | query => exact AdmitIn.admitted_keeps _
  | _ => exact (G.lit_holds true).mono fun _ _ h M => iff_of_true ((h M).2 rfl) trivial

/-- `ad` is the term for `Admitted`. -/
def StepOutIn.decidedT (o : StepOutIn L v lf k t) (ad : TmIn t .bool) : Build t (TmIn · .bool) :=
  match o.val, o.valid with
  | .command c, h => G.and ad ⟨c.decided.ok.id, h.decided.ok⟩
  | .query _, _ => G.lit false
  | .response _, _ | .event _, _ | .clock _, _ | .timer _, _ => .pure ad

theorem StepOutIn.decidedT_keeps (o : StepOutIn L v lf k t) {ad : TmIn t .bool}
    (had : ∀ X, t.Le X → ∀ M, (X.Holds M ad.tm ↔ o.val.Admitted X M)) :
    (o.decidedT ad).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ o.val.Decided X M) := by
  obtain ⟨o, ho⟩ := o
  cases o with
  | command c =>
    exact (G.and_holds _ _).mono fun X hX h M => (h M).trans (and_congr (had X ((G.and _ _).le.trans hX) M) Iff.rfl)
  | query => exact (G.lit_holds false).mono fun X _ h M => (h M).trans (iff_of_false nofun fun h => h.2)
  | _ => exact fun X hX M => (had X hX M).trans (and_true _).symm.to_iff

/-- `de` is the term for `Decided`. -/
def StepOutIn.reachedT (o : StepOutIn L v lf k t) (de : TmIn t .bool) : Build t (TmIn · .bool) :=
  match o.val, o.valid with
  | .command c, h => (RulesIn.all ⟨c.decided.ensures, h.decided.ensures⟩).bind fun h1 en => G.and (de.lift h1) en
  | .response r, h => G.and de ⟨r.holds.id, h.holds⟩
  | .clock c, h | .timer c, h => (ClockIn.taken ⟨c, h⟩).bind fun h1 tk => G.and (de.lift h1) tk
  | .query _, _ | .event _, _ => .pure de

theorem StepOutIn.reachedT_keeps (o : StepOutIn L v lf k t) {de : TmIn t .bool}
    (hde : ∀ X, t.Le X → ∀ M, (X.Holds M de.tm ↔ o.val.Decided X M)) :
    (o.reachedT de).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ o.val.Reached X M) := by
  obtain ⟨o, ho⟩ := o
  cases o with
  | command c =>
    unfold StepOutIn.reachedT
    refine Build.Keeps.bind (RulesIn.all_holds _) fun h1 en hen => (G.and_holds _ _).mono fun X hX h M => ?_
    have x1 := (G.and _ _).le.trans hX
    exact (h M).trans (and_congr (hde X (h1.trans x1) M) (hen X x1 M))
  | response r =>
    exact (G.and_holds _ _).mono fun X hX h M => (h M).trans (and_congr (hde X ((G.and _ _).le.trans hX) M) Iff.rfl)
  | clock c | timer c =>
    unfold StepOutIn.reachedT
    refine Build.Keeps.bind (ClockIn.taken_holds _) fun h1 tk htk => (G.and_holds _ _).mono fun X hX h M => ?_
    have x1 := (G.and _ _).le.trans hX
    exact (h M).trans (and_congr (hde X (h1.trans x1) M) (htk X x1 M))
  | _ => exact fun X hX M => (hde X hX M).trans (and_true _).symm.to_iff

/-- `re` is the term for `Reached`. -/
def StepOutIn.acceptedT (o : StepOutIn L v lf k t) (re : TmIn t .bool) : Build t (TmIn · .bool) :=
  match h : o.val.finish? with
  | some fo => (FinishIn.ok ⟨fo, StepOut.finish?_valid o.valid h⟩).bind fun h1 c => G.and (re.lift h1) c
  | none => G.lit false

theorem StepOutIn.acceptedT_keeps (o : StepOutIn L v lf k t) {re : TmIn t .bool}
    (hre : ∀ X, t.Le X → ∀ M, (X.Holds M re.tm ↔ o.val.Reached X M)) :
    (o.acceptedT re).Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ o.val.Accepted X M) := by
  unfold StepOutIn.acceptedT
  split
  · rename_i fo hfo
    refine Build.Keeps.bind (FinishIn.ok_holds _) fun h1 c hc => ?_
    refine (G.and_holds _ _).mono fun X hX h M => ?_
    have x1 := (G.and _ _).le.trans hX
    rw [h M, TmIn.lift_tm, hre X (h1.trans x1) M, hc X x1 M]
    simp [StepOut.Accepted, hfo]
  · rename_i hfo
    exact (G.lit_holds false).mono fun X _ h M => by rw [h M]; simp [StepOut.Accepted, hfo]

/-- How far the step `o` gets, as terms that hold exactly where it gets there. -/
structure StepOut.Progress (o : StepOut L v lf k) (t : TermTable) where
  admitted : TmIn t .bool
  decided : TmIn t .bool
  reached : TmIn t .bool
  accepted : TmIn t .bool
  admitted_iff : ∀ X, t.Le X → ∀ M, (X.Holds M admitted.tm ↔ o.Admitted X M)
  decided_iff : ∀ X, t.Le X → ∀ M, (X.Holds M decided.tm ↔ o.Decided X M)
  reached_iff : ∀ X, t.Le X → ∀ M, (X.Holds M reached.tm ↔ o.Reached X M)
  accepted_iff : ∀ X, t.Le X → ∀ M, (X.Holds M accepted.tm ↔ o.Accepted X M)

def StepOut.Progress.lift {o : StepOut L v lf k} {t' : TermTable} (r : o.Progress t) (h : t.Le t') : o.Progress t' where
  admitted := r.admitted.lift h
  decided := r.decided.lift h
  reached := r.reached.lift h
  accepted := r.accepted.lift h
  admitted_iff X hX := r.admitted_iff X (h.trans hX)
  decided_iff X hX := r.decided_iff X (h.trans hX)
  reached_iff X hX := r.reached_iff X (h.trans hX)
  accepted_iff X hX := r.accepted_iff X (h.trans hX)

def StepOutIn.progress (o : StepOutIn L v lf k t) : Build t (o.val.Progress ·) :=
  o.admittedT.bindSat (P := fun {u} (a : TmIn u .bool) => ∀ X, u.Le X → ∀ M, (X.Holds M a.tm ↔ o.val.Admitted X M))
    o.admittedT_keeps fun h1 ad had =>
  (StepOutIn.decidedT (o.lift h1) ad).bindSat
    (P := fun {u} (a : TmIn u .bool) => ∀ X, u.Le X → ∀ M, (X.Holds M a.tm ↔ o.val.Decided X M))
    (StepOutIn.decidedT_keeps _ had) fun h2 de hde =>
  (StepOutIn.reachedT (o.lift (h1.trans h2)) de).bindSat
    (P := fun {u} (a : TmIn u .bool) => ∀ X, u.Le X → ∀ M, (X.Holds M a.tm ↔ o.val.Reached X M))
    (StepOutIn.reachedT_keeps _ hde) fun h3 re hre =>
  (StepOutIn.acceptedT (o.lift ((h1.trans h2).trans h3)) re).bindSat
    (P := fun {u} (a : TmIn u .bool) => ∀ X, u.Le X → ∀ M, (X.Holds M a.tm ↔ o.val.Accepted X M))
    (StepOutIn.acceptedT_keeps _ hre) fun h4 ac hac =>
  .pure ⟨ad.lift (h2.trans (h3.trans h4)), de.lift (h3.trans h4), re.lift h4, ac,
    fun X hX => had X (h2.trans (h3.trans (h4.trans hX))), fun X hX => hde X (h3.trans (h4.trans hX)),
    fun X hX => hre X (h4.trans hX), hac⟩

variable (L v lf) in
/-- A step's terms with how far it gets. -/
structure ProgressIn (k : StepKind v) (t : TermTable) extends toOut : StepOutIn L v lf k t where
  progress : val.Progress t

def ProgressIn.lift {t' : TermTable} (o : ProgressIn L v lf k t) (h : t.Le t') : ProgressIn L v lf k t' :=
  ⟨o.toOut.lift h, o.progress.lift h⟩

/-- The step halts with an answer: a command's rejection or a query's result. -/
def ProgressIn.answers (o : ProgressIn L v lf k t) : Build t (TmIn · .bool) :=
  (G.not o.progress.decided).bind fun h nd => G.and (o.progress.admitted.lift h) nd

theorem ProgressIn.answers_keeps (o : ProgressIn L v lf k t) :
    o.answers.Keeps fun X c => ∀ M, (X.Holds M c.tm ↔ o.val.Admitted X M ∧ ¬ o.val.Decided X M) := by
  refine Build.Keeps.bind (G.not_holds _) fun h nd hnd => (G.and_holds _ _).mono fun X hX hc M => ?_
  have x1 := (G.and _ _).le.trans hX
  rw [hc M, TmIn.lift_tm, o.progress.admitted_iff X (h.trans x1) M, hnd X x1 M, o.progress.decided_iff X (h.trans x1) M]

end

section
variable {X : TermTable} {M : SolverModel} {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v}
open TermTable

/-- The time the step of `x` from `now` ends at: a clock input's advance moves it. -/
def _root_.Tazuna.Ir.Input.nowAfter (now : Int) : Input v → Int
  | .clock advance => now + advance
  | _ => now

def SymInput.nowAfter {n : Nat} {t : TermTable} (now : TmIn t .int) : SymInput lf n → Build t (TmIn · .int)
  | ⟨⟨.clock, _⟩, b⟩ => (G.var _ b).bind fun h w => G.add (now.lift h) w
  | _ => .pure now

theorem SymInput.nowAfter_keeps {n : Nat} (hc : v.caller.isStructureFree T = true) {t : TermTable}
    (now : TmIn t .int) (inp : SymInput lf n) :
    (inp.nowAfter now).Keeps fun X r => ∀ M (n0 : Int) x, X.den M now.id = .int n0 →
      inp.decode M L hc = some x → X.den M r.id = .int (x.nowAfter n0) := by
  unfold SymInput.nowAfter
  obtain ⟨⟨kd, slot⟩, b⟩ := inp
  cases kd with
  | clock =>
    refine Build.Keeps.bind (G.var_keeps _ b) fun h1 w hw => (G.add_keeps _ _).mono ?_
    intro X hX hr M n0 x hn hx
    obtain ⟨k, rfl, hk⟩ := decode_clock hx
    rw [hr M, TmIn.lift_id, hn, hw X ((Build.le _).trans hX) M, hk]
    rfl
  | timer j => exact fun X _ M n0 x hn hx => by obtain ⟨_, rfl, -⟩ := decode_timer hx; exact hn
  | command i => exact fun X _ M n0 x hn hx => by obtain ⟨_, _, rfl, -⟩ := decode_command hx; exact hn
  | query i => exact fun X _ M n0 x hn hx => by obtain ⟨_, _, rfl, -⟩ := decode_query hx; exact hn
  | event i => exact fun X _ M n0 x hn hx => by obtain ⟨_, rfl, -⟩ := decode_event hx; exact hn
  | response k => exact fun X _ M n0 x hn hx => by obtain ⟨-, _, _, rfl, -⟩ := decode_response hx; exact hn

/-- A finish either breaks something, and the step faults, or ends the step in its accepted state. -/
theorem Finished.ends {fo : FinishOut L v lf} {s0 : State v} {a : Step.Acc v} {r : Stepped v}
    (hf : Finished X M L lf fo s0 a r) :
    (fo.Ok X M ∧ ∃ e, Ended X M L lf fo a r e) ∨ (¬ fo.Ok X M ∧ ∃ f, r = ⟨s0, .halted (.fault f), [], []⟩) := by
  obtain ⟨hF, hm⟩ := hf
  have hok : fo.Ok X M ↔ (fo.settle.fault? X M).isSome = false ∧ brokenIn X M fo.invariants = [] ∧
      checksBroken X M v.machines fo.checks = [] := by
    rw [FinishOut.Ok, brokenIn_nil, checksBroken_nil, ← hF]
    simp [TermTable.Holds]
  rw [hok]
  split at hm
  · rename_i f hfo; exact .inr ⟨(fun h => by simp [hfo] at h), _, hm⟩
  · rename_i hfo
    split at hm
    · rename_i hl; exact .inr ⟨(fun h => by rw [h.2.1, h.2.2] at hl; cases hl), _, hm⟩
    · rename_i hl
      exact .inl ⟨⟨by rw [hfo]; rfl, by simpa only [List.append_eq_nil_iff, List.map_eq_nil_iff] using hl⟩, hm⟩

/-- What the step answers where it goes no further (`ProgressIn.answers`), and the halt that carries it. -/
def StepOut.answer? : {k : StepKind v} → StepOut L v lf k → Option ((t : Ty) × Tm (L.sort t) × (WireVal T → Halt T))
  | _, .command (i := i) o => some ⟨(v.commands.get i).rejection, o.decided.rejection, .rejected⟩
  | _, .query (i := i) o => some ⟨(v.queries.get i).result, o.result, .resolved⟩
  | _, .response _ | _, .event _ | _, .clock _ | _, .timer _ => none

section
variable {k : StepKind v} {o : StepOut L v lf k} {t : Ty} {a : Tm (L.sort t)} {halt : WireVal T → Halt T}

theorem StepOut.answer?_valid (ho : o.Valid X) (h : o.answer? = some ⟨t, a, halt⟩) : a.Valid X := by
  cases o with
  | command o => cases h; exact ho.decided.rejection
  | query o => cases h; exact ho.result
  | _ => cases h

theorem StepOut.answer?_halt (h : o.answer? = some ⟨t, a, halt⟩) :
    halt = if o.finish?.isSome then .rejected else .resolved := by
  cases o <;> cases h <;> rfl

end

/-- Why the step is refused, where it is. -/
noncomputable def StepOut.invalid? (X : TermTable) (M : SolverModel) {k : StepKind v} :
    StepOut L v lf k → Option Inadmissible
  | .command c => c.toAdmitOut.invalid X M
  | .query q => q.toAdmitOut.invalid X M
  | .response _ | .event _ | .clock _ | .timer _ => none

theorem StepOut.not_decided {k : StepKind v} {o : StepOut L v lf k} (h : o.finish? = none) : ¬ o.Decided X M := by
  cases o with
  | query o => exact fun hd => hd.2
  | _ => cases h

/-- Where the step `r` of `x` from `s` with terms `out` ends, by how far it gets. -/
inductive StepOut.Ends (X : TermTable) (M : SolverModel) (s : State v) (x : Input v) {k : StepKind v}
    (out : StepOut L v lf k) (r : Stepped v) : Prop
  | refused (hn : ¬ out.Admitted X M) (state : r.state = s) {w : Inadmissible}
      (outcome : r.outcome = .halted (.invalid w)) (invalid : out.invalid? X M = some w)
  | answered (h : out.Admitted X M) (hn : ¬ out.Decided X M) {t : Ty} {a : Tm (L.sort t)} {halt : WireVal T → Halt T}
      {y : t.den0 T} (state : r.state = Step.haltState s (halt ⟨t, y⟩)) (outcome : r.outcome = .halted (halt ⟨t, y⟩))
      (answer : out.answer? = some ⟨t, a, halt⟩) (hf : t.isStructureFree T = true)
      (rel : RelV (T := T) L t (Ty.up _ hf y) (X.den M a.id))
  | stopped (h : out.Decided X M) (hn : ¬ out.Reached X M) (state : r.state = s) (taken : r.outcome.taken = false)
      (fault : ∀ f, r.outcome = .halted (.fault f) →
        ∃ c rules, out.ensures? = some (c, rules) ∧ f = .ensures c (brokenIn X M rules))
  | finished (h : out.Reached X M) {fo : FinishOut L v lf} (finish : out.finish? = some fo) {s0 : State v}
      {a : Step.Acc v} (data : s0.data = s.data) (now : s0.now = s.now) (time : a.state.now = x.nowAfter s.now)
      (events : a.events = []) (out : a.out = []) (rel : Finished X M L lf fo s0 a r)

theorem StepOut.ends {n : Nat} {hc : v.caller.isStructureFree T = true} {inp : SymInput lf n}
    {out : StepOut L v lf inp.kind} {s : State v} {x : Input v} {r : Stepped v} (hx : inp.decode M L hc = some x)
    (hrel : out.Rel X M L lf s x r) : out.Ends X M s x r := by
  obtain ⟨⟨kd, slot⟩, b⟩ := inp
  cases kd with
  | command i =>
    obtain ⟨caller, payload, rfl, -, -⟩ := decode_command hx
    cases out with
    | command o =>
      obtain ⟨hname, hrel⟩ := hrel
      split at hrel
      · rename_i hcall
        split at hrel
        · rename_i hr
          subst hrel
          exact .refused (fun h => by rw [(brokenIn_nil X M _).2 h.2] at hr; cases hr) rfl rfl
            (by simp only [StepOut.invalid?, AdmitOut.invalid, hcall, hr, ite_true])
        · rename_i hr
          have had : StepOut.Admitted X M (.command o : StepOut L v lf (.command i)) :=
            ⟨hcall, (brokenIn_nil X M _).1 hr⟩
          split at hrel
          · rename_i hok
            split at hrel
            · rename_i he
              subst hrel
              exact .stopped ⟨had, hok⟩ (fun h => by rw [(brokenIn_nil X M _).2 h.2] at he; cases he) rfl rfl
                fun f h => ⟨_, _, rfl, by cases h; rw [he, hname]⟩
            · rename_i he
              exact .finished ⟨⟨had, hok⟩, (brokenIn_nil X M _).1 he⟩ rfl rfl rfl rfl rfl rfl hrel
          · rename_i hok
            obtain ⟨hs, j, hj, hrej⟩ := hrel
            exact .answered (halt := .rejected) had (fun h => hok h.2) hs hj rfl _ hrej
      · rename_i hcall
        subst hrel
        exact .refused (fun h => hcall h.1) rfl rfl
          (by simp only [StepOut.invalid?, AdmitOut.invalid, ite_eq_right hcall])
  | query i =>
    obtain ⟨caller, payload, rfl, -, -⟩ := decode_query hx
    cases out with
    | query o =>
      obtain ⟨hs, hq⟩ := hrel
      generalize ho : r.outcome = oc at hq
      match oc, hq with
      | .halted (.invalid w), hq =>
        exact .refused (fun h => by cases ((AdmitOut.invalid_none _).2 h).symm.trans hq) hs ho hq
      | .halted (.resolved ⟨t, y⟩), ⟨hinv, ht, hy⟩ =>
        subst ht
        exact .answered (halt := .resolved) ((AdmitOut.invalid_none _).1 hinv) (fun h => h.2) hs ho rfl _ hy
  | response k =>
    obtain ⟨-, to, value, rfl, -, -⟩ := decode_response hx
    cases out with
    | response o =>
      simp only [StepOut.Rel, ResponseOut.Rel] at hrel
      split at hrel
      · rename_i hr; exact .finished ⟨⟨trivial, trivial⟩, hr⟩ rfl rfl rfl rfl rfl rfl hrel
      · rename_i hr; subst hrel; exact .stopped ⟨trivial, trivial⟩ (fun h => hr h.2) rfl rfl nofun
  | event i =>
    obtain ⟨value, rfl, -⟩ := decode_event hx
    cases out with
    | event o => exact .finished ⟨⟨trivial, trivial⟩, trivial⟩ rfl rfl rfl rfl rfl rfl hrel.2
  | clock =>
    obtain ⟨_, rfl, -⟩ := decode_clock hx
    cases out with
    | clock o =>
      simp only [StepOut.Rel, ClockOut.Rel] at hrel
      split at hrel
      · rename_i hti
        split at hrel
        · rename_i hfd; exact .finished ⟨⟨trivial, trivial⟩, hti, hfd⟩ rfl rfl rfl rfl rfl rfl hrel
        · rename_i hfd; subst hrel; exact .stopped ⟨trivial, trivial⟩ (fun h => hfd h.2.2) rfl rfl nofun
      · rename_i hti; subst hrel; exact .stopped ⟨trivial, trivial⟩ (fun h => hti h.2.1) rfl rfl nofun
  | timer j =>
    obtain ⟨_, rfl, -⟩ := decode_timer hx
    cases out with
    | timer o =>
      simp only [StepOut.Rel, ClockOut.Rel] at hrel
      split at hrel
      · rename_i hti
        split at hrel
        · rename_i hfd; exact .finished ⟨⟨trivial, trivial⟩, hti, hfd⟩ rfl rfl rfl rfl rfl rfl hrel
        · rename_i hfd; subst hrel; exact .stopped ⟨trivial, trivial⟩ (fun h => hfd h.2.2) rfl rfl nofun
      · rename_i hti; subst hrel; exact .stopped ⟨trivial, trivial⟩ (fun h => hti h.2.1) rfl rfl nofun

end

end Tazuna.Smt
