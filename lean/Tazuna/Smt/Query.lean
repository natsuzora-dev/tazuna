import Tazuna.Smt.Admit

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure QueryCode (L : Layout) {d : Ty} {s : Side} (q : QueryEntry T d s) where
  validates : RulesCode L q.payload
  resolve : HandlerDef L [s.queryContext d q.payload] q.result

structure QueryStructureFree {d : Ty} {s : Side} (q : QueryEntry T d s) : Prop where
  data : d.isStructureFree T = true
  payload : q.payload.isStructureFree T = true
  result : q.result.isStructureFree T = true
  context : (s.queryContext d q.payload).isStructureFree T = true

theorem _root_.Tazuna.Ir.QueryEntry.structureFree {d : Ty} {s : Side} (q : QueryEntry T d s) : QueryStructureFree q := by
  have h := q.resolve.ht
  cases s <;>
  simp only [Side.queryContext, Ty.queryContext, Ty.ownQueryContext] at h <;>
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp_all [Side.queryContext, Ty.queryContext, Ty.ownQueryContext]

theorem _root_.Tazuna.Ir.QueryEntry.caller_isStructureFree {d c : Ty} (q : QueryV T d c) : c.isStructureFree T = true := by
  have h := q.structureFree.context
  simp_all [Side.queryContext, Ty.queryContext]

section
variable {d : Ty} {s : Side} {q : QueryEntry T d s} (hd : QueryStructureFree q)
include hd

theorem QueryStructureFree.contextArgs : (Ty.tuple [s.queryContext d q.payload]).isStructureFree T = true := by
  simp [hd.context]

end

def QueryCode.of (L : Layout) {d : Ty} {s : Side} (q : QueryEntry T d s)
    (hq : q.payload.termCoded = true ∧ q.result.termCoded = true) : EncM (QueryCode L q × Tm .bool) := do
  let (a, c1) ← RuleV.codes L hq.1 q.validates
  let x ← q.resolve.define L (by cases s <;> rfl) hq.2
  pure (⟨a, x⟩, ← B.andT c1 x.fits)

/-- What a query's definitions built in `X` mean: its rules', and its resolution's for its closure. -/
def QueryCode.Ok (X : TermTable) {L : Layout} {d : Ty} {s : Side} {q : QueryEntry T d s} (qc : QueryCode L q) : Prop :=
  RulesCode.Ok X q.validates qc.validates ∧ qc.resolve.Ok X q.resolve.toClosure

theorem QueryCode.Ok.le {X X' : TermTable} {L : Layout} {d : Ty} {s : Side} {q : QueryEntry T d s}
    {qc : QueryCode L q} (h : qc.Ok X) (hle : X.Le X') : qc.Ok X' :=
  ⟨h.1.le hle, h.2.le hle⟩

/-- A query's definitions: what `QueryCode.Ok` says, and a condition exact for the fittings of its rules and its
resolution. -/
theorem QueryCode.of_made {L : Layout} {d : Ty} {s : Side} (q : QueryEntry T d s) (hq) (st : Interning) :
    MadeOk st ((QueryCode.of L q hq).run st) fun X a => a.1.Ok X ∧ a.2.Valid X ∧
      ∀ M, (X.Holds M a.2 ↔ RuleV.fits L.count q.validates ∧ (q.resolve.fits L.count).1) := by
  simp only [QueryCode.of]
  refine MadeOk.bind (RuleV.codes_made hq.1 q.validates st) fun ac st1 h1 hac => ?_
  refine MadeOk.bind (q.resolve.toClosure.define_made _ hq.2 st1) fun x st2 h2 hx => ?_
  obtain ⟨a, c1⟩ := ac
  refine MadeOk.bind (MadeOk.ofB (B.andT_holds ((hac _ h2).2.1) (hx _ (TermTable.Le.refl _)).1.2.1))
    fun c st3 h3 hc => MadeOk.pure fun X hX => ?_
  have l2 := h3.trans hX
  refine ⟨⟨(hac X (h2.trans l2)).1, hx X l2⟩, (hc X hX).1, fun M => ?_⟩
  rw [(hc X hX).2 M, (hac X (h2.trans l2)).2.2 M, ((hx X l2).2 M).1]

structure QueryEnv (L : Layout) {d c : Ty} (q : QueryV T d c) where
  code : QueryCode L q
  callers : List (Tm (L.sort c))

def QueryEnv.of (L : Layout) {d c : Ty} (q : QueryV T d c) (hq : q.payload.termCoded = true ∧ q.result.termCoded = true) :
    EncM (QueryEnv L q × Tm .bool) := do
  let (qc, cq) ← QueryCode.of L q hq
  let ks ← ((← needB (.unencodable (.slots c)) (callerTerms (T := T) L q.caller_isStructureFree q.callers)) : B _)
  pure (⟨qc, ks⟩, cq)

/-- What a query's once-built values mean in `X`: its definitions', and its callers' terms each built there and
related to its caller. -/
def QueryEnv.Ok (X : TermTable) {L : Layout} {d c : Ty} {q : QueryV T d c} (qe : QueryEnv L q) : Prop :=
  qe.code.Ok X ∧ (∀ k ∈ qe.callers, k.Valid X) ∧
    ∀ M, Forall2 (fun x k => RelV (T := T) L c (Ty.up c q.caller_isStructureFree x) (X.den M k.id)) q.callers qe.callers

theorem QueryEnv.Ok.le {X X' : TermTable} {L : Layout} {d c : Ty} {q : QueryV T d c} {qe : QueryEnv L q}
    (h : qe.Ok X) (hle : X.Le X') : qe.Ok X' :=
  ⟨h.1.le hle, fun k hk => (h.2.1 k hk).le hle, fun M => forall2_imp_mem (fun _ _ _ hk hr => by
    rw [TermTable.den_le hle M (h.2.1 _ hk).1]; exact hr) (h.2.2 M)⟩

theorem QueryEnv.of_made {L : Layout} {d c : Ty} (q : QueryV T d c) (hq) (st : Interning) :
    MadeOk st ((QueryEnv.of L q hq).run st) fun X a => a.1.Ok X ∧ a.2.Valid X ∧
      ∀ M, (X.Holds M a.2 ↔ RuleV.fits L.count q.validates ∧ (q.resolve.fits L.count).1) := by
  simp only [QueryEnv.of]
  refine MadeOk.bind (QueryCode.of_made q hq st) fun qcc st1 h1 hqc => ?_
  obtain ⟨qc, cq⟩ := qcc
  refine MadeOk.bind (MadeOk.needB (P := fun _ b => callerTerms (T := T) L q.caller_isStructureFree q.callers = some b)
    fun b hb _ _ => hb) fun bks st2 h2 hb => ?_
  refine MadeOk.bind (MadeOk.ofB (callerTerms_made q.caller_isStructureFree (hb _ (TermTable.Le.refl _))))
    fun ks st3 h3 hks => MadeOk.pure fun X hX => ?_
  have hq1 := hqc X (h2.trans (h3.trans hX))
  exact ⟨⟨hq1.1, (hks X hX).1, (hks X hX).2⟩, hq1.2.1, hq1.2.2⟩

structure QueryOut (L : Layout) (out : Ty) extends AdmitOut where
  result : Tm (L.sort out)

section
variable (L : Layout)

def encodeQuery {c : Ty} {v : ServiceV T} (eq : EqT (L.sort c)) (q : QueryV T v.data c)
    (C : Found L (Ty.queryContext v.data c q.payload)) (hq : q.payload.termCoded = true ∧ q.result.termCoded = true)
    (qe : QueryEnv L q) (S : SymState L v) (caller : Tm (L.sort c)) (payload : Tm (L.sort q.payload)) :
    B (QueryOut L q.result × Tm .bool) := do
  let (a, c1) ← encodeAdmit (c := c) L hq.1 eq qe.code.validates qe.callers caller payload
  let (o, c2) ← qe.code.resolve.callOpen (← encodeQueryContext L C S.data S.now caller payload, ())
  pure (⟨a, Code.sorted q.result o hq.2⟩, ← a.gate c1 c2)

end

def QueryOut.Rel (X : TermTable) (M : SolverModel) (L : Layout) {result : Ty} (hout : result.isStructureFree T = true) {out : Ty} (o : QueryOut L out) : Outcome T → Prop
  | .halted (.invalid w) => o.invalid X M = some w
  | .halted (.resolved ⟨t, y⟩) =>
    o.invalid X M = none ∧ ∃ h : t = result, RelV (T := T) L result (Ty.up _ hout (h ▸ y)) (X.den M o.result.id)
  | _ => False

section
variable {M : SolverModel} {L : Layout}

def queryFits (S : Ty → Nat) {v : ServiceV T} (s : State v) (q : QueryV T v.data v.caller) (caller : v.caller.den0 T)
    (payload : q.payload.den0 T) : Prop :=
  q.callers.1.any ((Ty.semWith Dsl.base T v.caller).2 caller) = true →
    RuleV.appFits S q.validates payload ∧
      (Step.broken (rulesAt q.validates payload) = [] →
        q.resolve.appFits S (Step.queryContext s s.data caller payload, ()))

/-- A query's step: its condition is exact for `queryFits`, and where it holds the query keeps the state and its
output is related to the query's outcome. -/
theorem encodeQuery_made {v : ServiceV T} [Runnable v] (i : Fin v.queries.length) {hq}
    {qe : QueryEnv L (v.queries.get i)} {X0 : TermTable} (hqe : qe.Ok X0)
    {eq : EqT (L.sort v.caller)} (heq : ∀ M, EqOk T M L X0 v.caller eq)
    {C : Found L (Ty.queryContext v.data v.caller (v.queries.get i).payload)} {lf : LayoutFacts v} {S : SymState L v}
    {st : Interning} (hX : X0.Le st.tab) (hS : S.Valid st.tab) {sc : Tm (L.sort v.caller)}
    {si : Tm (L.sort (v.queries.get i).payload)} (hsc : sc.Valid st.tab) (hsi : si.Valid st.tab) :
    Made st (encodeQuery L eq (v.queries.get i) C hq qe S sc si st) fun X oc =>
      oc.1.callerOk.Valid X ∧ (∀ p ∈ oc.1.rules, p.2.Valid X) ∧ oc.1.result.Valid X ∧ oc.2.Valid X ∧
      ∀ M, RuleV.fits L.count (v.queries.get i).validates ∧ ((v.queries.get i).resolve.fits L.count).1 →
      ∀ (s : State v) caller payload, StateRel X M L lf S s →
        RelV (T := T) L v.caller (Ty.up _ (v.queries.get i).caller_isStructureFree caller) (X.den M sc.id) →
        RelV (T := T) L _ (Ty.up _ ((v.queries.get i).structureFree).payload payload) (X.den M si.id) →
        (X.Holds M oc.2 ↔ queryFits L.count s (v.queries.get i) caller payload) ∧
        (X.Holds M oc.2 → (step v s (.query i caller payload)).state = s ∧
          oc.1.Rel X M L ((v.queries.get i).structureFree).result (step v s (.query i caller payload)).outcome) := by
  have hsf := (v.queries.get i).structureFree
  have hcf := (v.queries.get i).caller_isStructureFree
  simp only [encodeQuery]
  refine Made.bind' (encodeAdmit_made hsf.payload hcf heq hqe.1.1 hqe.2.1 hqe.2.2 hX hsc hsi)
    fun ac st1 h1 hac => ?_
  obtain ⟨a, c1⟩ := ac
  have hv1 : st1.tab.AllValid [⟨_, S.data⟩, ⟨_, sc⟩, ⟨_, si⟩, ⟨_, S.now⟩] := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hS.1.le h1
    · exact hsc.le h1
    · exact hsi.le h1
    · exact hS.2.1.le h1
  refine Made.bind' (encodeQueryContext_made hsf.data hsf.payload hcf hsf.context C hv1) fun cx st2 h2 hcx => ?_
  have hcall := HandlerDef.callOpen_exact hqe.1.2 (hX.trans (h1.trans h2)) (cs := (cx, ()))
    ⟨(hcx _ (TermTable.Le.refl _)).1, trivial⟩
  refine Made.bind' hcall fun oc st3 h3 hoc => ?_
  obtain ⟨o, c2⟩ := oc
  have ha3 := hac _ (h2.trans h3)
  have hg := AdmitOut.gate_made ha3.1 ha3.2.1 ha3.2.2.1 (hoc _ (TermTable.Le.refl _)).2.1
  refine Made.bind' hg fun g st4 h4 hg' => Made.pure' fun X hX' => ?_
  have l3 := h4.trans hX'
  have l2 := h3.trans l3
  have l1 := h2.trans l2
  have haX := hac X l1
  have hoX := hoc X l3
  refine ⟨haX.1, haX.2.1, ((hoX.1).sorted (Code.sorted?_eq (h := hq.2))), (hg' X hX').1,
    fun M hfit s caller payload hR hcal hpay => ?_⟩
  have hok := haX.2.2.2.1 M caller hcal
  have hrules := haX.2.2.2.2 M hfit.1 payload hpay
  have hd2 : RelV (T := T) L v.data (Ty.up _ hsf.data s.data) (st2.tab.den M S.data.id) := by
    rw [← TermTable.den_le l2 M (hS.1.le (h1.trans h2)).1]; exact hR.data
  have hn2 : st2.tab.den M S.now.id = .int s.now := by
    rw [← TermTable.den_le l2 M (hS.2.1.le (h1.trans h2)).1]; exact hR.now
  have hc2 : RelV (T := T) L v.caller (Ty.up _ hcf caller) (st2.tab.den M sc.id) := by
    rw [← TermTable.den_le l2 M (hsc.le (h1.trans h2)).1]; exact hcal
  have hp2 : RelV (T := T) L _ (Ty.up _ hsf.payload payload) (st2.tab.den M si.id) := by
    rw [← TermTable.den_le l2 M (hsi.le (h1.trans h2)).1]; exact hpay
  have hctx := (hcx _ (TermTable.Le.refl _)).2 M s caller payload hd2 hn2 hc2 hp2
  have hres := hoX.2.2 M (((hqe.1.2.2 M).1).2 hfit.2) _ (rels1 hsf.context hsf.contextArgs hctx)
  have hgate := (hg' X hX').2 M
  have hokH : X.Holds M a.callerOk ↔
      (v.queries.get i).callers.1.any ((Ty.semWith Dsl.base T v.caller).2 caller) = true := by
    simp [TermTable.Holds, hok, Val.toBool]
  have e2 : X.Holds M c2 ↔ (v.queries.get i).resolve.appFits L.count (Step.queryContext s s.data caller payload, ()) :=
    hres.1
  refine ⟨?_, fun hgH => ?_⟩
  · rw [hgate, hokH]
    unfold queryFits
    refine forall_congr' fun hin => ⟨fun ⟨hc1, hc2⟩ => ⟨(hrules.1).1 hc1, fun hb => e2.1 (hc2 ?_)⟩,
      fun ⟨p1, p2⟩ => ⟨(hrules.1).2 p1, fun hb => e2.2 (p2 ?_)⟩⟩
    · rw [hrules.2 hc1]; exact hb
    · rw [← hrules.2 ((hrules.1).2 p1)]; exact hb
  refine ⟨by obtain ⟨_, -, hs⟩ := Step.query_done s i caller payload; rw [hs], ?_⟩
  have hgH' := (hgate.1 hgH)
  by_cases hin : (v.queries.get i).callers.1.any ((Ty.semWith Dsl.base T v.caller).2 caller) = true
  · obtain ⟨hc1, hc2⟩ := hgH' (hokH.2 hin)
    have hbroken := hrules.2 hc1
    simp only [step, Step.begin, Step.execQuery, Step.admit, Ty.eqWith_eq, hin, ite_true]
    cases hb : Step.broken (rulesAt (v.queries.get i).validates payload) with
    | cons n ns =>
      simp only [QueryOut.Rel, AdmitOut.invalid, hok, hin, Val.toBool, ite_true, hbroken, hb,
        Step.Begun.finish_done, Step.haltState]
    | nil =>
      rw [hb] at hbroken
      have hr := (hres.2 (hc2 hbroken))
      have e : (v.queries.get i).resolve.eval (Ty.up _ hsf.contextArgs (Step.queryContext s s.data caller payload, ())) =
          Ty.up _ hsf.result ((v.queries.get i).resolve.fn (Step.queryContext s s.data caller payload, ())) := by
        have e0 : (v.queries.get i).resolve.eval =
            Ty.up _ (v.queries.get i).resolve.ht (v.queries.get i).resolve.fn := by
          unfold Fun.fn; rw [Ty.up_down]
        rw [e0]; exact Ty.up_fn _ _ _ hsf.contextArgs hsf.result _ _
      erw [e] at hr
      simp only [QueryOut.Rel, AdmitOut.invalid, hok, hin, Val.toBool, ite_true, hbroken, Step.Begun.finish_done,
        Step.haltState]
      exact ⟨trivial, trivial, ((rel_sorted _).1 hr).2⟩
  · have hin' : (v.queries.get i).callers.1.any ((Ty.semWith Dsl.base T v.caller).2 caller) = false := by
      simpa using hin
    simp only [step, Step.begin, Step.execQuery, Step.admit, Ty.eqWith_eq, hin', Bool.false_eq_true, ite_false]
    simp only [QueryOut.Rel, AdmitOut.invalid, hok, hin', Val.toBool]
    rfl

end

end Tazuna.Smt
