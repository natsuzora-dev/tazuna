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

theorem QueryStructureFree.resolve : (Ty.fn [s.queryContext d q.payload] q.result).isStructureFree T = true := by
  simp [hd.context, hd.result]
theorem QueryStructureFree.contextArgs : (Ty.tuple [s.queryContext d q.payload]).isStructureFree T = true := by
  simp [hd.context]

end

structure QueryCode.Rel (M : SolverModel) (L : Layout) {d : Ty} {s : Side} {q : QueryEntry T d s} (qc : QueryCode L q) :
    Prop where
  validates : RulesCode.Rel M L q.validates qc.validates
  resolve : Smt.Rel (T := T) M L _ (Ty.up _ q.structureFree.resolve q.resolve.fn) qc.resolve.code

def QueryCode.of (L : Layout) {d : Ty} {s : Side} (q : QueryEntry T d s)
    (hq : q.payload.termCoded = true ∧ q.result.termCoded = true) : Except EncodeGaps (QueryCode L q × Term .bool) := do
  let (a, c1) ← RuleV.codes L hq.1 q.validates
  let x ← q.resolve.define L (by cases s <;> rfl) hq.2
  pure (⟨a, x⟩, andT c1 x.fits)

theorem QueryCode.rel_of {M : SolverModel} {L : Layout} {d : Ty} {s : Side} {q : QueryEntry T d s} {hq} {qc : QueryCode L q}
    {cq : Term .bool} (h : QueryCode.of L q hq = .ok (qc, cq)) (hc : Holds M cq) : qc.Rel M L := by
  obtain ⟨⟨a, c1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨x, h2, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  have hc := (holds_andT _ _).1 hc
  exact ⟨RuleV.codes_rel h1 hc.1, q.resolve.code_fn h2 hc.2⟩

theorem queryCode_exact {M : SolverModel} {L : Layout} {d : Ty} {s : Side} {q : QueryEntry T d s} {hq} {qc : QueryCode L q}
    {cq : Term .bool} (h : QueryCode.of L q hq = .ok (qc, cq)) :
    Holds M cq ↔ RuleV.fits L.count q.validates ∧ (q.resolve.fits L.count).1 := by
  obtain ⟨⟨a, c1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨x, h2, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  rw [holds_andT, RuleV.codes_exact h1, (q.resolve.code_exact (M := M) h2).1]

structure QueryEnv (L : Layout) {d c : Ty} (q : QueryV T d c) where
  code : QueryCode L q
  callers : List (Term (L.sort c))

def QueryEnv.of (L : Layout) {d c : Ty} (q : QueryV T d c) (hq : q.payload.termCoded = true ∧ q.result.termCoded = true) :
    Except EncodeGaps (QueryEnv L q × Term .bool) := do
  let (qc, cq) ← QueryCode.of L q hq
  let ks ← need (.unencodable (.slots c)) (callerTerms (T := T) L q.caller_isStructureFree q.callers)
  pure (⟨qc, ks⟩, cq)

theorem QueryEnv.of_ok {L : Layout} {d c : Ty} {q : QueryV T d c} {hq} {qc : QueryCode L q} {ks : List (Term (L.sort c))} {cq : Term .bool}
    (h : QueryEnv.of L q hq = .ok (⟨qc, ks⟩, cq)) :
    QueryCode.of L q hq = .ok (qc, cq) ∧ callerTerms (T := T) L q.caller_isStructureFree q.callers = some ks := by
  obtain ⟨⟨qc', cq'⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨ks', h2, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨h1, need_ok.1 h2⟩

theorem queryEnv_exact {M : SolverModel} {L : Layout} {d c : Ty} {q : QueryV T d c} {hq} {qe : QueryEnv L q} {cq : Term .bool}
    (h : QueryEnv.of L q hq = .ok (qe, cq)) :
    Holds M cq ↔ RuleV.fits L.count q.validates ∧ (q.resolve.fits L.count).1 := by
  obtain ⟨qc, ks⟩ := qe
  exact queryCode_exact (QueryEnv.of_ok h).1

structure QueryOut (L : Layout) (out : Ty) extends AdmitOut where
  result : Term (L.sort out)

section
variable (L : Layout)

def encodeQuery {c : Ty} {v : ServiceV T} (eq : Defined (eqFn L T c)) (q : QueryV T v.data c)
    (C : Found L (Ty.queryContext v.data c q.payload)) (hq : q.payload.termCoded = true ∧ q.result.termCoded = true)
    (qe : QueryEnv L q) (S : SymState L v) (caller : Term (L.sort c)) (payload : Term (L.sort q.payload)) :
    QueryOut L q.result × Term .bool :=
  let (a, c1) := encodeAdmit (c := c) L T hq.1 eq qe.code.validates qe.callers caller payload
  let (o, c2) := qe.code.resolve.callOpen (encodeQueryContext L C S.data S.now caller payload, ())
  (⟨a, Code.sorted q.result o hq.2⟩, a.gate c1 c2)

end

def QueryOut.Rel (M : SolverModel) (L : Layout) {result : Ty} (hout : result.isStructureFree T = true) {out : Ty} (o : QueryOut L out) : Outcome T → Prop
  | .halted (.invalid w) => o.invalid M = some w
  | .halted (.resolved ⟨t, y⟩) =>
    o.invalid M = none ∧ ∃ h : t = result, RelV (T := T) L result (Ty.up _ hout (h ▸ y)) (o.result.denote M)
  | _ => False

section
variable {M : SolverModel} {L : Layout}

def queryFits (S : Ty → Nat) {v : ServiceV T} (s : State v) (q : QueryV T v.data v.caller) (caller : v.caller.den0 T)
    (payload : q.payload.den0 T) : Prop :=
  q.callers.1.any ((Ty.semWith Dsl.base T v.caller).2 caller) = true →
    RuleV.appFits S q.validates payload ∧
      (Step.broken (rulesAt q.validates payload) = [] →
        q.resolve.appFits S (Step.queryContext s s.data caller payload, ()))

theorem query_encode {v : ServiceV T} [Runnable v] (s : State v) (i : Fin v.queries.length) (caller : v.caller.den0 T)
    (payload : (v.queries.get i).payload.den0 T) {hq} {qe : QueryEnv L (v.queries.get i)} {cq : Term .bool}
    (hqe : QueryEnv.of L _ hq = .ok (qe, cq)) (hcq : Holds M cq) {lf : LayoutFacts v} {S : SymState L v}
    (hR : StateRel M L lf S s) {sc : Term (L.sort _)} {si : Term (L.sort _)}
    (hsc : RelV (T := T) L v.caller (Ty.up _ (v.queries.get i).caller_isStructureFree caller) (sc.denote M))
    (hsi : RelV (T := T) L (v.queries.get i).payload (Ty.up _ ((v.queries.get i).structureFree).payload payload) (si.denote M))
    {o : QueryOut L (v.queries.get i).result} {cond : Term .bool} (hct : v.caller.termCoded = true) {eq : Defined (eqFn L T v.caller)}
    {C : Found L (Ty.queryContext v.data v.caller (v.queries.get i).payload)}
    {hq : (v.queries.get i).payload.termCoded = true ∧ (v.queries.get i).result.termCoded = true}
    (henc : encodeQuery L eq (v.queries.get i) C hq qe S sc si = (o, cond)) :
    (Holds M cond ↔ queryFits L.count s (v.queries.get i) caller payload) ∧
    (Holds M cond → (step v s (.query i caller payload)).state = s ∧
      o.Rel (T := T) M L ((v.queries.get i).structureFree).result (step v s (.query i caller payload)).outcome) := by
  obtain ⟨qc, ks⟩ := qe
  obtain ⟨hqc, hks⟩ := QueryEnv.of_ok hqe
  have hq := QueryCode.rel_of hqc hcq
  obtain ⟨⟨a, ca1⟩, g1, hqc'⟩ := bind_ok.1 hqc
  obtain ⟨x, g2, hqc'⟩ := bind_ok.1 hqc'
  cases pure_ok.1 hqc'
  obtain ⟨hca1, hca2⟩ := (holds_andT _ _).1 hcq
  unfold encodeQuery at henc
  have hO := HandlerDef.callOpen_denote (M := M) x (encodeQueryContext L C S.data S.now sc si, ())
  have hF := HandlerDef.callOpen_fits x (encodeQueryContext L C S.data S.now sc si, ())
  generalize hb : x.call (encodeQueryContext L C S.data S.now sc si, ()) = bc at hO hF
  obtain ⟨outc, c2⟩ := bc
  generalize x.callOpen (encodeQueryContext L C S.data S.now sc si, ()) = bo at henc hO hF
  obtain ⟨out, c2'⟩ := bo
  obtain rfl : c2 = c2' := hF.symm
  generalize h1 : encodeAdmit L T _ _ _ _ _ _ = ar at henc
  obtain ⟨adm, c1⟩ := ar
  have h8 := congrArg (Except.ok (ε := EncodeGaps)) hb
  cases henc
  obtain ⟨hok, hbr⟩ := admit_rel ((v.queries.get i).structureFree).payload (v.queries.get i).caller_isStructureFree hct _
    hq.validates _ hks caller payload hsc hsi h1
  have hcx := queryContext_rel ((v.queries.get i).structureFree).data ((v.queries.get i).structureFree).payload
    (v.queries.get i).caller_isStructureFree ((v.queries.get i).structureFree).context s caller payload hR.data hR.now hsc hsi
    C
  have e1 := admit_exact ((v.queries.get i).structureFree).payload (v.queries.get i).validates g1 hca1 payload hsi h1
  have e2 : Holds M c2 ↔
      (v.queries.get i).resolve.appFits L.count (Step.queryContext s s.data caller payload, ()) :=
    (v.queries.get i).resolve.app_exact g2 hca2 (by simp [Ty.queryContext, Ty.isFn]) _ _ (rels1 ((v.queries.get i).structureFree).context ((v.queries.get i).structureFree).contextArgs hcx) h8
  have hrules : ∀ hc1 : Holds M c1, ((allT (adm.rules.map (·.2))).denote M).toBool =
      decide (Step.broken (rulesAt (v.queries.get i).validates payload) = []) := fun hc1 => by
    rw [toBool_allT_rules, hbr hc1]
  by_cases hin : (v.queries.get i).callers.1.any ((Ty.semWith Dsl.base T v.caller).2 caller) = true
  · have hite : Holds M (.ite adm.callerOk (andT c1 (.ite (allT (adm.rules.map (·.2))) c2 tt)) tt) ↔
        Holds M c1 ∧ Holds M (.ite (allT (adm.rules.map (·.2))) c2 tt) := by
      rw [holds_ite, hok]; simp only [Val.toBool, hin, ite_true]; exact holds_andT _ _
    rw [hite]
    refine ⟨⟨fun ⟨hc1, hc2⟩ _ => ⟨e1.1 hc1, fun hb => e2.1 ?_⟩, fun h => ?_⟩, fun ⟨hc1, hc2⟩ => ?_⟩
    · have := (holds_ite _ _ _).1 hc2
      rw [hrules hc1, decide_eq_true hb] at this
      simpa using this
    · obtain ⟨p1, p2⟩ := h hin
      have hc1 := e1.2 p1
      refine ⟨hc1, (holds_ite _ _ _).2 ?_⟩
      rw [hrules hc1]
      by_cases hb : Step.broken (rulesAt (v.queries.get i).validates payload) = []
      · rw [decide_eq_true hb]; simpa using e2.2 (p2 hb)
      · rw [decide_eq_false hb]; simpa using holds_tt (M := M)
    · refine ⟨by obtain ⟨_, -, hs⟩ := Step.query_done s i caller payload; rw [hs], ?_⟩
      simp only [step, Step.begin, Step.execQuery, Step.admit, Ty.eqWith_eq, hin, ite_true]
      have hbroken := hbr hc1
      cases hb : Step.broken (rulesAt (v.queries.get i).validates payload) with
      | cons n ns =>
        simp only [QueryOut.Rel, AdmitOut.invalid, hok, hin, Val.toBool, ite_true, hbroken, hb, Step.Begun.finish_done, Step.haltState]
      | nil =>
        rw [hb] at hbroken
        have hc2' : Holds M c2 := by
          have := (holds_ite _ _ _).1 hc2
          rw [hrules hc1, hb] at this
          simpa using this
        have hres := rel_of_denote hO (hq.resolve _ (_, ()) (rels1 ((v.queries.get i).structureFree).context ((v.queries.get i).structureFree).contextArgs hcx) outc c2 h8 hc2')
        erw [Ty.up_fn _ _ _ ((v.queries.get i).structureFree).contextArgs ((v.queries.get i).structureFree).result] at hres
        simp only [QueryOut.Rel, AdmitOut.invalid, hok, hin, Val.toBool, ite_true, hbroken, Step.Begun.finish_done, Step.haltState]
        exact ⟨trivial, trivial, (rel_sorted _).1 hres⟩
  · have hin' : (v.queries.get i).callers.1.any ((Ty.semWith Dsl.base T v.caller).2 caller) = false := by simpa using hin
    have hite : Holds M (.ite adm.callerOk (andT c1 (.ite (allT (adm.rules.map (·.2))) c2 tt)) tt) := by
      rw [holds_ite, hok]; simp only [Val.toBool, hin', Bool.false_eq_true, ite_false]; exact holds_tt
    refine ⟨⟨fun _ h => absurd h hin, fun _ => hite⟩, fun _ => ?_⟩
    refine ⟨by obtain ⟨_, -, hs⟩ := Step.query_done s i caller payload; rw [hs], ?_⟩
    simp only [step, Step.begin, Step.execQuery, Step.admit, Ty.eqWith_eq, hin', Bool.false_eq_true, ite_false]
    simp only [QueryOut.Rel, AdmitOut.invalid, hok, hin', Val.toBool]
    rfl

end

end Tazuna.Smt
