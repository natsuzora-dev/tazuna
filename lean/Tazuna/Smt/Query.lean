import Tazuna.Smt.Admit

namespace Tazuna.Smt

open Tazuna.Ir

structure QueryCode (L : Layout) {d c : Ty} (q : QueryV d c) where
  validates : RulesCode L q.payload
  resolve : Code L (Ty.fn [Ty.queryContext d c q.payload] q.result)

structure QueryStructureFree {d c : Ty} (q : QueryV d c) : Prop where
  data : d.isStructureFree = true
  caller : c.isStructureFree = true
  payload : q.payload.isStructureFree = true
  result : q.result.isStructureFree = true

theorem _root_.Tazuna.Ir.QueryV.structureFree {d c : Ty} (q : QueryV d c) : QueryStructureFree q := by
  have h := q.resolve.ht
  simp only [Ty.queryContext, Ty.origin, Ty.isStructureFree, Ty.isStructureFrees, Ty.isStructureFreess, Ty.isStructureFreeFields, Bool.and_eq_true] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp_all

section
variable {d c : Ty} {q : QueryV d c} (hd : QueryStructureFree q)
include hd

theorem QueryStructureFree.origin : (Ty.origin c).isStructureFree = true := by
  simp [Ty.origin, Ty.isStructureFree, Ty.isStructureFreess, Ty.isStructureFreeFields, hd.caller]
theorem QueryStructureFree.context : (Ty.queryContext d c q.payload).isStructureFree = true := by
  simp [Ty.queryContext, Ty.origin, Ty.isStructureFree, Ty.isStructureFreess, Ty.isStructureFreeFields, hd.data, hd.payload, hd.caller]
theorem QueryStructureFree.resolve : (Ty.fn [Ty.queryContext d c q.payload] q.result).isStructureFree = true := by
  simp [Ty.isStructureFree, Ty.isStructureFrees, hd.context, hd.result]
theorem QueryStructureFree.contextArgs : (Ty.tuple [Ty.queryContext d c q.payload]).isStructureFree = true := by
  simp [Ty.isStructureFree, Ty.isStructureFrees, hd.context]

end

structure QueryCode.Rel (M : SolverModel) (L : Layout) {d c : Ty} {q : QueryV d c} (qc : QueryCode L q) :
    Prop where
  validates : RulesCode.Rel M L q.validates qc.validates
  resolve : Smt.Rel M L _ (Ty.up _ q.structureFree.resolve q.resolve.fn) qc.resolve

def QueryCode.of (L : Layout) {d c : Ty} (q : QueryV d c) : Except EncodeGap (QueryCode L q × Term .bool) := do
  let (a, c1) ← RuleV.codes L q.validates
  let (x, c2) ← q.resolve.code L
  pure (⟨a, x⟩, andT c1 c2)

theorem QueryCode.rel_of {M : SolverModel} {L : Layout} {d c : Ty} {q : QueryV d c} {qc : QueryCode L q}
    {cq : Term .bool} (h : QueryCode.of L q = .ok (qc, cq)) (hc : Holds M cq) : qc.Rel M L := by
  obtain ⟨⟨a, c1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨x, c2⟩, h2, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  have hc := (holds_andT _ _).1 hc
  exact ⟨RuleV.codes_rel h1 hc.1, q.resolve.code_fn h2 hc.2⟩

theorem queryCode_exact {M : SolverModel} {L : Layout} {d c : Ty} {q : QueryV d c} {qc : QueryCode L q} {cq : Term .bool}
    (h : QueryCode.of L q = .ok (qc, cq)) :
    Holds M cq ↔ RuleV.fits L.count q.validates ∧ (q.resolve.fits L.count).1 := by
  obtain ⟨⟨a, c1⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨⟨x, c2⟩, h2, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  rw [holds_andT, RuleV.codes_exact h1, (q.resolve.code_exact (M := M) h2).1]

structure QueryEnv (L : Layout) {d c : Ty} (q : QueryV d c) where
  code : QueryCode L q
  callers : List (Term (L.sort (Ty.origin c)))

def QueryEnv.of (L : Layout) {d c : Ty} (q : QueryV d c) : Except EncodeGap (QueryEnv L q × Term .bool) := do
  let (qc, cq) ← QueryCode.of L q
  let ks ← need (.unencodable (.slots c)) (callerTerms L q.structureFree.origin q.callers)
  pure (⟨qc, ks⟩, cq)

theorem QueryEnv.of_ok {L : Layout} {d c : Ty} {q : QueryV d c} {qc : QueryCode L q} {ks : List (Term (L.sort (Ty.origin c)))} {cq : Term .bool}
    (h : QueryEnv.of L q = .ok (⟨qc, ks⟩, cq)) :
    QueryCode.of L q = .ok (qc, cq) ∧ callerTerms L q.structureFree.origin q.callers = some ks := by
  obtain ⟨⟨qc', cq'⟩, h1, h⟩ := bind_ok.1 h
  obtain ⟨ks', h2, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  exact ⟨h1, need_ok.1 h2⟩

theorem queryEnv_exact {M : SolverModel} {L : Layout} {d c : Ty} {q : QueryV d c} {qe : QueryEnv L q} {cq : Term .bool}
    (h : QueryEnv.of L q = .ok (qe, cq)) :
    Holds M cq ↔ RuleV.fits L.count q.validates ∧ (q.resolve.fits L.count).1 := by
  obtain ⟨qc, ks⟩ := qe
  exact queryCode_exact (QueryEnv.of_ok h).1

structure QueryOut (L : Layout) (out : Ty) extends AdmitOut where
  result : Term (L.sort out)

section
variable (L : Layout)

def encodeQuery {c : Ty} {v : ServiceV} (O : Found L (Ty.origin c)) (q : QueryV v.data c)
    (C : Found L (Ty.queryContext v.data c q.payload)) (hq : q.payload.termCoded = true ∧ q.result.termCoded = true)
    (qe : QueryEnv L q) {shs : List (PendingShape v.event)} (S : SymState L v shs) (caller : Term (L.sort c)) (payload : Term (L.sort q.payload)) : Except EncodeGap (QueryOut L q.result × Term .bool) := do
  let origin := outsideT L O caller
  let (a, c1) ← encodeAdmit (c := Ty.origin c) L hq.1 rfl qe.code.validates qe.callers origin payload
  let (o, c2) ← qe.code.resolve (encodeQueryContext L C S.data S.now origin payload, ())
  pure (⟨a, Code.sorted q.result o hq.2⟩, a.gate c1 c2)

end

def QueryOut.Rel (M : SolverModel) (L : Layout) {result : Ty} (hout : result.isStructureFree = true) {out : Ty} (o : QueryOut L out) : Outcome → Prop
  | .halted (.invalid w) => o.invalid M = some w
  | .halted (.resolved ⟨t, y⟩) =>
    o.invalid M = none ∧ ∃ h : t = result, RelV L result (Ty.up _ hout (h ▸ y)) (o.result.denote M)
  | _ => False

section
variable {M : SolverModel} {L : Layout} {T : List TypeDecl}

def queryFits (S : Ty → Nat) {v : ServiceV} (s : State v) (q : QueryV v.data v.caller) (caller : v.caller.den0)
    (payload : q.payload.den0) : Prop :=
  q.callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 (Step.outside caller)) = true →
    RuleV.appFits S q.validates payload ∧
      (Step.broken (rulesAt q.validates payload) = [] →
        q.resolve.appFits S (Step.queryContext s s.data (Step.outside caller) payload, ()))

theorem query_encode {v : ServiceV} [Runnable v] (s : State v) (i : Fin v.queries.length) (caller : v.caller.den0)
    (payload : (v.queries.get i).payload.den0) {qe : QueryEnv L (v.queries.get i)} {cq : Term .bool}
    (hqe : QueryEnv.of L _ = .ok (qe, cq)) (hcq : Holds M cq) {shs : List (PendingShape v.event)} {S : SymState L v shs}
    (hR : StateRel M L shs S s) {sc : Term (L.sort _)} {si : Term (L.sort _)}
    (hsc : RelV L v.caller (Ty.up _ ((v.queries.get i).structureFree).caller caller) (sc.denote M))
    (hsi : RelV L (v.queries.get i).payload (Ty.up _ ((v.queries.get i).structureFree).payload payload) (si.denote M))
    {o : QueryOut L (v.queries.get i).result} {cond : Term .bool} {O : Found L (Ty.origin v.caller)}
    {C : Found L (Ty.queryContext v.data v.caller (v.queries.get i).payload)}
    {hq : (v.queries.get i).payload.termCoded = true ∧ (v.queries.get i).result.termCoded = true}
    (henc : encodeQuery L O (v.queries.get i) C hq qe S sc si = .ok (o, cond)) :
    (Holds M cond ↔ queryFits L.count s (v.queries.get i) caller payload) ∧
    (Holds M cond → (step v s (.query i caller payload)).state = s ∧
      o.Rel M L ((v.queries.get i).structureFree).result (step v s (.query i caller payload)).outcome) := by
  obtain ⟨qc, ks⟩ := qe
  obtain ⟨hqc, hks⟩ := QueryEnv.of_ok hqe
  have hq := QueryCode.rel_of hqc hcq
  obtain ⟨⟨a, ca1⟩, g1, hqc'⟩ := bind_ok.1 hqc
  obtain ⟨⟨x, ca2⟩, g2, hqc'⟩ := bind_ok.1 hqc'
  cases pure_ok.1 hqc'
  obtain ⟨hca1, hca2⟩ := (holds_andT _ _).1 hcq
  obtain ⟨⟨adm, c1⟩, h1, henc⟩ := bind_ok.1 henc
  obtain ⟨⟨out, c2⟩, h8, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  have hso := outsideT_rel ((v.queries.get i).structureFree).caller ((v.queries.get i).structureFree).origin O hsc
  obtain ⟨hok, hbr⟩ := admit_rel ((v.queries.get i).structureFree).payload ((v.queries.get i).structureFree).origin _
    hq.validates _ hks (Step.outside caller) payload hso hsi h1
  have hcx := queryContext_rel ((v.queries.get i).structureFree).data ((v.queries.get i).structureFree).payload
    ((v.queries.get i).structureFree).origin ((v.queries.get i).structureFree).context s (Step.outside caller) payload hR.data hR.now hso hsi
    C
  have e1 := admit_exact ((v.queries.get i).structureFree).payload (v.queries.get i).validates g1 hca1 payload hsi h1
  have e2 : Holds M c2 ↔
      (v.queries.get i).resolve.appFits L.count (Step.queryContext s s.data (Step.outside caller) payload, ()) :=
    (v.queries.get i).resolve.app_exact g2 hca2 (by simp [Ty.queryContext, Ty.isFn]) _ _ (rels1 ((v.queries.get i).structureFree).context ((v.queries.get i).structureFree).contextArgs hcx) h8
  have hrules : ∀ hc1 : Holds M c1, ((allT (adm.rules.map (·.2))).denote M).toBool =
      decide (Step.broken (rulesAt (v.queries.get i).validates payload) = []) := fun hc1 => by
    rw [toBool_allT_rules, hbr hc1]
  by_cases hin : (v.queries.get i).callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 (Step.outside caller)) = true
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
      simp only [step, Step.begin, Step.execQuery, Step.admit, hin, ite_true]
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
        have hres := hq.resolve _ (_, ()) (rels1 ((v.queries.get i).structureFree).context ((v.queries.get i).structureFree).contextArgs hcx) out c2 h8 hc2'
        erw [Ty.up_fn _ _ _ ((v.queries.get i).structureFree).contextArgs ((v.queries.get i).structureFree).result] at hres
        simp only [QueryOut.Rel, AdmitOut.invalid, hok, hin, Val.toBool, ite_true, hbroken, Step.Begun.finish_done, Step.haltState]
        exact ⟨trivial, trivial, (rel_sorted _).1 hres⟩
  · have hin' : (v.queries.get i).callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 (Step.outside caller)) = false := by simpa using hin
    have hite : Holds M (.ite adm.callerOk (andT c1 (.ite (allT (adm.rules.map (·.2))) c2 tt)) tt) := by
      rw [holds_ite, hok]; simp only [Val.toBool, hin', Bool.false_eq_true, ite_false]; exact holds_tt
    refine ⟨⟨fun _ h => absurd h hin, fun _ => hite⟩, fun _ => ?_⟩
    refine ⟨by obtain ⟨_, -, hs⟩ := Step.query_done s i caller payload; rw [hs], ?_⟩
    simp only [step, Step.begin, Step.execQuery, Step.admit, hin', Bool.false_eq_true, ite_false]
    simp only [QueryOut.Rel, AdmitOut.invalid, hok, hin', Val.toBool]
    rfl

end

end Tazuna.Smt
