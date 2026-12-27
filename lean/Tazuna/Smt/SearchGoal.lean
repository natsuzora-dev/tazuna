import Tazuna.Smt.UnrollCover
import Tazuna.Smt.Shows

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

section
variable {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

/-- The term paired with the first kind whose pick holds, `dflt` where none does. -/
def UnrollStep.pickedT {L : Layout T} {t : TermTable} (dflt : TmIn t .bool) :
    (ps : List (KindStep L v lf n × Tm .bool)) → (∀ p ∈ ps, p.1.picks.Valid t ∧ p.2.Valid t) → Build t (TmIn · .bool)
  | [], _ => .pure dflt
  | (k, c) :: ps, h => (UnrollStep.pickedT dflt ps fun p hp => h p (.tail _ hp)).bind fun hl r =>
    G.ite ⟨k.picks.id, (h _ (.head _)).1.le hl⟩ ⟨c.id, (h _ (.head _)).2.le hl⟩ r

/-- What `h` builds of the kind the step takes, false where it takes none. -/
def UnrollStep.takenT {L : Layout T} {t : TermTable} (st : UnrollStep L v lf n) (hk : ∀ k ∈ st.kinds, k.picks.Valid t)
    (h : {u : TermTable} → t.Le u → (k : KindStep L v lf n) → k ∈ st.kinds → Build u (TmIn · .bool)) :
    Build t (TmIn · .bool) :=
  (G.lit false).bind fun h0 d => (G.mapT TmIn.plain st.kinds fun hle k hk' => h (by le_chain) k hk').bind fun h1 hs =>
    UnrollStep.pickedT (d.lift h1) (st.kinds.zip hs.val) fun _ hp =>
      ⟨(hk _ (List.of_mem_zip hp).1).le (by le_chain), hs.valid _ (List.of_mem_zip hp).2⟩

end

def searchGoal (L : Layout T) {v : ServiceV T} (g : BehaviorTarget) {lf : LayoutFacts v} {n : Nat} {t : TermTable}
    (sts : List (UnrollStep L v lf n)) (hv : ∀ stp ∈ sts, stp.Valid t) : Build t (TmIn · .bool) :=
  match h : sts.getLast? with
  | some st =>
    have hs := hv st (List.mem_of_getLast? h)
    st.takenT (fun k hk => (hs.kinds k hk).1) fun hle k hk =>
      have ho := (hs.kinds k hk).2.le hle
      (StepOutIn.progress ⟨k.out, ho⟩).bind fun h r => kindHitT L g ⟨⟨k.out, ho.le h⟩, r⟩
  | none => G.lit false

section
variable {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}
open TermTable

theorem UnrollStep.pickedT_keeps {t : TermTable} (dflt : TmIn t .bool) :
    (ps : List (KindStep L v lf n × Tm .bool)) → (h : ∀ p ∈ ps, p.1.picks.Valid t ∧ p.2.Valid t) →
    (UnrollStep.pickedT dflt ps h).Keeps fun X c => ∀ M,
      X.den M c.id = match ps.find? fun p => (X.den M p.1.picks.id).toBool with
        | some p => X.den M p.2.id
        | none => X.den M dflt.id
  | [], _ => fun _ _ _ => rfl
  | (k, c) :: ps, h => fun X hX M => by
    let R := UnrollStep.pickedT dflt ps fun p hp => h p (.tail _ hp)
    have ih := UnrollStep.pickedT_keeps dflt ps (fun p hp => h p (.tail _ hp))
    let I := G.ite (t := R.tab) ⟨k.picks.id, (h _ (.head _)).1.le R.le⟩ ⟨c.id, (h _ (.head _)).2.le R.le⟩ R.val
    show X.den M I.val.id = _
    rw [G.ite_keeps _ _ _ X hX, List.find?_cons]
    dsimp only
    cases (X.den M k.picks.id).toBool with
    | true => rfl
    | false => exact ih X (I.le.trans hX) M

theorem find?_forall2 {α : Type} {R : KindStep L v lf n → α → Prop} {f : KindStep L v lf n → Bool} :
    {ks : List (KindStep L v lf n)} → {ps : List (KindStep L v lf n × α)} →
    Forall2 (fun k p => p.1 = k ∧ R k p.2) ks ps →
    ((ps.find? fun p => f p.1).map (·.1) = ks.find? f) ∧ ∀ p, ps.find? (fun p => f p.1) = some p → R p.1 p.2
  | [], [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | k :: ks, p :: ps, ⟨⟨he, hr⟩, h⟩ => by
    subst he
    have ih := find?_forall2 (f := f) h
    simp only [List.find?_cons]
    cases f p.1 with
    | true => exact ⟨rfl, fun q hq => by cases hq; exact hr⟩
    | false => exact ih

theorem forall2_zip_pairs {α β : Type} {R : α → β → Prop} : {xs : List α} → {ys : List β} → Forall2 R xs ys →
    Forall2 (fun x p => p.1 = x ∧ R x p.2) xs (xs.zip ys)
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hr⟩ => ⟨⟨rfl, h⟩, forall2_zip_pairs hr⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- The goal of the step's taken kind: false where the step takes no kind. -/
theorem UnrollStep.takenT_keeps (stp : UnrollStep L v lf n) {t : TermTable} (hk : ∀ k ∈ stp.kinds, k.picks.Valid t)
    {h : {u : TermTable} → t.Le u → (k : KindStep L v lf n) → k ∈ stp.kinds → Build u (TmIn · .bool)}
    {R : KindStep L v lf n → TermTable → Tm .bool → Prop}
    (hh : ∀ k (hk' : k ∈ stp.kinds) {u : TermTable} (hle : t.Le u), (h hle k hk').Keeps fun X c => R k X c.tm) :
    (stp.takenT hk h).Keeps fun X c => ∀ M, (stp.taken X M = none → ¬ X.Holds M c.tm) ∧
      ∀ k, stp.taken X M = some k → ∃ c', R k X c' ∧ (X.Holds M c.tm ↔ X.Holds M c') := by
  let D := G.lit (t := t) false
  let H := G.mapT TmIn.plain stp.kinds fun hle k hk' => h (D.le.trans hle) k hk'
  let P := UnrollStep.pickedT (D.val.lift H.le) (stp.kinds.zip H.val.val) fun p hp =>
    ⟨(hk _ (List.of_mem_zip hp).1).le (D.le.trans H.le), H.val.valid _ (List.of_mem_zip hp).2⟩
  refine Build.keeps_bind (Build.keeps_bind ?_)
  show P.Keeps _
  intro X hX M
  have hP := UnrollStep.pickedT_keeps _ _ _ X hX M
  have hf := find?_forall2 (R := fun k c => R k X c) (f := fun k => (X.den M k.picks.id).toBool)
    (forall2_zip_pairs (G.mapT_keeps stp.kinds _ (fun k hk' _ hle => hh k hk' (D.le.trans hle)) X (P.le.trans hX)))
  have hd : X.den M D.val.id = .bool false := by
    rw [TmIn.den_at _ (H.le.trans (P.le.trans hX)), Build.val_den, G.lit_den]
  refine ⟨fun hn => ?_, fun k hk' => ?_⟩
  · have e : (stp.kinds.zip H.val.val).find? (fun p => (X.den M p.1.picks.id).toBool) = none := by
      have := hf.1; simp only [UnrollStep.taken, TermTable.denOf_eq] at hn; rw [hn] at this
      exact Option.map_eq_none_iff.1 this
    show ¬ (X.den M P.val.id).toBool = true
    rw [hP, e]
    simp [hd, Val.toBool]
  · have e := hf.1; simp only [UnrollStep.taken, TermTable.denOf_eq] at hk'; rw [hk'] at e
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 e
    refine ⟨p.2, hf.2 p hp, ?_⟩
    show (X.den M P.val.id).toBool = true ↔ (X.den M p.2.id).toBool = true
    have hp' : (stp.kinds.zip H.val.val).find? (fun p => (X.den M p.1.picks.id).toBool) = some p := hp
    rw [hP, hp']

end

section
variable {L : Layout T} {v : ServiceV T} {X : TermTable} {M : SolverModel}
open TermTable

variable (X) in
/-- The goal term `q` holds wherever the last of the steps `sts` takes a kind whose step, from a state whose terms are
its own, hits the target `g`. -/
def HitsGoal [Runnable v] {lf : LayoutFacts v} {n : Nat} (hc : v.caller.isStructureFree T = true) (g : BehaviorTarget)
    (sts : List (UnrollStep L v lf n)) (q : Tm .bool) : Prop :=
  ∀ M stp, sts.getLast? = some stp → ∀ k, stp.taken X M = some k → ∀ s x, k.inp.decode M L hc = some x →
    k.out.Rel X M L lf s x (step v s x) → (∀ f, (step v s x).outcome ≠ .halted (.fault f)) →
    Hits v g x (step v s x) → X.Holds M q

theorem searchGoal_keeps [Runnable v] (g : BehaviorTarget) {lf : LayoutFacts v} {n : Nat}
    (hc : v.caller.isStructureFree T = true) {sts : List (UnrollStep L v lf n)} {t : TermTable}
    (hv : ∀ stp ∈ sts, stp.Valid t) : (searchGoal L g sts hv).Keeps fun X q => HitsGoal X hc g sts q.tm := by
  unfold searchGoal
  split
  next stp hl =>
    refine (stp.takenT_keeps _ (R := fun k X c => ∀ hc M s x, k.inp.decode M L hc = some x →
        k.out.Rel X M L lf s x (step v s x) → (∀ f, (step v s x).outcome ≠ .halted (.fault f)) →
        Hits v g x (step v s x) → X.Holds M c) fun k hk u hle => ?_).mono
      fun X _ hc' M stp' hl' k hk => ?_
    · refine Build.Keeps.bind (Q' := fun _ _ => True) (fun _ _ => trivial) fun h r _ => ?_
      exact kindHitT_hits g _
    rw [hl] at hl'; cases hl'
    obtain ⟨c', hc'', hiff⟩ := (hc' M).2 k hk
    exact fun s x hx hrel hno hhit => hiff.2 (hc'' hc M s x hx hrel hno hhit)
  next hl => exact fun X _ M stp hl' => by rw [hl] at hl'; cases hl'

theorem unrollRun_last [Runnable v] {lf : LayoutFacts v} {hc : v.caller.isStructureFree T = true} {n : Nat}
    (x : Input v) : (ys : List (Input v)) → (s : State v) → (sts : List (UnrollStep L v lf n)) →
    UnrollRun L X M hc s sts (ys ++ [x]) → ∃ st, sts.getLast? = some st ∧ StepAt L X M hc st (run v s ys).1 x
  | [], _, [st], ⟨_, hat, _⟩ => ⟨st, rfl, hat⟩
  | [], _, _ :: _ :: _, ⟨_, _, h⟩ => h.elim
  | [], _, [], h => h.elim
  | _ :: _, _, [], h => h.elim
  | y :: ys, s, st :: sts, ⟨_, _, h⟩ => by
    obtain ⟨st', hl, hat⟩ := unrollRun_last x ys _ sts h
    refine ⟨st', ?_, by simpa [run] using hat⟩
    cases sts with
    | nil => cases ys <;> exact h.elim
    | cons a l => simpa [List.getLast?_cons_cons] using hl

/-- No run from the initial state whose steps take the picks hits the target with its last step, where every model
of a chain of those steps sorted for its constants breaks one of its assertions or the goal. -/
theorem searchGoal_unreached [Runnable v] {lf : LayoutFacts v}
    (chk : Checked v)
    (senv : ServiceEnv L v lf) (hX : senv.tab.Le X) {g : BehaviorTarget} {fs : List (Option (PickKind v))}
    {r : UnrollPart L v lf senv.nT} (h : OneChain X chk.callerStructureFree senv senv.init [] 0 0 fs r)
    {q : Tm .bool} (hq : HitsGoal X chk.callerStructureFree g r.steps q)
    (hun : ∀ M : SolverModel, (∀ n (h : n < r.tys.length), VarSorted L lf.table r.tys[n] (M.vars n)) →
      LayoutSorted L lf.table r.tys M → ∃ a ∈ r.asserts ++ [q], ¬ X.Holds M a)
    {ys : List (Input v)} {x : Input v} (hpk : PicksFit fs (ys ++ [x]))
    (hin : RunIn L v chk.callerStructureFree (Step.State.init v) (ys ++ [x]))
    (has : ∀ a ∈ Step.Assumption.ofRuns, a.Holds (Step.State.init v) (ys ++ [x])) :
    ¬ Hits v g x (step v (run v (Step.State.init v) ys).1 x) := by
  intro hhit
  obtain ⟨M, hM, hsel, hrun, hA⟩ := runs_covered chk senv hX h hpk (runFits_of _ _ _ _ _ hin has)
  obtain ⟨a, ha, hna⟩ := hun M hM hsel
  rcases List.mem_append.1 ha with ha | ha
  · exact hna (hA a ha)
  · rw [List.mem_singleton] at ha
    subst ha
    obtain ⟨st, hlast, ⟨k, hk, hdec, hrel⟩, hno, -⟩ := unrollRun_last x ys _ _ hrun
    exact hna (hq M st hlast k hk _ x hdec hrel (Outcome.taken_fault hno) hhit)

end

end Tazuna.Smt