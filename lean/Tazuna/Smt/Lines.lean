import Tazuna.Smt.OwnCoded
import Tazuna.Smt.Unsat
import Tazuna.Semantics.Settle

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {L : Layout} {v : ServiceV}

structure CascadeKeeps (T : List TypeDecl) (P : List AnySite) (a : Step.Acc v) : Prop where
  supp : Step.BelowCounter a
  inv : Step.PendingInv P a.state
  queue : Step.QueueOk P a
  keys : Step.KeysOk T a.state

theorem keeps_preserved {T : List TypeDecl} {P : List AnySite} (hv : v.Equivariant)
    (hP : SitesUnique P) (hr : v.Reach P) : Diamond.Preserved (Step.ownSys T v) (CascadeKeeps T P) := by
  intro a ⟨i, hi⟩ b ha hb
  have hs := Step.ownSys_preserved T hv a ⟨i, hi⟩ b ha.supp hb
  simp only [Step.ownSys, Fin.getElem_fin] at hb
  have hq' : Step.QueueOk P { a with own := a.own.eraseIdx i } := fun x hx => ha.queue x (List.mem_of_mem_eraseIdx hx)
  exact ⟨hs, Step.runOwn_inv T hP hr { a with own := a.own.eraseIdx i } ha.inv _ hb,
    Step.runOwn_queue T hP hr { a with own := a.own.eraseIdx i } ha.inv hq' _ hb,
    Step.runOwn_keys T { a with own := a.own.eraseIdx i } ha.keys _ hb⟩

theorem coded_preserved {P : List AnySite} {T : List TypeDecl} (chk : Checked P T v)
    (hL : SortedLayout L) (senv : ServiceEnv L v (shapes v)) {coded : StateCoded L v} {a b : Step.Acc v} {i : Nat}
    (ha : CascadeKeeps T P a) (hW : Within L (shapes v) a.state) (hc : QueueCoded L a) (hi : i < a.own.length)
    (hcf : ∀ p ∈ L.commutePlaces v.event, CommuteOk L T P v senv coded (ownFits L.count T a.state a.own[i]) p)
    (hb : (Step.ownSys T v).pick a ⟨i, hi⟩ = .ok b) : QueueCoded L b := by
  simp only [Step.ownSys, Fin.getElem_fin] at hb
  exact coded_step chk hL senv ha.keys hW ha.inv ha.supp ha.queue hc hi hcf hb

theorem commute_pre {T : List TypeDecl} {P : List AnySite} {a : Step.Acc v} (ha : CascadeKeeps T P a) {i j : Nat}
    (hi : i < a.own.length) (hj : j < a.own.length) :
    Step.KeysOk T { a with own := Step.dropTwo a.own i j }.state ∧
      Step.StateBelowCounter { a with own := Step.dropTwo a.own i j }.state ∧
      Step.QueueOk P { a with own := Step.dropTwo a.own i j } ∧
      Step.BelowCounter { a with own := Step.dropTwo a.own i j } ∧
      a.own[i].Reach P ∧ a.own[j].Reach P :=
  ⟨ha.keys, fun P hP => (ha.supp P hP).state, fun x hx => ha.queue x (Step.mem_dropTwo hx),
    fun P hP => (ha.supp P hP).sub_own fun _ hx => Step.mem_dropTwo hx,
    ha.queue _ (List.getElem_mem hi), ha.queue _ (List.getElem_mem hj)⟩

def CascadeFits (L : Layout) (T : List TypeDecl) (a : Step.Acc v) : Prop :=
  ∀ b, Diamond.Reach (Step.ownSys T v) a b → (∀ i (hi : i < b.own.length), ownFits L.count T b.state b.own[i]) ∧
    ∀ i j (hi : i < b.own.length) (hj : j < b.own.length), i ≠ j →
      CommuteFits L.count T { b with own := Step.dropTwo b.own i j } b.own[i] b.own[j]

theorem cascade_lines (c : CheckedSpec) (hv : v ∈ c.spec.services) (hL : SortedLayout L) (senv : ServiceEnv L v (shapes v)) {coded : StateCoded L v}
    {a : Step.Acc v} (ha : CascadeKeeps c.T c.P a) (hcoded : QueueCoded L a)
    (hlive : ∃ inp ∈ stepInputs (L := L) v (shapes v) senv.nT (stateWidth v), inp.LiveJ c.P a ∧ inp.KeepsQueue c.P a)
    (hall : ∀ p ∈ L.commutePlaces v.event, CommuteOk L c.T c.P v senv coded (CascadeFits L c.T a) p)
    (hfit : ∀ b, Diamond.Reach (Step.ownSys c.T v) a b → Within L (shapes v) b.state) :
    ∀ fuel {r}, Diamond.Runs (Step.ownSys c.T v) fuel a r →
      Diamond.Agree (Step.Same a.state.fresh a.state.nextId) r (Step.settle c.T fuel a) := by
  have he := c.equivariant v hv
  have chk := c.checked v hv
  obtain ⟨inp, hm, hlive, hco⟩ := hlive
  intro fuel r hr
  refine Step.cascade_agrees c.T he
    (J := fun _ b => Diamond.Reach (Step.ownSys c.T v) a b ∧ CascadeKeeps c.T c.P b ∧ QueueCoded L b ∧
      inp.LiveJ c.P b ∧ inp.KeepsQueue c.P b)
    (fun _ b ⟨i, hi⟩ d hb hd => ⟨.step _ hb.1 hd, keeps_preserved he chk.sites chk.reach b _ d hb.2.1 hd,
      coded_preserved chk hL senv hb.2.1 (hfit b hb.1) hb.2.2.1 hi
        (fun p hp => (hall p hp).mono fun h => (h b hb.1).1 i hi) hd,
      by simp only [Step.ownSys, Fin.getElem_fin] at hd; exact liveJ_pick c.T chk.reach hb.2.2.2.1 hi hd,
      by
        simp only [Step.ownSys, Fin.getElem_fin] at hd
        exact keepsQueue_pick c.T chk.reach hb.2.2.2.2 hb.2.1.queue hi hd⟩)
    (fun _ b hsb hb i j hi hj hij => ?_) fuel a ha.supp ⟨.refl, ha, hcoded, hlive, hco⟩ hr
  obtain ⟨hk, hs, hq, hsa, hr1, hr2⟩ := commute_pre hb.2.1 hi hj
  exact commutes_at chk he hL senv (fun p hp => (hall p hp).mono fun h => (h b hb.1).2 i j hi hj hij) hk (hfit b hb.1)
    hs hq hsa (fun P hP => (hsb P hP).2.2 _ (List.getElem_mem hi))
    (fun P hP => (hsb P hP).2.2 _ (List.getElem_mem hj)) (hb.2.2.1 _ (List.getElem_mem hi))
    (hb.2.2.1 _ (List.getElem_mem hj)) hr1 hr2 (coQueued_at hm hb.2.2.2.1 hb.2.2.2.2 hi hj hij)
    (fits_at hm hb.2.2.2.1 hb.2.2.2.2 (List.getElem_mem hi)) (fits_at hm hb.2.2.2.1 hb.2.2.2.2 (List.getElem_mem hj))

end

end Tazuna.Smt
