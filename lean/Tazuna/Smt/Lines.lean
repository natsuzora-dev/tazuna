import Tazuna.Smt.OwnCoded
import Tazuna.Smt.Verdict
import Tazuna.Semantics.Interleave

/-! T5 from the commute lines' answers, scoped to the slots, as every verdict is: where each listed commute target
reads `Prove.withinBounds` and the steps it names fit, every order of a cascade ends as `settle`
does, up to renaming, or both fault, for every cascade that starts with waiting own effects some value codes and every
state of which, in any order, fits the slots (`cascade_lines`). The commute questions are asked over a free symbolic
state, so no order of the cascade needs encoding: what each state reached in any order must meet is the questions'
preconditions, which the states of a cascade keep (`CascadeKeeps`): names below the counter, pending requests below
the next id and of the program's sites, waiting effects of its sites, instances in the step's form; and its waiting
effects stay coded (`coded_preserved`), since the bound question of each effect's kind with itself makes its step fit,
or the line's scope does. Nothing here proves that every state of the cascade fits the slots, so a commute line reads
`Prove.withinBounds`. A clock line fires the one timer it names, so timers leave no order. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- Every service of a checked spec respects every renaming of the ids steps make: its functions and the values they
captured relate to themselves under every renaming, and its caller, key and state types are comparable. -/
theorem _root_.Tazuna.Ir.CheckedSpec.equivariant (c : CheckedSpec) : ∀ v ∈ c.spec.services, v.Equivariant := by
  intro v hv
  have hk := c.checked v hv
  refine ⟨?_, fun m hm => (hk.machinesComparable m hm).1, fun m hm => (hk.machinesComparable m hm).2, fun R => ?_⟩
  · have h := hk.stateTysOk
    simp only [ServiceV.stateTysOk, Bool.and_eq_true] at h
    exact comparable_of_embeddable _ h.2.1
  · exact c.self R v hv

section
variable {L : Layout} {v : ServiceV}

/-- What a cascade's states keep and a commute question assumes of its state: names below the counter, the counters'
invariants, the program's sites, and instances in the step's form. -/
structure CascadeKeeps (T : List TypeDecl) (P : List AnySite) (a : Step.Acc v) : Prop where
  supp : Step.Supp a
  inv : Step.Inv P a.state
  queue : Step.QueueOk P a
  keys : Step.KeysOk T a.state

theorem keeps_preserved {T : List TypeDecl} {P : List AnySite} {E : List AnyEffectSite} (hv : v.Equivariant)
    (hr : v.Reach P E) : Diamond.Preserved (Step.ownSys T v) (CascadeKeeps T P) := by
  intro a i b ha hi hb
  have hs := Step.ownSys_preserved T hv a i b ha.supp hi hb
  simp only [Step.ownSys, List.getElem?_eq_getElem hi] at hb
  have hq' : Step.QueueOk P { a with own := a.own.eraseIdx i } := fun x hx => ha.queue x (List.mem_of_mem_eraseIdx hx)
  exact ⟨hs, Step.runOwn_inv T hr { a with own := a.own.eraseIdx i } ha.inv _ hb,
    Step.runOwn_queue T hr { a with own := a.own.eraseIdx i } ha.inv hq' _ hb,
    Step.runOwn_keys T { a with own := a.own.eraseIdx i } ha.keys _ hb⟩

/-- A cascade's step from a step in progress it keeps, whose state fits the slots and whose waiting own effects are
coded, keeps them coded where the commute lines speak for the step (`coded_step`). -/
theorem coded_preserved {P : List AnySite} {E : List AnyEffectSite} {T : List TypeDecl} (chk : Checked P E T v)
    (hL : SortedLayout L) (senv : ServiceEnv L v (shapes v)) {a b : Step.Acc v} {i : Nat}
    (ha : CascadeKeeps T P a) (hW : Within L (shapes v) a.state) (hc : QueueCoded L a) (hi : i < a.own.length)
    (hcf : ∀ p ∈ L.commutePlaces v.event, CommuteOk L T P v senv (ownFits L.count T a.state a.own[i]) p)
    (hl : ∃ inp ∈ stepInputs v (shapes v) senv.nT (stateWidth v), ∀ l, inp.live P = some l → a.own[i].site ∈ l)
    (hb : (Step.ownSys T v).pick a i = .ok b) : QueueCoded L b := by
  simp only [Step.ownSys, List.getElem?_eq_getElem hi] at hb
  exact coded_step chk hL senv ha.keys hW ha.inv ha.supp ha.queue hc hi hcf hl hb

/-- At a step in progress a cascade keeps, which fits the slots, two of its waiting effects meet a commute question's
preconditions with the rest of the queue as the step in progress. -/
theorem commute_pre {T : List TypeDecl} {P : List AnySite} {a : Step.Acc v} (ha : CascadeKeeps T P a) {i j : Nat}
    (hi : i < a.own.length) (hj : j < a.own.length) :
    Step.KeysOk T { a with own := Step.dropTwo a.own i j }.state ∧
      Step.StateSupp { a with own := Step.dropTwo a.own i j }.state ∧
      Step.QueueOk P { a with own := Step.dropTwo a.own i j } ∧
      Step.Supp { a with own := Step.dropTwo a.own i j } ∧
      a.own[i].effect.Reach P ∧ a.own[j].effect.Reach P :=
  ⟨ha.keys, fun P hP => (ha.supp P hP).state, fun x hx => ha.queue x (Step.mem_dropTwo hx),
    fun P hP => (ha.supp P hP).sub_own fun _ hx => Step.mem_dropTwo hx,
    ha.queue _ (List.getElem_mem hi), ha.queue _ (List.getElem_mem hj)⟩

/-- What `Prove.withinBounds` names for a cascade: every step in progress it reaches in any order runs each of its
waiting effects, and every two of them in either order, within the slots. -/
def CascadeFits (L : Layout) (T : List TypeDecl) (a : Step.Acc v) : Prop :=
  ∀ b, Diamond.Reach (Step.ownSys T v) a b → (∀ i (hi : i < b.own.length), ownFits L.count T b.state b.own[i]) ∧
    ∀ i j (hi : i < b.own.length) (hj : j < b.own.length), i ≠ j →
      CommuteFits L.count T { b with own := Step.dropTwo b.own i j } b.own[i] b.own[j]

/-- T5 from the commute lines, scoped to the slots: where every listed commute target reads proved, or within the
bounds and the cascade fits (`CascadeFits`), every order of a cascade from a step in progress it keeps, whose waiting
own effects are coded and are among those an input kind can queue (`SymInput.LiveJ`), ends as `settle` does, up to
renaming the names the cascade made, or both fault, wherever every step in progress the cascade reaches in any order
fits the slots. The effects it queues stay coded (`coded_preserved`), among the kind's (`liveJ_pick`) and as the kind
reads them together (`coJ_pick`), so two effects of kinds no input kind can have waiting together (`Layout.alone`)
never wait. -/
theorem cascade_lines (c : CheckedSpec) (hv : v ∈ c.spec.services) (hL : SortedLayout L) (senv : ServiceEnv L v (shapes v))
    {a : Step.Acc v} (ha : CascadeKeeps c.T c.P a) (hcoded : QueueCoded L a)
    (hlive : ∃ inp ∈ stepInputs v (shapes v) senv.nT (stateWidth v), inp.LiveJ c.P a ∧ inp.CoJ c.P a)
    (hall : ∀ p ∈ L.commutePlaces v.event, CommuteOk L c.T c.P v senv (CascadeFits L c.T a) p)
    (hfit : ∀ b, Diamond.Reach (Step.ownSys c.T v) a b → Within L (shapes v) b.state) :
    ∀ fuel {r}, Diamond.Runs (Step.ownSys c.T v) fuel a r →
      Diamond.Agree (Step.Same a.state.fresh a.state.nextId) r (Step.settle c.T fuel a) := by
  have he := c.equivariant v hv
  have chk := c.checked v hv
  obtain ⟨inp, hm, hlive, hco⟩ := hlive
  intro fuel r hr
  refine Step.cascade_agrees c.T he
    (J := fun b => Diamond.Reach (Step.ownSys c.T v) a b ∧ CascadeKeeps c.T c.P b ∧ QueueCoded L b ∧ inp.LiveJ c.P b ∧
      inp.CoJ c.P b)
    (fun b i d hb hi hd => ⟨.step hb.1 hi hd, keeps_preserved he chk.reach b i d hb.2.1 hi hd,
      coded_preserved chk hL senv hb.2.1 (hfit b hb.1) hb.2.2.1 hi
        (fun p hp => (hall p hp).mono fun h => (h b hb.1).1 i hi)
        ⟨inp, hm, liveJ_site hb.2.2.2.1 _ (List.getElem_mem hi)⟩ hd,
      by simp only [Step.ownSys, List.getElem?_eq_getElem hi] at hd; exact liveJ_pick c.T chk.reach hb.2.2.2.1 hi hd,
      by
        simp only [Step.ownSys, List.getElem?_eq_getElem hi] at hd
        exact coJ_pick c.T chk.reach hb.2.2.2.2 hb.2.1.queue hi hd⟩)
    (fun b hsb hb i j hi hj hij => ?_) fuel a ha.supp ⟨.refl, ha, hcoded, hlive, hco⟩ hr
  obtain ⟨hk, hs, hq, hsa, hr1, hr2⟩ := commute_pre hb.2.1 hi hj
  exact commutes_at chk he hL senv (fun p hp => (hall p hp).mono fun h => (h b hb.1).2 i j hi hj hij) hk (hfit b hb.1)
    hb.2.1.inv hs hq hsa (fun P hP => (hsb P hP).2.2 _ (List.getElem_mem hi))
    (fun P hP => (hsb P hP).2.2 _ (List.getElem_mem hj)) (hb.2.2.1 _ (List.getElem_mem hi))
    (hb.2.2.1 _ (List.getElem_mem hj)) hr1 hr2 (coQueued_at hm hb.2.2.2.1 hb.2.2.2.2 hi hj hij)
    (fits_at hm hb.2.2.2.1 hb.2.2.2.2 (List.getElem_mem hi)) (fits_at hm hb.2.2.2.1 hb.2.2.2.2 (List.getElem_mem hj))

end

end Tazuna.Smt
