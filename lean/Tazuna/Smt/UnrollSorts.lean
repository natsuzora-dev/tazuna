import Tazuna.Smt.Sorts
import Tazuna.Smt.Unroll

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {shs : List (PendingShape T v.event)} {n : Nat}

theorem unrollKinds_terms {ans : Bool} :
    ∀ p ∈ unrollKinds (L := L) v shs n ans, ∀ c, (p.2 c).tys.length = p.1 ∧
      (p.2 c).terms.map (·.2.varNum?) = (List.range p.1).map (fun i => some (c + i)) := by
  intro p hp c
  replace hp := mem_unrollKinds hp
  rcases hp with (((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | hp) | ⟨i, -, rfl⟩) | hp
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · split at hp
    · simp only [List.mem_flatMap, List.mem_map] at hp
      obtain ⟨k, -, j, -, rfl⟩ := hp
      exact ⟨rfl, rfl⟩
    · cases hp
  · exact ⟨rfl, rfl⟩
  · rcases hp with rfl | ⟨j, -, rfl⟩ <;> exact ⟨rfl, rfl⟩

theorem unrollKinds_isStructureFree (hc : v.caller.isStructureFree = true) {ans : Bool} {p : Nat × (Nat → SymInput L v shs n)}
    (hp : p ∈ unrollKinds v shs n ans) (c : Nat) : ∀ t ∈ (p.2 c).tys, t.isStructureFree = true := by
  replace hp := mem_unrollKinds hp
  rcases hp with (((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | hp) | ⟨i, -, rfl⟩) | hp
  · simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl)
    · exact hc
    · exact CommandEntry.payload_isStructureFree _
  · simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro t (rfl | rfl)
    · exact hc
    · exact QueryEntry.payload_isStructureFree _
  · split at hp
    · simp only [List.mem_flatMap, List.mem_map] at hp
      obtain ⟨k, hk, j, -, rfl⟩ := hp
      simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro t (rfl | rfl)
      · rfl
      · exact shs[k].response_isStructureFree
    · cases hp
  · simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro t rfl; exact SubscriptionV.event_isStructureFree _
  · rcases hp with rfl | ⟨j, -, rfl⟩
    · simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro t rfl; rfl
    · simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro t rfl; exact MachineV.key_isStructureFree _

theorem placeKinds_at : (ks : List (Nat × (Nat → SymInput L v shs n))) → (b : Nat) →
    (∀ p ∈ ks, ∀ c, (p.2 c).tys.length = p.1 ∧ (p.2 c).terms.map (·.2.varNum?) = (List.range p.1).map (fun i => some (c + i))) →
    (placeKinds ks b).2 = b + ((placeKinds ks b).1.flatMap SymInput.tys).length ∧
    ∀ x ∈ (placeKinds ks b).1, (∃ p ∈ ks, ∃ c, x = p.2 c) ∧ ∃ j,
      x.terms.map (·.2.varNum?) = (List.range x.tys.length).map (fun i => some (b + j + i)) ∧
      ∀ i (h : i < x.tys.length), ((placeKinds ks b).1.flatMap SymInput.tys)[j + i]? = some x.tys[i]
  | [], b, _ => ⟨rfl, fun _ h => by cases h⟩
  | (w, f) :: ks, b, hk => by
    have hf := hk (w, f) (by simp) b
    obtain ⟨he, hx⟩ := placeKinds_at ks (b + w) fun p hp => hk p (by simp [hp])
    simp only [placeKinds, List.flatMap_cons, List.length_append, List.mem_cons] at he hx ⊢
    refine ⟨by rw [he, hf.1]; omega, fun x hm => ?_⟩
    rcases hm with rfl | hm
    · refine ⟨⟨(w, f), by simp, b, rfl⟩, 0, by rw [hf.2, hf.1]; simp, fun i h => ?_⟩
      rw [Nat.zero_add, List.getElem?_append_left h]
      exact List.getElem?_eq_getElem h
    · obtain ⟨⟨p, hp, c, rfl⟩, j, ht, hi⟩ := hx _ hm
      refine ⟨⟨p, by simp [hp], c, rfl⟩, w + j, by rw [ht]; simp [Nat.add_assoc], fun i h => ?_⟩
      rw [List.getElem?_append_right (by rw [hf.1]; omega), hf.1, show w + j + i - w = j + i by omega]
      exact hi i h

end


section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T} (senv : ServiceEnv L P v (shapes v))


theorem unrollOne_next (S : SymState L v (shapes v)) (shown : List (Term .bool × Term (L.sort .id))) (i b : Nat) (p : Option (PickKind v)) :
    (unrollOne L P v senv .taken S shown i b p).next =
      b + (unrollOne L P v senv .taken S shown i b p).tys.length := by
  have hk := placeKinds_at (unrollKinds v (shapes v) senv.nT (i != 0)) (b + 1) (unrollKinds_terms (L := L))
  rcases hp : placeKinds (unrollKinds v (shapes v) senv.nT (i != 0)) (b + 1) with ⟨inps, e⟩
  rw [hp] at hk
  simp only [unrollOne, hp, List.length_append, List.length_cons, List.length_nil] at hk ⊢
  have e1 : (inps.flatMap fun x => x.tys).length = (inps.flatMap SymInput.tys).length := rfl
  omega

theorem unrollKind_ok {goal : StepGoal L v senv.nT} {S : SymState L v (shapes v)} {shown : List (Term .bool × Term (L.sort .id))} {sel : Term .int}
    {inp : SymInput L v (shapes v) senv.nT} {x : KindPart L v senv.nT}
    (h : unrollKind L P v senv goal S shown sel inp = .ok x) :
    ∃ t valid wf, encodeStep L P v senv S inp = .ok t ∧ inp.validT L S.fresh = .ok valid ∧ inp.wf L = some wf ∧
      x = ⟨⟨inp, t⟩, selectsT sel ⟨inp, t⟩,
        .or (.not (selectsT sel ⟨inp, t⟩))
          (andT wf (andT (inputT L inp) (andT t.codes (andT t.sites (andT t.cond
            (andT (goal S inp t.out) (andT valid (inp.knownT L shown)))))))),
        (t.out.after S inp).2⟩ := by
  unfold unrollKind at h
  split at h
  · rename_i t valid wf he hv hw
    cases h
    exact ⟨t, valid, wf, he, hv, need_ok.1 hw, rfl⟩
  all_goals cases h

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem unrollSteps_isStructureFree {senv : ServiceEnv L P v (shapes v)} (hc : v.caller.isStructureFree = true) :
    (fs : List (Option (PickKind v))) → (S : SymState L v (shapes v)) → (shown : List (Term .bool × Term (L.sort .id))) → (i b : Nat) →
    ∀ t ∈ (unrollSteps L P v senv S shown i b fs).tys, t.isStructureFree = true
  | [], _, _, _, _ => fun _ h => by cases h
  | f :: fs, S, shown, i, b => by
    intro t ht
    have hk := placeKinds_at (unrollKinds v (shapes v) senv.nT (i != 0)) (b + 1) (unrollKinds_terms (L := L))
    rcases hp : placeKinds (unrollKinds v (shapes v) senv.nT (i != 0)) (b + 1) with ⟨inps, e⟩
    rw [hp] at hk
    simp only [unrollSteps, unrollOne, hp, List.mem_append, List.mem_singleton, List.mem_flatMap] at ht
    rcases ht with (rfl | ⟨x, hx, ht⟩) | ht
    · rfl
    · obtain ⟨⟨p, hpk, c, rfl⟩, -⟩ := hk.2 x hx
      exact unrollKinds_isStructureFree hc hpk c t ht
    · exact unrollSteps_isStructureFree hc fs _ _ _ _ t ht

theorem cube_sorts (hL : SortedLayout L) {senv : ServiceEnv L P v (shapes v)} (hc : v.caller.isStructureFree = true)
    {fs : List (Option (PickKind v))} {B : UnrollBase L v senv.nT} (hB : unrollBase L P v senv fs = .ok B) :
    SortsInhabited L B.tys := by
  refine sorts_inhabited hL (unrollBase_dts L P v senv hB) (unrollBase_vars L P v senv hB) fun t ht => .inl ?_
  simp only [unrollBase] at hB
  obtain ⟨B0, h0, hB⟩ := bind_ok.1 hB
  obtain ⟨-, -, ht0, -⟩ := initBase_ok L P v senv h0
  simp only [extendBase] at hB
  obtain ⟨_, -, hB⟩ := bind_ok.1 hB
  cases pure_ok.1 hB
  simp only [ht0, List.nil_append] at ht
  exact unrollSteps_isStructureFree hc fs _ _ _ _ t ht

end

end Tazuna.Smt
