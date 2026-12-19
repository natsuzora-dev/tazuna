import Tazuna.Smt.MachineReact

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

def startItems {L : Layout} {d e : Ty} {m : MachineV T d e} (dt n : Nat) (s : StartSlot L m) :
    B (List (Slot [L.sort (.dsl .request [e])])) := do
  gateSlots s.flag (← knownSlots (L.dtOf (.list (.dsl .request [e]))) dt n [L.sort (.dsl .request [e])] s.requests)

def rankBase {L : Layout} {d e : Ty} {m : MachineV T d e} (ord : OrdT (L.sort m.key)) (n : Tm .int)
    (all : List (StartSlot L m × Tm .int)) (s : StartSlot L m) : B (Tm .int) := do
  let z ← B.int 0
  B.add n (← B.sumT (← all.mapM fun (s', c) => do B.ite (← ord s'.key s.key).1 c z))

section
variable {L : Layout} {M : SolverModel} {d e : Ty}

theorem sum_map_zero {α : Type} (f : α → Nat) : (l : List α) → (∀ a ∈ l, f a = 0) → (l.map f).sum = 0
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.sum_cons, h a List.mem_cons_self, sum_map_zero f l fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem zipIdx_ranked {α β : Type} (cmp : α → α → Ordering) [Std.OrientedCmp cmp] (H : α → List β) :
    (l : List α) → l.Pairwise (fun a b => cmp a b = .lt) → (n0 : Nat) →
    (l.flatMap H).zipIdx n0 =
      l.flatMap fun a => (H a).zipIdx (n0 + (l.map fun b => if cmp b a = .lt then (H b).length else 0).sum)
  | [], _, _ => rfl
  | a :: l, hp, n0 => by
    obtain ⟨ha, hl⟩ := List.pairwise_cons.1 hp
    have hself : cmp a a ≠ .lt := by
      have := Std.OrientedCmp.eq_swap (cmp := cmp) (a := a) (b := a)
      cases h : cmp a a <;> simp_all [Ordering.swap]
    have hbelow : ∀ b ∈ l, cmp b a ≠ .lt := fun b hb => by
      have := Std.OrientedCmp.gt_iff_lt.2 (ha b hb); simp [this]
    have hzero : (l.map fun b => if cmp b a = .lt then (H b).length else 0).sum = 0 :=
      sum_map_zero _ l fun b hb => ite_eq_right_iff.2 fun h => absurd h (hbelow b hb)
    rw [List.flatMap_cons, List.zipIdx_append, zipIdx_ranked cmp H l hl, List.flatMap_cons, List.map_cons,
      List.sum_cons, ite_eq_right_iff.2 (fun h => absurd h hself), hzero]
    congr 1
    simp only [List.flatMap]
    congr 1
    refine List.map_congr_left fun b hb => ?_
    rw [List.map_cons, List.sum_cons, ite_eq_left_iff.2 fun h => absurd (ha b hb) h]
    congr 1; omega

theorem zipIdx_once {α β : Type} (H : α → List β) :
    (l : List α) → l.Pairwise (fun a b => H a = [] ∨ H b = []) → (n0 : Nat) →
    (l.flatMap H).zipIdx n0 = l.flatMap fun a => (H a).zipIdx n0
  | [], _, _ => rfl
  | a :: l, hp, n0 => by
    obtain ⟨ha, hl⟩ := List.pairwise_cons.1 hp
    rw [List.flatMap_cons, List.flatMap_cons, List.zipIdx_append]
    by_cases h : H a = []
    · rw [h]; simpa using zipIdx_once H l hl n0
    · have hrest : ∀ b ∈ l, H b = [] := fun b hb => (ha b hb).resolve_left h
      rw [List.flatMap_eq_nil_iff.2 hrest,
        List.flatMap_eq_nil_iff.2 fun b hb => by simp [hrest b hb]]
      simp

end

section
variable {L : Layout} {M : SolverModel} {d e : Ty}
open TermTable

/-- Gated off: every slot's flag is false. -/
theorem gated_off {X : TermTable} {ss : List SmtSort} {g : Tm .bool} (hg : X.den M g.id = .bool false) :
    {S S' : List (Slot ss)} → Forall2 (fun sl sl' => sl'.2 = sl.2 ∧ ∀ M,
      X.den M sl'.1.id = .bool ((X.den M g.id).toBool && (X.den M sl.1.id).toBool)) S S' →
    SlotsDen X M S' (S.map fun sl => (false, sl.2.dens X M))
  | [], [], _ => trivial
  | (_, _) :: _, (_, _) :: _, ⟨⟨h2, hf⟩, h⟩ => ⟨by rw [hf M, hg]; rfl, by simp only at h2; rw [h2], gated_off hg h⟩

/-- Gated on: the slots read as before. -/
theorem gated_on {X : TermTable} {ss : List SmtSort} {g : Tm .bool} (hg : X.den M g.id = .bool true) :
    {S S' : List (Slot ss)} → Forall2 (fun sl sl' => sl'.2 = sl.2 ∧ ∀ M,
      X.den M sl'.1.id = .bool ((X.den M g.id).toBool && (X.den M sl.1.id).toBool)) S S' →
    {sv : List (Bool × List Val)} → SlotsDen X M S sv → SlotsDen X M S' sv
  | [], [], _, [], _ => trivial
  | (_, _) :: _, (_, _) :: _, ⟨⟨h2, hf⟩, h⟩, (_, _) :: _, ⟨hf0, hx, hS⟩ =>
    ⟨by rw [hf M, hg, hf0]; rfl, by simp only at h2; rw [h2]; exact hx, gated_on hg h hS⟩

/-- A start's request slots: none where its flag is off, its requests' where on. -/
theorem startItems_made {dx nl dt : Nat}
    (hc : collD L T (.list (.dsl .request [e])) [.dsl .request [e]] = .ok (dx, nl, dt))
    {m : MachineV T d e} (w : StartSlot L m) {st : Interning} (hf : w.flag.Valid st.tab)
    (hr : w.requests.Valid st.tab) :
    Made st (startItems dt nl w st) fun X S => SlotsValid X S ∧ ∀ M (b : Bool) (xs : List (RequestV T e)),
      X.den M w.flag.id = .bool b → (b = true → RelV L (.list (.dsl .request [e])) xs (X.den M w.requests.id)) →
      ∃ sv, SlotsDen X M S sv ∧ Holds2 (EBag L (.dsl .request [e])) (if b then xs else []) sv := by
  simp only [startItems]
  refine Made.bind' (knownSlots_made hr) fun K st1 h1 hK => ?_
  have hg := gateSlots_made (hf.le h1) (hK _ (Le.refl _)).1
  refine hg.mono fun X S hX hS => ⟨hS.1, fun M b xs hb hx => ?_⟩
  cases b with
  | false =>
    refine ⟨_, gated_off hb hS.2, ?_⟩
    simp only [Holds2, occupied, List.filterMap_map, Function.comp_def, ite_false, Bool.false_eq_true]
    rw [List.filterMap_eq_nil_iff.2 fun _ _ => rfl]
    trivial
  | true =>
    obtain ⟨dx', n', dt', sv, hc', hl, hv, hw, hh⟩ := (RelWith_list L).1 (hx rfl)
    rw [collD_coll hc] at hc'; cases hc'
    obtain rfl := collD_dtOf hc
    obtain ⟨sv', hS', hh'⟩ := SlotsDen.holds2 ((hK X (hg.le.trans hX)).2 M sv hv hl hw) hh
    exact ⟨sv', gated_on hb hS.2 hS', hh'⟩

abbrev sentList (m : MachineV T d e) {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T e)) (a : α) :
    List (Requester T × RequestV T e) :=
  (F a).map (.machine m.name ⟨m.key, κ a⟩, ·)

theorem machineStep_requests (m : MachineV T d e) (hpl : m.key.isKeyable T = true) (insts : Step.Instances m)
    (dat : d.den0 T) (tnow : Int) (ev : e.den0 T) :
    (Step.machineStep dat tnow ev m insts).2 =
      (Ty.sortBy m.key (dedupBy (Ty.semWith Dsl.base T m.key).2 (m.instances.fn (dat, ())))).flatMap
        fun k => (startedOf m insts.1 dat tnow ev k).map (.machine m.name ⟨m.key, k⟩, ·) := by
  simp only [Step.machineStep, List.flatMap_map, Ty.eqWith_eq]
  congr 1; funext k; rw [reactKey_requests m hpl]

/-- A count of one start slot: `0` where its flag is off, `W` of the element its occupied slot holds. -/
def CountOk (X : TermTable) (M : SolverModel) (L : Layout) (m : MachineV T d e) {α : Type} (κ : α → m.key.den0 T)
    (F : α → List (RequestV T e)) (W : α → Nat) (w : StartSlot L m) (c : Tm .int) : Prop :=
  (X.den M w.flag.id = .bool false → X.den M c.id = .int 0) ∧
    ∀ a, X.den M w.flag.id = .bool true → EList (L := L) m κ F a [X.den M w.key.id, X.den M w.requests.id] →
      X.den M c.id = .int (W a)

theorem count_sum {X : TermTable} (m : MachineV T d e) {α : Type} (κ : α → m.key.den0 T)
    (F : α → List (RequestV T e)) (W : α → Nat) :
    (ws : List (StartSlot L m)) → (cs : List (Tm .int)) → (sv : List (Bool × List Val)) → (E : List α) →
    SlotsDen X M (ws.map StartSlot.slot) sv → Holds2 (EList (L := L) m κ F) E sv →
    Forall2 (CountOk X M L m κ F W) ws cs → (cs.map fun c => (X.den M c.id).toInt).sum = ((E.map W).sum : Nat)
  | [], [], [], E, _, hE, _ => by
    cases E with
    | nil => rfl
    | cons _ _ => exact hE.elim
  | w :: ws, c :: cs, (b, vs) :: sv, E, ⟨hf, hvs, hS⟩, hE, ⟨hc, hcs⟩ => by
    cases b with
    | false =>
      have ih := count_sum m κ F W ws cs sv E hS (by simpa [Holds2, occupied] using hE) hcs
      simp only [List.map_cons, List.sum_cons]
      rw [hc.1 hf, ih]
      simp [Val.toInt]
    | true =>
      match E, hE with
      | a :: E, ⟨ha, hE⟩ =>
        have ih := count_sum m κ F W ws cs sv E hS hE hcs
        simp only [List.map_cons, List.sum_cons]
        rw [hc.2 a hf (by rw [← hvs] at ha; exact ha), ih]
        simp [Val.toInt]
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => h.elim
  | [], [], _ :: _, _, h, _, _ | _ :: _, _ :: _, [], _, h, _, _ => h.elim

/-- One summand of `rankBase`: `0` where its count is, and its count where its key is below `k0`. -/
def RankOk (X : TermTable) (M : SolverModel) (m : MachineV T d e) (k0 : m.key.den0 T) (p : StartSlot L m × Tm .int)
    (r : Tm .int) : Prop :=
  (X.den M p.2.id = .int 0 → X.den M r.id = .int 0) ∧
    ∀ a, RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree a) (X.den M p.1.key.id) →
      X.den M r.id = if Ty.cmp m.key a k0 = .lt then X.den M p.2.id else .int 0

theorem rank_sum {X : TermTable} (m : MachineV T d e) {α : Type} (κ : α → m.key.den0 T)
    (F : α → List (RequestV T e)) (W : α → Nat) (k0 : m.key.den0 T) :
    (all : List (StartSlot L m × Tm .int)) → (rs : List (Tm .int)) → (sv : List (Bool × List Val)) → (E : List α) →
    SlotsDen X M ((all.map (·.1)).map StartSlot.slot) sv → Holds2 (EList (L := L) m κ F) E sv →
    (∀ p ∈ all, CountOk X M L m κ F W p.1 p.2) → Forall2 (RankOk X M m k0) all rs →
    (rs.map fun r => (X.den M r.id).toInt).sum =
      ((E.map fun b => if Ty.cmp m.key (κ b) k0 = .lt then W b else 0).sum : Nat)
  | [], [], [], E, _, hE, _, _ => by
    cases E with
    | nil => rfl
    | cons _ _ => exact hE.elim
  | p :: all, r :: rs, (b, vs) :: sv, E, ⟨hf, hvs, hS⟩, hE, hc, ⟨hr, hrs⟩ => by
    have hc' := fun p' hp' => hc p' (List.mem_cons_of_mem _ hp')
    have hcp := hc p List.mem_cons_self
    cases b with
    | false =>
      have ih := rank_sum m κ F W k0 all rs sv E hS (by simpa [Holds2, occupied] using hE) hc' hrs
      simp only [List.map_cons, List.sum_cons]
      rw [hr.1 (hcp.1 hf), ih]
      simp [Val.toInt]
    | true =>
      match E, hE with
      | a :: E, ⟨ha, hE⟩ =>
        have ih := rank_sum m κ F W k0 all rs sv E hS hE hc' hrs
        have hw : EList (L := L) m κ F a [X.den M p.1.key.id, X.den M p.1.requests.id] := by
          rw [← hvs] at ha; exact ha
        have hca := hcp.2 a hf hw
        obtain ⟨zk, z, hz, hk, -⟩ := hw
        simp only [List.cons.injEq, and_true] at hz
        simp only [List.map_cons, List.sum_cons]
        rw [hr.2 (κ a) (hz.1 ▸ hk), ih]
        by_cases hlt : Ty.cmp m.key (κ a) k0 = .lt
        · simp [hlt, hca, Val.toInt]
        · simp [hlt, Val.toInt]
  | [], _ :: _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, h => h.elim
  | [], [], _ :: _, _, h, _, _, _ | _ :: _, _ :: _, [], _, h, _, _, _ => h.elim

/-- A start's base index: `n` plus the counts of the starts whose keys are below its key. -/
theorem rankBase_made (m : MachineV T d e) {ord : OrdT (L.sort m.key)} (hord : OrdOk T L m.key ord) {n : Tm .int}
    {all : List (StartSlot L m × Tm .int)} {s : StartSlot L m} {st : Interning} (hn : n.Valid st.tab)
    (hall : ∀ p ∈ all, p.1.key.Valid st.tab ∧ p.2.Valid st.tab) (hs : s.key.Valid st.tab) :
    Made st (rankBase ord n all s st) fun X r => r.Valid X ∧ ∀ M (k0 : m.key.den0 T),
      RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k0) (X.den M s.key.id) →
      ∀ {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T e)) (W : α → Nat) sv E,
      SlotsDen X M ((all.map (·.1)).map StartSlot.slot) sv → Holds2 (EList (L := L) m κ F) E sv →
      (∀ p ∈ all, CountOk X M L m κ F W p.1 p.2) →
      X.den M r.id = .int ((X.den M n.id).toInt +
        ((E.map fun b => if Ty.cmp m.key (κ b) k0 = .lt then W b else 0).sum : Nat)) := by
  simp only [rankBase]
  refine Made.bind' (B.int_made 0) fun z st1 h1 hz => ?_
  refine Made.bind' (Made.mapM (R := fun p X r => r.Valid X ∧ ∀ M k0,
      RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k0) (X.den M s.key.id) → RankOk X M m k0 p r) all
    fun p hp st' h' => ?_) fun rs st2 h2 hrs => ?_
  · obtain ⟨s', c⟩ := p
    have l' := h1.trans h'
    refine Made.bind' (hord st' s'.key s.key ((hall _ hp).1.le l') (hs.le l')) fun o st3 h3 ho => ?_
    have hi := B.ite_made (ho _ (Le.refl _)).1 ((hall _ hp).2.le (l'.trans h3)) ((hz _ (Le.refl _)).1.le (h'.trans h3))
    refine hi.mono fun X r hX hr => ⟨hr.1, fun M k0 hk0 => ⟨fun h0 => ?_, fun a ha => ?_⟩⟩
    · rw [hr.2 M, (hz X (h'.trans (h3.trans (hi.le.trans hX)))).2 M]
      simp only at h0
      split <;> simp_all
    · rw [hr.2 M, ((ho X (hi.le.trans hX)).2.2 M m.key_isStructureFree a k0 ha hk0).1,
        (hz X (h'.trans (h3.trans (hi.le.trans hX)))).2 M]
      cases Ty.cmp m.key a k0 <;> rfl
  have hv : ∀ r ∈ rs, r.Valid st2.tab := fun r hr => by
    obtain ⟨_, _, h⟩ := forall2_mem_right (hrs _ (Le.refl _)) r hr; exact h.1
  refine Made.bind' (B.sumT_made hv) fun sm st3 h3 hsm => ?_
  have ha := B.add_made (hn.le (h1.trans (h2.trans h3))) (hsm _ (Le.refl _)).1
  refine ha.mono fun X r hX hr => ⟨hr.1, fun M k0 hk0 α κ F W sv E hS hE hc => ?_⟩
  rw [hr.2 M, (hsm X (ha.le.trans hX)).2 M,
    rank_sum m κ F W k0 all rs sv E hS hE hc (forall2_imp (fun _ _ h => h.2 M k0 hk0) (hrs X (h3.trans (ha.le.trans hX))))]
  rfl

end

end Tazuna.Smt
