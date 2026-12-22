import Tazuna.Smt.MachineReact

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

/-- A start slot in `t`. -/
abbrev StartIn (L : Layout) {d e : Ty} (m : MachineV T d e) := In (SlotOf (StartSlot.slot (L := L) (m := m)))

namespace StartIn
variable {L : Layout} {d e : Ty} {m : MachineV T d e} {t : TermTable}

@[inline] def flag (s : StartIn L m t) : TmIn t .bool := ⟨s.val.flag.id, s.valid.1⟩
@[inline] def key (s : StartIn L m t) : TmIn t (L.sort m.key) := ⟨s.val.key.id, s.valid.2.1⟩
@[inline] def requests (s : StartIn L m t) : TmIn t (L.sort (.list (.dsl .request [e]))) :=
  ⟨s.val.requests.id, s.valid.2.2.1⟩

end StartIn

/-- A start's request slots, each flag also requiring the start's. -/
def startItems {L : Layout} {d e : Ty} {m : MachineV T d e} (dt n : Nat) {t : TermTable} (s : StartIn L m t) :
    Grown t (SlotsIn · [L.sort (.dsl .request [e])]) :=
  (G.knownSlots (L.dtOf (.list (.dsl .request [e]))) dt n [L.sort (.dsl .request [e])] s.requests).bind fun h S =>
  G.gateSlots (s.flag.lift h) S

/-- Start slots, each with a count, in `t`. -/
abbrev CountsIn (L : Layout) {d e : Ty} (m : MachineV T d e) :=
  In (AllIn (BothIn (SlotOf (StartSlot.slot (L := L) (m := m))) (@Tm.Valid .int)))

/-- `n` plus the counts of the starts of `all` whose keys are below `key`. -/
def rankBase {L : Layout} {d e : Ty} {m : MachineV T d e} (mc : MachineChecks L m) {t : TermTable} (n : TmIn t .int)
    (all : CountsIn L m t) (key : TmIn t (L.sort m.key)) : Grown t (TmIn · .int) :=
  (G.int 0).bind fun h1 z =>
  (G.mapT TmIn.plain all.val fun h p hp =>
    have hv := all.valid p hp
    have l := h1.trans h
    (mc.keyLt ⟨p.1.key.id, hv.1.2.1.le l⟩ (key.lift l)).bind fun h' lt =>
    G.ite lt ⟨p.2.id, hv.2.le (l.trans h')⟩ (z.lift (h.trans h'))).bind fun h2 cs =>
  (G.sumT cs).bind fun h3 c => G.add (n.lift (h1.trans (h2.trans h3))) c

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

/-- The slots of a list's term hold the list's items. -/
theorem _root_.Tazuna.Smt.G.knownList_keeps {a : Ty} {dx nl dt : Nat} (hc : collD L T (.list a) [a] = .ok (dx, nl, dt))
    {t : TermTable} (l : TmIn t (L.sort (.list a))) :
    (G.knownSlots (L.dtOf (.list a)) dt nl [L.sort a] l).Keeps fun X S => ∀ M (xs : List (a.den T)),
      RelV L (.list a) xs (X.den M l.id) → ∃ sv, SlotsDen X M S.val sv ∧ Holds2 (EBag L a) xs sv :=
  fun X hX M xs hx => by
    obtain ⟨dx', n', dt', sv, hc', hl, hv, hw, hh⟩ := (RelWith_list L).1 hx
    rw [collD_coll hc] at hc'; cases hc'
    obtain rfl := collD_dtOf hc
    exact SlotsDen.holds2 (G.knownSlots_keeps _ X hX M sv hv hl hw) hh

/-- A start's request slots: none where its flag is off, its requests' where on. -/
theorem startItems_keeps {dx nl dt : Nat}
    (hc : collD L T (.list (.dsl .request [e])) [.dsl .request [e]] = .ok (dx, nl, dt))
    {m : MachineV T d e} {t : TermTable} (w : StartIn L m t) :
    (startItems dt nl w).Keeps fun X S => ∀ M (b : Bool) (xs : List (RequestV T e)),
      X.den M w.val.flag.id = .bool b →
      (b = true → RelV L (.list (.dsl .request [e])) xs (X.den M w.val.requests.id)) →
      ∃ sv, SlotsDen X M S.val sv ∧ Holds2 (EBag L (.dsl .request [e])) (if b then xs else []) sv := by
  unfold startItems
  refine .bind (G.knownList_keeps hc _) fun h1 K hK => (G.gateSlots_keeps _ _).mono fun X hX hS M b xs hb hx => ?_
  cases b with
  | false =>
    refine ⟨_, gate_false hb hS, ?_⟩
    simp only [Holds2, occupied, List.filterMap_map, Function.comp_def, ite_false, Bool.false_eq_true]
    rw [List.filterMap_eq_nil_iff.2 fun _ _ => rfl]
    trivial
  | true =>
    obtain ⟨sv', hS', hh'⟩ := hK X ((Grown.le _).trans hX) M xs (hx rfl)
    exact ⟨sv', gate_true hb hS hS', hh'⟩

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
theorem rankBase_keeps {m : MachineV T d e} (mc : MachineChecks L m) {t : TermTable} (n : TmIn t .int)
    (all : CountsIn L m t) (key : TmIn t (L.sort m.key)) :
    (rankBase mc n all key).Keeps fun X r => ∀ M (k0 : m.key.den0 T),
      RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k0) (X.den M key.id) →
      ∀ {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T e)) (W : α → Nat) sv E,
      SlotsDen X M ((all.val.map (·.1)).map StartSlot.slot) sv → Holds2 (EList (L := L) m κ F) E sv →
      (∀ p ∈ all.val, CountOk X M L m κ F W p.1 p.2) →
      X.den M r.id = .int ((X.den M n.id).toInt +
        ((E.map fun b => if Ty.cmp m.key (κ b) k0 = .lt then W b else 0).sum : Nat)) := by
  unfold rankBase
  refine .bind (G.int_keeps 0) fun h1 z hz => ?_
  refine .bind (G.mapT_keeps (R := fun p X r => ∀ M k0,
      RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k0) (X.den M key.id) → RankOk X M m k0 p r) _ _
    fun p hp _ h => ?_) fun h2 rs hrs => ?_
  · refine .bind (mc.keyLt_keeps _ _) fun h' lt hlt X hX M k0 hk0 => ?_
    have l := (Grown.le _).trans hX
    have hr := G.ite_keeps _ _ _ X hX M
    have hz' : X.den M z.id = .int 0 := hz X (h.trans (h'.trans l)) M
    simp only [TmIn.lift_id, hz'] at hr
    refine ⟨fun h0 => ?_, fun a ha => ?_⟩
    · refine hr.trans ?_; rw [h0]; split <;> rfl
    · refine hr.trans ?_; rw [hlt X l M a k0 ha hk0]
      cases Ty.cmp m.key a k0 <;> rfl
  refine .bind (G.sumT_keeps _) fun h3 sm hsm X hX M k0 hk0 α κ F W sv E hS hE hc => ?_
  have l := (Grown.le _).trans hX
  rw [G.add_keeps _ _ X hX M, hsm X l M,
    rank_sum m κ F W k0 all.val rs.val sv E hS hE hc (forall2_imp (fun _ _ h => h M k0 hk0) (hrs X (h3.trans l)))]
  rfl

end

end Tazuna.Smt
