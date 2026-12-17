import Tazuna.Smt.MachineReact

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

def startItems {L : Layout} {d e : Ty} {m : MachineV T d e} (dt n : Nat) (s : StartSlot L m) :
    List (Slot [L.sort (.dsl .request [e])]) :=
  gateSlots s.flag (knownSlots (L.dtOf (.list (.dsl .request [e]))) dt n [L.sort (.dsl .request [e])] s.requests)

def rankBase {L : Layout} {d e : Ty} {m : MachineV T d e}
    (ord : Term (L.sort m.key) → Term (L.sort m.key) → Term .bool × Term .bool) (n : Term .int)
    (all : List (StartSlot L m × Term .int)) (s : StartSlot L m) : Term .int :=
  Term.share (.add n (sumT (all.map fun (s', c) => .ite (ord s'.key s.key).1 c (.int 0))))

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

theorem gated_off {ss : List SmtSort} {g : Term .bool} (hg : g.denote M = .bool false) : (S : List (Slot ss)) →
    SlotsDen M (S.map fun (f, xs) => (Term.share (.and g f), xs)) (S.map fun (_, xs) => (false, SlotItems.denotes M xs))
  | [] => trivial
  | (_, _) :: S => ⟨by simp [Term.denote_share, Term.denote, hg, Val.toBool], rfl, gated_off hg S⟩

theorem gated_on {ss : List SmtSort} {g : Term .bool} (hg : g.denote M = .bool true) :
    {S : List (Slot ss)} → {sv : List (Bool × List Val)} →
    SlotsDen M S sv → SlotsDen M (S.map fun (f, xs) => (Term.share (.and g f), xs)) sv
  | [], [], _ => trivial
  | (_, _) :: _, (_, _) :: _, ⟨hf, hx, h⟩ =>
    ⟨by simp [Term.denote_share, Term.denote, hg, hf, Val.toBool], hx, gated_on hg h⟩

theorem startItems_view {dx nl dt : Nat} (hc : collD L T (.list (.dsl .request [e])) [.dsl .request [e]] = .ok (dx, nl, dt))
    {m : MachineV T d e} (w : StartSlot L m) {b : Bool} (hf : w.flag.denote M = .bool b) {xs : List (RequestV T e)}
    (hx : b = true → RelV L (.list (.dsl .request [e])) xs (w.requests.denote M)) :
    ∃ sv, SlotsDen M (startItems dt nl w) sv ∧ Holds2 (EBag L (.dsl .request [e])) (if b then xs else []) sv := by
  cases b with
  | false =>
    refine ⟨_, gated_off hf _, ?_⟩
    simp only [Holds2, occupied, List.filterMap_map, Function.comp_def, ite_false, Bool.false_eq_true]
    rw [List.filterMap_eq_nil_iff.2 fun _ _ => rfl]
    trivial
  | true =>
    obtain ⟨dx', n', dt', sv, hc', hl, hv, hw, hh⟩ := (RelWith_list L).1 (hx rfl)
    rw [collD_coll hc] at hc'; cases hc'
    obtain rfl := collD_dtOf hc
    have hS := slotsOf_den _ dt [L.sort (.dsl .request [e])] w.requests sv hv hw
    rw [hl] at hS
    obtain ⟨sv, hS, hh⟩ := (knownSlots_agree _ _ _ _ rfl).holds2 ⟨sv, hS, hh⟩
    exact ⟨sv, gated_on hf hS, hh⟩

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

def CountOk (M : SolverModel) (L : Layout) (m : MachineV T d e) {α : Type} (κ : α → m.key.den0 T)
    (F : α → List (RequestV T e)) (W : α → Nat) (w : StartSlot L m) (c : Term .int) : Prop :=
  (w.flag.denote M = .bool false → c.denote M = .int 0) ∧
    ∀ a, w.flag.denote M = .bool true → EList (L := L) m κ F a ([w.key.denote M, w.requests.denote M]) →
      c.denote M = .int (W a)

theorem count_sum (m : MachineV T d e) {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T e))
    (W : α → Nat) (cnt : StartSlot L m → Term .int) :
    (ws : List (StartSlot L m)) → (sv : List (Bool × List Val)) → (E : List α) →
    SlotsDen M (ws.map StartSlot.slot) sv → Holds2 (EList (L := L) m κ F) E sv →
    (∀ w ∈ ws, CountOk M L m κ F W w (cnt w)) → (sumT (ws.map cnt)).denote M = .int ((E.map W).sum)
  | [], [], E, _, hE, _ => by
    cases E with
    | nil => rfl
    | cons _ _ => exact hE.elim
  | w :: ws, (b, vs) :: sv, E, ⟨hf, hvs, hS⟩, hE, hc => by
    have hc' := fun w' hw' => hc w' (List.mem_cons_of_mem _ hw')
    cases b with
    | false =>
      have ih := count_sum m κ F W cnt ws sv E hS (by simpa [Holds2, occupied] using hE) hc'
      simp only [List.map_cons, sumT, Term.denote, (hc w List.mem_cons_self).1 hf, ih, Val.toInt]
      simp
    | true =>
      match E, hE with
      | a :: E, ⟨ha, hE⟩ =>
        have ih := count_sum m κ F W cnt ws sv E hS hE hc'
        simp only [List.map_cons, sumT, Term.denote, (hc w List.mem_cons_self).2 a hf
          (by rw [show [w.key.denote M, w.requests.denote M] = vs from hvs]; exact ha), ih,
          Val.toInt, List.sum_cons]
        simp
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim

theorem rank_sum (m : MachineV T d e) {α : Type} (κ : α → m.key.den0 T) (F : α → List (RequestV T e))
    (W : α → Nat) (cnt : StartSlot L m → Term .int)
    {ord : Term (L.sort m.key) → Term (L.sort m.key) → Term .bool × Term .bool} (hord : ordOf? L T m.key = some ord)
    {key0 : Term (L.sort m.key)} {k0 : m.key.den0 T} (hk0 : RelV (T := T) L m.key (Ty.up _ m.key_isStructureFree k0) (key0.denote M)) :
    (ws : List (StartSlot L m)) → (sv : List (Bool × List Val)) → (E : List α) →
    SlotsDen M (ws.map StartSlot.slot) sv → Holds2 (EList (L := L) m κ F) E sv →
    (∀ w ∈ ws, CountOk M L m κ F W w (cnt w)) →
    (sumT (ws.map fun w => .ite (ord w.key key0).1 (cnt w) (.int 0))).denote M =
      .int ((E.map fun b => if Ty.cmp m.key (κ b) k0 = .lt then W b else 0).sum)
  | [], [], E, _, hE, _ => by
    cases E with
    | nil => rfl
    | cons _ _ => exact hE.elim
  | w :: ws, (b, vs) :: sv, E, ⟨hf, hvs, hS⟩, hE, hc => by
    have hc' := fun w' hw' => hc w' (List.mem_cons_of_mem _ hw')
    cases b with
    | false =>
      have ih := rank_sum m κ F W cnt hord hk0 ws sv E hS (by simpa [Holds2, occupied] using hE) hc'
      rw [List.map_cons, sumT]
      simp only [Term.denote, ih]
      simp only [(hc w List.mem_cons_self).1 hf, ite_self, Val.toInt]
      simp
    | true =>
      match E, hE with
      | a :: E, ⟨ha, hE⟩ =>
        have ih := rank_sum m κ F W cnt hord hk0 ws sv E hS hE hc'
        have hw : EList (L := L) m κ F a ([w.key.denote M, w.requests.denote M]) := by
          rw [show [w.key.denote M, w.requests.denote M] = vs from hvs]; exact ha
        have hca := (hc w List.mem_cons_self).2 a hf hw
        obtain ⟨zk, z, hz, hk, -⟩ := hw
        simp only [List.cons.injEq, and_true] at hz
        have hlt := ordOf_rel (M := M) L m.key w.key key0 ord hord m.key_isStructureFree (κ a) k0 (hz.1 ▸ hk) hk0
        rw [List.map_cons, sumT]
        simp only [Term.denote, ih]
        simp only [hlt.1, hca, Val.toBool, Val.toInt]
        by_cases hc : Ty.cmp m.key (κ a) k0 = .lt
        · simp [hc]
        · have : (Ty.cmp m.key (κ a) k0 == .lt) = false := by simpa using hc
          simp [this, hc]
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim

end

end Tazuna.Smt
