import Tazuna.Smt.MachineReact

/-! The effects a machine's instances start on an event, with their wire ids. The step starts them in the canonical
order of the keys, each instance's effects in list order, and gives each the next wire id: the effect at place `j` of
the list of key `k` gets the state's next id plus the number of effects of keys below `k`, plus `j`. So an effect's id
is ranked by its key and its place in its list. The start slots of the reaction (`ReactOut.starts`) have no order, so
a start slot's first id is that count, taken over every start slot with the order terms (`rankBase`); within its list
the ids run on as a reaction's do (`requestSlots`). `zipIdx_ranked` proves that numbering is the step's. -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- A start slot's effect slots: the slots of its effect list, each flag and-ed with the start slot's, so a start slot
that holds no first occurrence of a key starts nothing. -/
def startItems {L : Layout} {r e : Ty} {m : MachineV r e} (dt n : Nat) (s : StartSlot L m) :
    List (Slot [L.sort (.dsl .effect [e])]) :=
  (slotsOf (L.dtOf (.list (.dsl .effect [e]))) dt n [L.sort (.dsl .effect [e])] s.effects).map fun (f, xs) => (TTerm.share (.and s.flag f), xs)

/-- The id of a start slot's first effect: `n` plus the effects of the start slots with a key below its own, each
start slot paired with the term that counts its effects. -/
def rankBase {L : Layout} {r e : Ty} {m : MachineV r e}
    (ord : TTerm (L.sort m.key) → TTerm (L.sort m.key) → TTerm .bool × TTerm .bool) (n : TTerm .int)
    (all : List (StartSlot L m × TTerm .int)) (s : StartSlot L m) : TTerm .int :=
  TTerm.share (.add n (sumT (all.map fun (s', c) => .ite (ord s'.key s.key).1 c (.int 0))))

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {r e : Ty}

theorem sum_map_zero {α : Type} (f : α → Nat) : (l : List α) → (∀ a ∈ l, f a = 0) → (l.map f).sum = 0
  | [], _ => rfl
  | a :: l, h => by
    rw [List.map_cons, List.sum_cons, h a List.mem_cons_self, sum_map_zero f l fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- Items of distinct keys in increasing order, each with a list, numbered in order from `n0`: the item at place `j`
of the list of `a` gets `n0` plus the lengths of the lists of keys below `a`, plus `j`. -/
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

/-- Items of which no two both have a non-empty list, numbered from `n0`: each list from `n0`. -/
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

/-- Slots with each flag and-ed with a false term are all free. -/
theorem gated_off {ss : List SmtSort} {g : TTerm .bool} (hg : g.raw.denote M = .bool false) : (S : List (Slot ss)) →
    SlotsDen M (S.map fun (f, xs) => (TTerm.share (.and g f), xs)) (S.map fun (_, xs) => (false, Term.denotes M xs.raws))
  | [] => trivial
  | (_, _) :: S => ⟨by simp [Term.denote_share, Term.denote, hg, Val.toBool], rfl, gated_off hg S⟩

/-- Slots with each flag and-ed with a true term are the slots. -/
theorem gated_on {ss : List SmtSort} {g : TTerm .bool} (hg : g.raw.denote M = .bool true) :
    {S : List (Slot ss)} → {sv : List (Bool × List Val)} →
    SlotsDen M S sv → SlotsDen M (S.map fun (f, xs) => (TTerm.share (.and g f), xs)) sv
  | [], [], _ => trivial
  | (_, _) :: _, (_, _) :: _, ⟨hf, hx, h⟩ =>
    ⟨by simp [Term.denote_share, Term.denote, hg, hf, Val.toBool], hx, gated_on hg h⟩

/-- A start slot's effect slots: where the start slot is flagged and its list term denotes the effects `xs`, they hold
`xs`; elsewhere none. -/
theorem startItems_view {d nl dt : Nat} (hc : collD L (.list (.dsl .effect [e])) [.dsl .effect [e]] = .ok (d, nl, dt))
    {m : MachineV r e} (w : StartSlot L m) {b : Bool} (hf : w.flag.raw.denote M = .bool b) {xs : List (EffectV e)}
    (hx : b = true → RelV L (.list (.dsl .effect [e])) xs (w.effects.raw.denote M)) :
    ∃ sv, SlotsDen M (startItems dt nl w) sv ∧ Holds2 (EBag L (.dsl .effect [e])) (if b then xs else []) sv := by
  cases b with
  | false =>
    refine ⟨_, gated_off hf _, ?_⟩
    simp only [Holds2, occupied, List.filterMap_map, Function.comp_def, ite_false, Bool.false_eq_true]
    rw [List.filterMap_eq_nil_iff.2 fun _ _ => rfl]
    trivial
  | true =>
    obtain ⟨d', n', dt', sv, hc', hl, hv, hw, hh⟩ := hx rfl
    rw [collD_coll hc] at hc'; cases hc'
    obtain rfl := collD_dtOf hc
    have hS := slotsOf_den _ dt [L.sort (.dsl .effect [e])] w.effects sv hv hw
    rw [hl] at hS
    exact ⟨sv, gated_on hf hS, hh⟩

/-- The effects an item starts, sent by the instance of its key. -/
abbrev sentList (m : MachineV r e) {α : Type} (κ : α → m.key.den0) (F : α → List (EffectV e)) (a : α) :
    List (Requester × EffectV e) :=
  (F a).map (.machine m.name ⟨m.key, κ a⟩, ·)

/-- A machine's effects on an event: each key's, in the canonical order of the keys. -/
theorem machineStep_effects (m : MachineV r e) (hpl : m.key.plain = true) (insts : Step.Instances m)
    (recs : r.den0) (tnow : Int) (ev : e.den0) :
    (Step.machineStep T recs tnow ev m insts).2 =
      (Ty.sortBy T m.key (dedupBy (Ty.semWith Dsl.base m.key).2 (m.instances.fn (recs, ())))).flatMap
        fun k => (startedOf m insts.1 recs tnow ev k).map (.machine m.name ⟨m.key, k⟩, ·) := by
  simp only [Step.machineStep, List.flatMap_map]
  congr 1; funext k; rw [reactKey_effects m hpl]

/-- What a start slot's count term says: 0 where the start slot is not flagged, `W a` where it holds `a`. -/
def CountOk (M : Model) (L : Layout) (m : MachineV r e) {α : Type} (κ : α → m.key.den0)
    (F : α → List (EffectV e)) (W : α → Nat) (w : StartSlot L m) (c : TTerm .int) : Prop :=
  (w.flag.raw.denote M = .bool false → c.raw.denote M = .int 0) ∧
    ∀ a, w.flag.raw.denote M = .bool true → EList (L := L) m κ F a (Term.denotes M [w.key.raw, w.effects.raw]) →
      c.raw.denote M = .int (W a)

/-- The start slots' count terms sum `W` over the items. -/
theorem count_sum (m : MachineV r e) {α : Type} (κ : α → m.key.den0) (F : α → List (EffectV e))
    (W : α → Nat) (cnt : StartSlot L m → TTerm .int) :
    (ws : List (StartSlot L m)) → (sv : List (Bool × List Val)) → (E : List α) →
    SlotsDen M (ws.map StartSlot.slot) sv → Holds2 (EList (L := L) m κ F) E sv →
    (∀ w ∈ ws, CountOk M L m κ F W w (cnt w)) → (sumT (ws.map cnt)).raw.denote M = .int ((E.map W).sum)
  | [], [], E, _, hE, _ => by
    cases E with
    | nil => rfl
    | cons _ _ => exact hE.elim
  | w :: ws, (b, vs) :: sv, E, ⟨hf, hvs, hS⟩, hE, hc => by
    have hc' := fun w' hw' => hc w' (List.mem_cons_of_mem _ hw')
    cases b with
    | false =>
      have ih := count_sum m κ F W cnt ws sv E hS (by simpa [Holds2, occupied] using hE) hc'
      simp only [List.map_cons, sumT, TTerm.add, Term.denote, (hc w List.mem_cons_self).1 hf, ih, Val.toInt]
      simp
    | true =>
      match E, hE with
      | a :: E, ⟨ha, hE⟩ =>
        have ih := count_sum m κ F W cnt ws sv E hS hE hc'
        simp only [List.map_cons, sumT, TTerm.add, Term.denote, (hc w List.mem_cons_self).2 a hf
          (by rw [show Term.denotes M [w.key.raw, w.effects.raw] = vs from hvs]; exact ha), ih,
          Val.toInt, List.sum_cons]
        simp
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim

/-- The sum a start slot's base term adds: over the start slots, each one's count term where its key is below `k0`,
so `W` summed over the items with a key below `k0`. -/
theorem rank_sum (m : MachineV r e) {α : Type} (κ : α → m.key.den0) (F : α → List (EffectV e))
    (W : α → Nat) (cnt : StartSlot L m → TTerm .int)
    {ord : TTerm (L.sort m.key) → TTerm (L.sort m.key) → TTerm .bool × TTerm .bool} (hord : ordOf? L T m.key = some ord)
    {key0 : TTerm (L.sort m.key)} {k0 : m.key.den0} (hk0 : RelV L m.key (Ty.up _ m.key_data k0) (key0.raw.denote M)) :
    (ws : List (StartSlot L m)) → (sv : List (Bool × List Val)) → (E : List α) →
    SlotsDen M (ws.map StartSlot.slot) sv → Holds2 (EList (L := L) m κ F) E sv →
    (∀ w ∈ ws, CountOk M L m κ F W w (cnt w)) →
    (sumT (ws.map fun w => .ite (ord w.key key0).1 (cnt w) (.int 0))).raw.denote M =
      .int ((E.map fun b => if Ty.cmp T m.key (κ b) k0 = .lt then W b else 0).sum)
  | [], [], E, _, hE, _ => by
    cases E with
    | nil => rfl
    | cons _ _ => exact hE.elim
  | w :: ws, (b, vs) :: sv, E, ⟨hf, hvs, hS⟩, hE, hc => by
    have hc' := fun w' hw' => hc w' (List.mem_cons_of_mem _ hw')
    cases b with
    | false =>
      have ih := rank_sum m κ F W cnt hord hk0 ws sv E hS (by simpa [Holds2, occupied] using hE) hc'
      rw [List.map_cons, sumT, TTerm.add]
      simp only [Term.denote, ih]
      simp only [TTerm.ite, TTerm.int, Term.denote, (hc w List.mem_cons_self).1 hf, ite_self, Val.toInt]
      simp
    | true =>
      match E, hE with
      | a :: E, ⟨ha, hE⟩ =>
        have ih := rank_sum m κ F W cnt hord hk0 ws sv E hS hE hc'
        have hw : EList (L := L) m κ F a (Term.denotes M [w.key.raw, w.effects.raw]) := by
          rw [show Term.denotes M [w.key.raw, w.effects.raw] = vs from hvs]; exact ha
        have hca := (hc w List.mem_cons_self).2 a hf hw
        obtain ⟨zk, z, hz, hk, -⟩ := hw
        simp only [Term.denotes, List.cons.injEq, and_true] at hz
        have hlt := ordOf_rel (M := M) L T m.key w.key key0 ord hord m.key_data (κ a) k0 (hz.1 ▸ hk) hk0
        rw [List.map_cons, sumT, TTerm.add]
        simp only [Term.denote, ih]
        simp only [TTerm.ite, TTerm.int, Term.denote, hlt.1, hca, Val.toBool, Val.toInt]
        by_cases hc : Ty.cmp T m.key (κ a) k0 = .lt
        · simp [hc]
        · have : (Ty.cmp T m.key (κ a) k0 == .lt) = false := by simpa using hc
          simp [this, hc]
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => h.elim

end

end Tazuna.Smt
