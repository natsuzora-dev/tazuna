import Tazuna.Smt.State
import Tazuna.Smt.CodeInjective
import Tazuna.Semantics.Run

/-! Which names a stored value holds, as a term: every fresh id it holds was made before the counter `n`, and so was
every counter it holds (`namesT`). A state on valid inputs holds no other names (`Step.StateSupp`), which the
semantics says as "the value relates to itself under the renaming that keeps exactly the counters below `n`", so the
term is exact against that relation (`names_iff`). The step and commute questions assume it of their symbolic state's
records and instance tables (`namesStateT`), as the step questions assume the wire-id invariant. -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable (L : Layout) (n : TTerm .int)

mutual
/-- Every fresh id and counter the value `x` of type `t` holds is below `n`; none for a type without a code. -/
def namesT : (t : Ty) → TTerm (L.sort t) → Option (TTerm .bool)
  | .int, _ | .str, _ | .point _, _ | .bool, _ | .span, _ => some tt
  | .dsl .fresh _, x => some (.lt x n)
  | .id, x => (L.find? .id).map fun _ =>
      .or (.not (TTerm.is (L.dtOf .id) 0 x)) (.lt (TTerm.sel (s := .int) (L.dtOf .id) 0 0 x) n)
  | .adt i a vs, x => (L.find? (.adt i a vs)).bind fun _ => namesAlts (L.dtOf (.adt i a vs)) 0 vs x
  | .tuple ts, x => (L.find? (.tuple ts)).bind fun _ => namesFields (L.dtOf (.tuple ts)) 0 ts x 0
  | .bag t, x => match L.coll? (.bag t) [t] with
    | some (_, m, dt) =>
      ((slotsOf (L.dtOf (.bag t)) dt m [L.sort t] x).mapM fun sl => (namesT t sl.2.1).map (TTerm.or (.not sl.1) ·)).map allT
    | none => none
  | .list t, x => match L.coll? (.list t) [t] with
    | some (_, m, dt) =>
      ((slotsOf (L.dtOf (.list t)) dt m [L.sort t] x).mapM fun sl => (namesT t sl.2.1).map (TTerm.or (.not sl.1) ·)).map allT
    | none => none
  | .table k w, x => match L.coll? (.table k w) [k, w] with
    | some (_, m, dt) =>
      ((slotsOf (L.dtOf (.table k w)) dt m [L.sort k, L.sort w] x).mapM fun sl => ((namesT k sl.2.1).bind fun ck =>
        (namesT w sl.2.2.1).map fun cw => TTerm.and ck cw).map (TTerm.or (.not sl.1) ·)).map allT
    | none => none
  | _, _ => none
/-- The fields' names, from field `j` of constructor `k` of datatype `d`. -/
def namesFields (d k : Nat) : List Ty → TTerm (.dt d) → Nat → Option (TTerm .bool)
  | [], _, _ => some tt
  | t :: ts, x, j => (namesT t (.sel d k j x)).bind fun c => (namesFields d k ts x (j + 1)).map (.and c)
/-- The names of whichever constructor, from `k`, built `x`. -/
def namesAlts (d : Nat) : Nat → List (List Ty) → TTerm (.dt d) → Option (TTerm .bool)
  | _, [], _ => some tt
  | k, fs :: vs, x => (namesFields d k fs x 0).bind fun c => (namesAlts d (k + 1) vs x).map (.ite (TTerm.is d k x) c)
end

end

section
variable {M : Model} {L : Layout} {N : Nat}

/-- A relation whose related values relate to themselves holds of a list against itself as a multiset exactly when it
holds of each item against itself. -/
theorem multi_self_iff {α : Type} {r : α → α → Prop} (hs : ∀ a b, r a b → r a a) {xs : List α} :
    Multi r xs xs ↔ ∀ y ∈ xs, r y y :=
  ⟨fun ⟨_, h, _⟩ y hy => let ⟨_, _, hz⟩ := forall2_mem_left h y hy; hs _ _ hz,
    fun h => Multi.of_forall2 (forall2_refl_of h)⟩

/-- Values related under the renaming that keeps the counters below `N` each relate to themselves. -/
theorem relV_self_below {t : Ty} (hc : t.comparable = true) {x y : t.den} (h : Ty.relV (PartialBijection.below N) t x y) :
    Ty.relV (PartialBijection.below N) t x x := by
  have hd := Ty.isData_of_comparable t hc
  have h0 := Ty.self_of_below (PartialBijection.below_fixes N) t hc (Ty.rel0_down hd h)
  have h1 := Ty.relV_up_of hd h0
  rwa [Ty.up_down] at h1

/-- The slot-wise part of the names: where the slots hold the items `ys`, a term per slot that holds when the slot is
free or the item `R` holds of has its names below. -/
theorem slots_names {α : Type} {ss : List SmtSort} {g : SlotItems ss → Option (TTerm .bool)} {E : α → List Val → Prop}
    {R : α → Prop}
    (hg : ∀ (xs : SlotItems ss) c y, g xs = some c → E y (Term.denotes M xs.raws) → (Holds M c ↔ R y)) :
    (S : List (Slot ss)) → (sv : List (Bool × List Val)) → SlotsDen M S sv → (ys : List α) → Holds2 E ys sv →
    (cs : List (TTerm .bool)) → S.mapM (fun sl : Slot ss => (g sl.2).map (TTerm.or (.not sl.1) ·)) = some cs →
    (Holds M (allT cs) ↔ ∀ y ∈ ys, R y)
  | [], [], _, ys, hy, cs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    cases ys with
    | nil => simp [Holds, allT, Term.denote, Val.toBool]
    | cons => exact hy.elim
  | (f, xs) :: S, (b, vs) :: sv, ⟨hf, hxs, hS⟩, ys, hy, cs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨c0, h0, cs', hcs, rfl⟩ := h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h0
    simp only [allT]
    rw [holds_and, holds_or_not f c b hf]
    cases b with
    | false =>
      rw [slots_names hg S sv hS ys (by simpa [Holds2, occupied] using hy) cs' hcs]
      simp
    | true =>
      match ys, hy with
      | y :: ys, ⟨hy1, hy2⟩ =>
        rw [slots_names hg S sv hS ys hy2 cs' hcs, hg xs c y hc (hxs ▸ hy1)]
        simp
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => h.elim

variable {n : TTerm .int}

theorem holds_lt (hn : n.raw.denote M = .int (N : Int)) {x : TTerm .int} {a : Nat} (hx : x.raw.denote M = .int (a : Int)) :
    Holds M (.lt x n) ↔ a < N := by
  simp [Holds, Term.denote, hx, hn, Val.toBool, Val.toInt]

mutual
/-- The names term holds exactly when the value relates to itself under the renaming that keeps exactly the counters
below `N`, that is, when every fresh id and counter it holds is below `N`. -/
theorem names_iff (hn : n.raw.denote M = .int (N : Int)) : (t : Ty) → t.comparable = true → (x : TTerm (L.sort t)) →
    (c : TTerm .bool) → namesT L n t x = some c → {v : t.den} → RelV L t v (x.raw.denote M) → (Holds M c ↔ Ty.relV (PartialBijection.below N) t v v)
  | .int, _, _, c, h, _, _ | .str, _, _, c, h, _, _ | .span, _, _, c, h, _, _ | .bool, _, _, c, h, _, _ => by
    simp only [namesT, Option.some.injEq] at h
    subst h
    exact iff_of_true holds_tt rfl
  | .point _, _, _, c, h, _, _ => by
    simp only [namesT, Option.some.injEq] at h
    subst h
    exact iff_of_true holds_tt (PartialBijection.point_of_eq rfl)
  | .dsl k _, hc, x, c, h, v, hx => by
    cases k <;> simp [Ty.comparable] at hc
    simp only [namesT, Option.some.injEq] at h
    subst h
    change _ = Val.int (Int.ofNat v) at hx
    rw [holds_lt hn (a := v) hx]
    exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  | .id, _, x, c, h, v, ⟨d, _, hf, hx⟩ => by
    simp only [namesT, hf, Option.map_some, Option.some.injEq] at h
    subst h
    cases v with
    | named s =>
      refine iff_of_true ?_ (.inl ⟨s, rfl, rfl⟩)
      simp [Holds, Term.denote, hx, idVal, Val.toBool, Layout.dtOf_eq hf]
    | fresh c i =>
      have hsel : (TTerm.sel (s := .int) (L.dtOf .id) 0 0 x).raw.denote M = .int (c : Int) := by
        simp [Term.denote, hx, idVal, Layout.dtOf_eq hf]
      have hl : Holds M (.or (.not (.is (L.dtOf .id) 0 x)) (.lt (.sel (L.dtOf .id) 0 0 x) n)) ↔
          Holds M (.lt (.sel (L.dtOf .id) 0 0 x) n) := by
        simp [Holds, Term.denote, hx, idVal, Val.toBool, Layout.dtOf_eq hf]
      rw [hl, holds_lt hn hsel]
      constructor
      · intro h; exact .inr ⟨c, c, i, ⟨rfl, h⟩, rfl, rfl⟩
      · rintro (⟨_, h, -⟩ | ⟨c', c'', i', ⟨rfl, h⟩, e, -⟩)
        · cases h
        · cases e; exact h
  | .adt _ _ vs, hc, x, c, h, v, ⟨d, _, hf, hx⟩ => by
    simp only [namesT, hf, Option.bind_some] at h
    have e := Layout.dtOf_eq hf
    subst e
    exact namesAlts_iff hn _ 0 vs hc x c h hx
  | .tuple ts, hc, x, c, h, v, ⟨d, _, vals, hf, hx, hvs⟩ => by
    simp only [namesT, hf, Option.bind_some] at h
    have e := Layout.dtOf_eq hf
    subst e
    exact namesFields_iff hn _ 0 ts hc x vals hx 0 c h (by simpa using hvs)
  | .bag t, hc, x, c, h, v, ⟨d, m, dt, sv, hco, hm, hx, hw, ys, hp, hh⟩ => by
    simp only [namesT, hco] at h
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.1 h
    subst hm
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hco).1
    subst e
    have hS := slotsOf_den _ dt [L.sort t] x sv hx hw
    rw [slots_names (g := fun xs : SlotItems [L.sort t] => namesT L n t xs.1) (fun xs c' y hc' ⟨z, hz, hyz⟩ => by
        obtain ⟨x0, rfl, hx0⟩ := singleton_terms hz
        exact names_iff hn t hc x0 c' hc' (hx0 ▸ hyz)) _ sv hS ys hh cs hcs]
    refine Iff.trans ?_ (multi_self_iff (r := Ty.relV (PartialBijection.below N) t) (fun _ _ h => relV_self_below (t := t) hc h)
      (xs := v)).symm
    exact ⟨fun h y hy => h y (hp.mem_iff.2 hy), fun h y hy => h y (hp.mem_iff.1 hy)⟩
  | .list t, hc, x, c, h, v, ⟨d, m, dt, sv, hco, hm, hx, hw, hh⟩ => by
    simp only [namesT, hco] at h
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.1 h
    subst hm
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hco).1
    subst e
    have hS := slotsOf_den _ dt [L.sort t] x sv hx hw
    rw [slots_names (g := fun xs : SlotItems [L.sort t] => namesT L n t xs.1) (fun xs c' y hc' ⟨z, hz, hyz⟩ => by
        obtain ⟨x0, rfl, hx0⟩ := singleton_terms hz
        exact names_iff hn t hc x0 c' hc' (hx0 ▸ hyz)) _ sv hS v hh cs hcs]
    exact ⟨forall2_refl_of, forall2_self⟩
  | .table k w, hc, x, c, h, v, ⟨d, m, dt, sv, hco, hm, hx, hw, ys, hp, hh⟩ => by
    simp only [Ty.comparable, Bool.and_eq_true] at hc
    simp only [namesT, hco] at h
    obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.1 h
    subst hm
    have e := Layout.dtOf_eq (Layout.coll?_eq.1 hco).1
    subst e
    have hS := slotsOf_den _ dt [L.sort k, L.sort w] x sv hx hw
    rw [slots_names (g := fun xs : SlotItems [L.sort k, L.sort w] => (namesT L n k xs.1).bind fun ck =>
        (namesT L n w xs.2.1).map fun cw => TTerm.and ck cw)
      (R := fun e => Ty.relV (PartialBijection.below N) k e.1 e.1 ∧ Ty.relV (PartialBijection.below N) w e.2 e.2)
      (fun xs c' e hc' ⟨zk, zv, hz, hk, hv⟩ => by
        obtain ⟨x0, x1, rfl, hx0, hx1⟩ := pair_terms hz
        obtain ⟨ck, hck, hc'⟩ := Option.bind_eq_some_iff.1 hc'
        obtain ⟨cw, hcw, rfl⟩ := Option.map_eq_some_iff.1 hc'
        rw [holds_and, names_iff hn k hc.1 x0 ck hck (hx0 ▸ hk), names_iff hn w hc.2 x1 cw hcw (hx1 ▸ hv)])
      _ sv hS ys hh cs hcs]
    refine Iff.trans ?_ (multi_self_iff
      (r := fun (e e' : k.den × w.den) => Ty.relV (PartialBijection.below N) k e.1 e'.1 ∧ Ty.relV (PartialBijection.below N) w e.2 e'.2)
      (fun _ _ h => ⟨relV_self_below (t := k) hc.1 h.1, relV_self_below (t := w) hc.2 h.2⟩)
      (xs := v.1)).symm
    exact ⟨fun h y hy => h y (hp.mem_iff.2 hy), fun h y hy => h y (hp.mem_iff.1 hy)⟩
  | .fn .., hc, _, _, _, _, _ | .param _, _, _, _, _, _, hx => by first | simp [Ty.comparable] at hc | exact hx.elim
theorem namesFields_iff (hn : n.raw.denote M = .int (N : Int)) (d k : Nat) : (ts : List Ty) →
    Ty.comparables ts = true → (x : TTerm (.dt d)) → (vs : List Val) → x.raw.denote M = .ctor d k vs → (j : Nat) →
    (c : TTerm .bool) → namesFields L n d k ts x j = some c → {v : Ty.dens ts} → RelVs L ts v (vs.drop j) →
    (Holds M c ↔ Ty.relsWith Dsl.val (Dsl.relV (PartialBijection.below N)) (PartialBijection.below N) ts v v)
  | [], _, x, vs, hx, j, c, h, _, _ => by
    simp only [namesFields, Option.some.injEq] at h
    subst h
    exact iff_of_true holds_tt trivial
  | t :: ts, hc, x, vs, hx, j, c, h, (v, vr), ⟨w, ws, hd, hw, hws⟩ => by
    simp only [Ty.comparables, Bool.and_eq_true] at hc
    have hj : vs[j]? = some w := by
      have := List.getElem?_drop (xs := vs) (i := j) (j := 0); rw [hd] at this; simpa using this.symm
    have hj1 : vs.drop (j + 1) = ws := by rw [← List.drop_drop, hd]; rfl
    obtain ⟨c1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c2, h2, rfl⟩ := Option.map_eq_some_iff.1 h
    have hsel : (TTerm.sel (s := L.sort t) d k j x).raw.denote M = w := by simp [sel_ctor j hx, hj]
    rw [holds_and, names_iff hn t hc.1 _ c1 h1 (hsel ▸ hw),
      namesFields_iff hn d k ts hc.2 x vs hx (j + 1) c2 h2 (hj1 ▸ hws)]
    rfl
theorem namesAlts_iff (hn : n.raw.denote M = .int (N : Int)) (d : Nat) : (k : Nat) → (vs : List (List Ty)) →
    Ty.comparabless vs = true → (x : TTerm (.dt d)) → (c : TTerm .bool) → namesAlts L n d k vs x = some c →
    {v : Ty.alts vs} → RelAlts L d k vs v (x.raw.denote M) →
    (Holds M c ↔ Ty.relAltsWith Dsl.val (Dsl.relV (PartialBijection.below N)) (PartialBijection.below N) vs v v)
  | k, fs :: vs, hc, x, c, h, .inl v, ⟨vals, hx, hvs⟩ => by
    simp only [Ty.comparabless, Bool.and_eq_true] at hc
    obtain ⟨c1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c2, h2, rfl⟩ := Option.map_eq_some_iff.1 h
    have hl : Holds M (.ite (TTerm.is d k x) c1 c2) ↔ Holds M c1 := by simp [Holds, Term.denote, hx, Val.toBool]
    rw [hl]
    exact namesFields_iff hn d k fs hc.1 x vals hx 0 c1 h1 (by simpa using hvs)
  | k, _ :: vs, hc, x, c, h, .inr v, hv => by
    simp only [Ty.comparabless, Bool.and_eq_true] at hc
    obtain ⟨c1, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c2, h2, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨j, _, hx, hj⟩ := relAlts_index d (k + 1) vs v _ hv
    have hl : Holds M (.ite (TTerm.is d k x) c1 c2) ↔ Holds M c2 := by
      simp [Holds, Term.denote, hx, Val.toBool, show j ≠ k by omega]
    rw [hl]
    exact namesAlts_iff hn d (k + 1) vs hc.2 x c2 h2 hv
end

/-- `names_iff` for stored data. -/
theorem names_rel0 (hn : n.raw.denote M = .int (N : Int)) {t : Ty} (hc : t.comparable = true) {x : TTerm (L.sort t)}
    {c : TTerm .bool} (h : namesT L n t x = some c) {v : t.den0}
    (hv : RelV L t (Ty.up t (Ty.isData_of_comparable t hc) v) (x.raw.denote M)) :
    Holds M c ↔ Ty.rel0 (PartialBijection.below N) t v v :=
  (names_iff hn t hc x c h hv).trans (Ty.relV_up t _ v v)

end

section
variable (L : Layout) (n : TTerm .int)

/-- Every machine's instance table holds only names below `n`. -/
def namesMachinesT {r e : Ty} : (ms : List (MachineV r e)) → PerMachine (fun m => TTerm (L.sort m.table)) ms → Option (TTerm .bool)
  | [], .nil => some tt
  | m :: ms, .cons x xs => (namesT L n m.table x).bind fun c => (namesMachinesT ms xs).map (.and c)

/-- The symbolic state's records and instance tables hold only names below its counter. Pending requests are not
read: their table's keys are wire ids. -/
def namesStateT {v : ServiceV} {shs : List (PendingShape v.event)} (S : SymState L v shs) : Option (TTerm .bool) :=
  (namesT L S.fresh v.records S.records).bind fun c => (namesMachinesT L S.fresh v.machines S.machines).map (.and c)

/-- Every pending request's entry holds only names below `n`: its requester's key, its input and its kept functions'
captured values. The table's keys are wire ids, which the counter does not bound. -/
def namesPendingT {e : Ty} (shs : List (PendingShape e)) (n : TTerm .int) (pending : TTerm (L.sort (pendingTable shs))) : Option (TTerm .bool) :=
  match L.coll? (pendingTable shs) [.dsl .fresh [], pendingEntry shs] with
  | some (_, m, dt) =>
    ((slotsOf (L.dtOf (pendingTable shs)) dt m [.int, L.sort (pendingEntry shs)] pending).mapM fun sl =>
      (namesT L n (pendingEntry shs) sl.2.2.1).map (TTerm.or (.not sl.1) ·)).map allT
  | none => none

end

/-- The pending names term holds exactly when every entry relates to itself under the renaming that keeps exactly
the counters below `N`. -/
theorem namesPending_iff {M : Model} {L : Layout} {N : Nat} {n : TTerm .int} (hn : n.raw.denote M = .int (N : Int)) {e : Ty}
    {shs : List (PendingShape e)} (hc : (pendingEntry shs).comparable = true) {pending : TTerm (L.sort (pendingTable shs))} {c : TTerm .bool}
    (h : namesPendingT L shs n pending = some c) {tbl : (pendingTable shs).den}
    (hr : RelV L (pendingTable shs) tbl (pending.raw.denote M)) :
    Holds M c ↔ ∀ y ∈ tbl.1, Ty.relV (PartialBijection.below N) (pendingEntry shs) y.2 y.2 := by
  obtain ⟨d, m, dt, sv, hco, hm, hx, hw, ys, hp, hh⟩ := hr
  simp only [namesPendingT, pendingTable] at h hco
  rw [hco] at h
  dsimp only at h
  obtain ⟨cs, hcs, rfl⟩ := Option.map_eq_some_iff.1 h
  subst hm
  have e := Layout.dtOf_eq (Layout.coll?_eq.1 hco).1; subst e
  have hS := slotsOf_den _ dt [.int, L.sort (pendingEntry shs)] pending sv hx hw
  rw [slots_names (g := fun xs : SlotItems [.int, L.sort (pendingEntry shs)] => namesT L n (pendingEntry shs) xs.2.1)
    (R := fun y => Ty.relV (PartialBijection.below N) (pendingEntry shs) y.2 y.2)
    (fun xs c' y hc' ⟨zk, zv, hz, _, hv⟩ => by
      obtain ⟨x0, x1, rfl, -, hx1⟩ := pair_terms hz
      exact names_iff hn _ hc x1 c' hc' (hx1 ▸ hv)) _ sv hS ys hh cs hcs]
  exact ⟨fun h y hy => h y (hp.mem_iff.2 hy), fun h y hy => h y (hp.mem_iff.1 hy)⟩

section
variable {M : Model} {L : Layout} {T : List TypeDecl} {N : Nat} {r e : Ty}

theorem instance_self {m : MachineV r e} (hk : m.key.comparable = true) (hs : m.state.comparable = true)
    {i j : Step.Instance m} (h : Step.Instance.Rel (PartialBijection.below N) i j) : Step.Instance.Rel (PartialBijection.below N) i i := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨Ty.self_of_below (PartialBijection.below_fixes N) _ hk h1, Ty.self_of_below (PartialBijection.below_fixes N) _ hs h2⟩

/-- A table whose instances keep their names below `N` keeps them itself. -/
theorem table_self {m : MachineV r e} (hk : m.key.comparable = true) (hs : m.state.comparable = true)
    (tbl : m.table.den0) (h : Step.Insts.Rel (PartialBijection.below N) (instancesIn T m tbl) (instancesIn T m tbl)) :
    Ty.rel0 (PartialBijection.below N) m.table tbl tbl := by
  have hi := (multi_self_iff (fun _ _ h => instance_self hk hs h)).1 h
  refine Multi.of_forall2 (forall2_refl_of fun e he => ?_)
  obtain ⟨h1, h2⟩ := hi (instOf m e.1 e.2) (List.mem_mergeSort.2 (List.mem_map_of_mem he))
  exact ⟨h1, h2⟩

variable {n : TTerm .int} {v : ServiceV} (hn : n.raw.denote M = .int (N : Int))
include hn

/-- Instances whose names are below `N` make the tables' names term hold. -/
theorem machines_names : (ms : List (MachineV v.records v.event)) →
    (∀ m ∈ ms, m.key.comparable = true ∧ m.state.comparable = true) →
    (xs : PerMachine (fun m => TTerm (L.sort m.table)) ms) → (sms : Step.Machines ms) → MachinesRel M L T ms xs sms →
    Step.Machines.Rel (PartialBijection.below N) sms sms → {c : TTerm .bool} → namesMachinesT L n ms xs = some c → Holds M c
  | [], _, .nil, .nil, _, _, c, h => by
    simp only [namesMachinesT, Option.some.injEq] at h
    subst h
    exact holds_tt
  | m :: ms, hc, .cons x xs, .cons insts sms, ⟨⟨tbl, ht, hi⟩, hr⟩, ⟨hrel, hrels⟩, c, h => by
    obtain ⟨c1, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨c2, h2, rfl⟩ := Option.map_eq_some_iff.1 h
    have hm := hc m (List.mem_cons_self ..)
    have htc : m.table.comparable = true := by
      simp only [MachineV.table, Ty.comparable, Bool.and_eq_true]
      exact ⟨hm.1, hm.2⟩
    subst hi
    rw [holds_and]
    exact ⟨(names_rel0 hn htc h1 ht).2 (table_self hm.1 hm.2 tbl hrel),
      machines_names ms (fun m' hm' => hc m' (List.mem_cons_of_mem _ hm')) xs sms hr hrels h2⟩

end

/-- A state whose names are below its counter, as every state on valid inputs is, makes the symbolic state's names
term hold. -/
theorem stateSupp_names {M : Model} {L : Layout} {T : List TypeDecl} {v : ServiceV} {shs : List (PendingShape v.event)}
    {S : SymState L v shs} {s : State v} (hS : StateRel M L T shs S s) (hs : Step.StateSupp s)
    (hrc : v.records.comparable = true)
    (hms : ∀ m ∈ v.machines, m.key.comparable = true ∧ m.state.comparable = true)
    {c : TTerm .bool} (h : namesStateT L S = some c) : Holds M c := by
  obtain ⟨c1, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨c2, h2, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hr, hm, -⟩ := hs (PartialBijection.below s.fresh) (PartialBijection.below_fixes _)
  rw [holds_and]
  exact ⟨(names_rel0 hS.fresh hrc h1 hS.records).2 hr, machines_names hS.fresh _ hms _ _ hS.machines hm h2⟩

end Tazuna.Smt
