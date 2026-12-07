import Tazuna.Semantics.Equivariance
import Tazuna.Semantics.Checked
import Tazuna.Semantics.Start
import Tazuna.Semantics.Settle

namespace Tazuna.Ir

variable {R : ValRen}

section Lists
variable {α β γ δ : Type}

theorem perm_map_multi {f : α → γ} {g : β → γ} : {xs : List α} → {ys : List β} → (xs.map f).Perm (ys.map g) →
    Multi (fun a b => f a = g b) xs ys
  | [], ys, h => by
    have : ys = [] := by simpa using h.symm.eq_nil
    subst this; exact Multi.nil
  | x :: xs, ys, h => by
    obtain ⟨y, hy, hyx⟩ := List.mem_map.1 (h.mem_iff.1 List.mem_cons_self)
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hy
    have h' : (xs.map f).Perm ((l1 ++ l2).map g) := by
      have h2 : (l1 ++ y :: l2).map g = l1.map g ++ g y :: l2.map g := by simp
      have := h.trans (h2 ▸ List.perm_middle (a := g y) (l₁ := l1.map g) (l₂ := l2.map g))
      rw [hyx, ← List.map_append] at this
      exact (List.perm_cons _).1 this
    obtain ⟨zs, hz, hp⟩ := perm_map_multi h'
    exact ⟨y :: zs, ⟨hyx.symm, hz⟩, (hp.cons y).trans List.perm_middle.symm⟩

theorem Multi.comp {r1 : α → β → Prop} {r2 : β → γ → Prop} {xs : List α} {ys : List β} {zs : List γ} :
    Multi r1 xs ys → Multi r2 ys zs → Multi (fun a c => ∃ b, r1 a b ∧ r2 b c) xs zs
  | ⟨_, h1, hw⟩, ⟨_, h2, hu⟩ =>
    let ⟨us', hu', h2'⟩ := forall2_perm_left hw.symm h2
    ⟨us', forall2_comp h1 h2', hu'.symm.trans hu⟩

open Classical in
theorem dedupBy_map {f : α → α → Bool} {g : α → β} (hfg : ∀ a b, f a b = true ↔ g a = g b) (xs : List α) :
    (dedupBy f xs).map g = dedupBy (fun a b => decide (a = b)) (xs.map g) := by
  unfold dedupBy
  suffices ∀ acc : List α, (xs.foldl (dedupStep f) acc).map g =
      (xs.map g).foldl (dedupStep fun a b => decide (a = b)) (acc.map g) from
    this []
  induction xs with
  | nil => intro; rfl
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, dedupStep]
    have e : (acc.map g).any (fun b => decide (g x = b) || decide (b = g x)) = acc.any (fun b => f x b || f b x) := by
      simp only [List.any_map, Function.comp_def]
      congr 1; funext a
      rw [Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, hfg, hfg]
    rw [e]
    split
    · exact ih acc
    · rw [ih (acc ++ [x])]; simp

open Classical in
theorem dedupBy_perm_multi {f : α → α → Bool} {g : α → β} (hfg : ∀ a b, f a b = true ↔ g a = g b) {xs ys : List α}
    (h : xs.Perm ys) : Multi (fun a b => f a b = true) (dedupBy f xs) (dedupBy f ys) := by
  have hp : ((dedupBy f xs).map g).Perm ((dedupBy f ys).map g) := by
    rw [dedupBy_map hfg, dedupBy_map hfg]
    exact dedupBy_perm (fun a b => decide_eq_true_iff) (h.map g)
  exact (perm_map_multi hp).imp fun a b e => (hfg a b).2 e

theorem forall2_dedupBy {r : α → β → Prop} {f : α → α → Bool} {f' : β → β → Bool}
    (hff : ∀ a b a' b', r a b → r a' b' → f a a' = f' b b') {xs : List α} {ys : List β} (h : Forall2 r xs ys) :
    Forall2 r (dedupBy f xs) (dedupBy f' ys) := by
  unfold dedupBy
  suffices ∀ {acc : List α} {acc' : List β}, Forall2 r acc acc' →
      Forall2 r (xs.foldl (dedupStep f) acc) (ys.foldl (dedupStep f') acc') from this (acc := []) (acc' := []) trivial
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => exact fun h => h
    | cons => exact h.elim
  | cons x xs ih =>
    cases ys with
    | nil => exact h.elim
    | cons y ys =>
      intro acc acc' hacc
      simp only [List.foldl_cons, dedupStep]
      rw [forall2_any (fun a b hab => by rw [hff _ _ _ _ h.1 hab, hff _ _ _ _ hab h.1]) hacc]
      split
      · exact ih h.2 hacc
      · exact ih h.2 (forall2_append hacc ⟨h.1, trivial⟩)

theorem listBeq_true {α : Type} {f : α → α → Bool} : {xs ys : List α} → listBeq f xs ys = true →
    Forall2 (fun a b => f a b = true) xs ys
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => by
    simp only [listBeq, Bool.and_eq_true] at h
    exact ⟨h.1, listBeq_true h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [listBeq] at h

mutual
theorem Ty.rel0_deq_left : (t : Ty) → t.comparable = true → {x x1 y : t.den0} → t.deq0 x x1 = true →
    Ty.rel0 R t x1 y → Ty.rel0 R t x y
  | .int, _, _, _, _, e, h | .str, _, _, _, _, e, h | .point _, _, _, _, _, e, h | .span, _, _, _, _, e, h | .bool, _, _, _, _, e, h => by
    have e := beq_iff_eq.1 e
    exact e ▸ h
  | .id, _, x, x1, y, e, h => by
    revert x x1 y
    show ∀ x x1 y : IdV, decide (x = x1) = true → IdV.Rel R x1 y → IdV.Rel R x y
    intro x x1 y e h
    exact (of_decide_eq_true e) ▸ h
  | .param _, _, _, _, _, _, _ => trivial
  | .list t, hc, x, x1, y, e, h =>
    forall2_imp (fun _ _ ⟨_, hab, hbc⟩ => Ty.rel0_deq_left t hc hab hbc) (forall2_comp (listBeq_true e) h)
  | .bag t, hc, x, x1, y, e, h => by
    have hp := (bagBeq_iff (Ty.canon_iff t hc) x x1).1 e
    exact ((perm_map_multi hp).comp h).imp fun _ _ ⟨_, hab, hbc⟩ =>
      Ty.rel0_deq_left t hc ((Ty.canon_iff t hc _ _).2 hab) hbc
  | .table k v, hc, x, x1, y, e, h => by
    simp only [Ty.comparable, Bool.and_eq_true] at hc
    have hp := (tableBeq_iff (Ty.canon_iff k hc.1) (Ty.canon_iff v hc.2) x.2 x1.2).1 e
    exact ((perm_map_multi hp).comp h).imp fun _ _ ⟨_, hab, hbc⟩ => by
      simp only [Prod.mk.injEq] at hab
      exact ⟨Ty.rel0_deq_left k hc.1 ((Ty.canon_iff k hc.1 _ _).2 hab.1) hbc.1,
        Ty.rel0_deq_left v hc.2 ((Ty.canon_iff v hc.2 _ _).2 hab.2) hbc.2⟩
  | .tuple ts, hc, _, _, _, e, h => Ty.rels0_deq_left ts hc e h
  | .adt _ _ vs, hc, _, _, _, e, h => Ty.relAlts0_deq_left vs hc e h
  | .dsl k _, hc, x, x1, y, e, h => by
    cases k <;> simp [Ty.comparable] at hc
    revert x x1 y
    show ∀ x x1 y : Nat, (x == x1) = true → R.rel x1 y → R.rel x y
    intro x x1 y e h
    exact (beq_iff_eq.1 e) ▸ h
  | .fn .., hc, _, _, _, _, _ => by simp [Ty.comparable] at hc
theorem Ty.rels0_deq_left : (ts : List Ty) → Ty.comparables ts = true → {x x1 y : (Ty.semsWith Dsl.base ts).1} →
    (Ty.semsWith Dsl.base ts).2 x x1 = true → Ty.relsWith Dsl.base (Dsl.rel0 R) R ts x1 y →
    Ty.relsWith Dsl.base (Dsl.rel0 R) R ts x y
  | [], _, _, _, _, _, _ => trivial
  | t :: ts, hc, _, _, _, e, ⟨h1, h⟩ => by
    simp only [Ty.comparables, Bool.and_eq_true] at hc
    have e : (Ty.deq0 t _ _ && _) = true := e
    rw [Bool.and_eq_true] at e
    exact ⟨Ty.rel0_deq_left t hc.1 e.1 h1, Ty.rels0_deq_left ts hc.2 e.2 h⟩
theorem Ty.relAlts0_deq_left : (vs : List (Alt Ty)) → Ty.comparabless vs = true →
    {x x1 y : (Ty.semAltsWith Dsl.base vs).1} → (Ty.semAltsWith Dsl.base vs).2 x x1 = true →
    Ty.relAltsWith Dsl.base (Dsl.rel0 R) R vs x1 y → Ty.relAltsWith Dsl.base (Dsl.rel0 R) R vs x y
  | [], _, x, _, _, _, _ => nomatch x
  | ⟨_, fs⟩ :: _, hc, .inl _, .inl _, .inl _, e, h => by
    simp only [Ty.comparabless, Bool.and_eq_true] at hc
    exact Ty.relFields0_deq_left fs hc.1 e h
  | _ :: vs, hc, .inr _, .inr _, .inr _, e, h => by
    simp only [Ty.comparabless, Bool.and_eq_true] at hc
    exact Ty.relAlts0_deq_left vs hc.2 e h
  | _ :: _, _, .inl _, .inr _, _, e, _ | _ :: _, _, .inr _, .inl _, _, e, _ => by
    simp [Ty.semAltsWith, Carrier.sum] at e
  | _ :: _, _, .inl _, .inl _, .inr _, _, h | _ :: _, _, .inr _, .inr _, .inl _, _, h => h.elim
theorem Ty.relFields0_deq_left : (ts : List (Field Ty)) → Ty.comparableFields ts = true → {x x1 y : (Ty.semFieldsWith Dsl.base ts).1} →
    (Ty.semFieldsWith Dsl.base ts).2 x x1 = true → Ty.relFieldsWith Dsl.base (Dsl.rel0 R) R ts x1 y →
    Ty.relFieldsWith Dsl.base (Dsl.rel0 R) R ts x y
  | [], _, _, _, _, _, _ => trivial
  | ⟨_, t⟩ :: ts, hc, _, _, _, e, ⟨h1, h⟩ => by
    simp only [Ty.comparableFields, Bool.and_eq_true] at hc
    have e : (Ty.deq0 t _ _ && _) = true := e
    rw [Bool.and_eq_true] at e
    exact ⟨Ty.rel0_deq_left t hc.1 e.1 h1, Ty.relFields0_deq_left ts hc.2 e.2 h⟩
end

end Lists

theorem Multi.mem_left {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β} (h : Multi r xs ys) {x : α}
    (hx : x ∈ xs) : ∃ y ∈ ys, r x y := by
  obtain ⟨zs, hf, hz⟩ := h
  obtain ⟨y, hy, hxy⟩ := forall2_mem_left hf x hx
  exact ⟨y, hz.mem_iff.1 hy, hxy⟩

namespace Step

section Rel
variable {r e : Ty}

def Instance.Rel (R : ValRen) {m : MachineV r e} (i j : Instance m) : Prop :=
  Ty.rel0 R m.key i.key j.key ∧ Ty.rel0 R m.state i.state j.state

def Instances.Rel (R : ValRen) {m : MachineV r e} (l l' : Instances m) : Prop :=
  Multi (Instance.Rel R) l.1 l'.1

def Machines.Rel (R : ValRen) : {ms : List (MachineV r e)} → Machines ms → Machines ms → Prop
  | _, .nil, .nil => True
  | _, .cons l rest, .cons l' rest' => Instances.Rel R l l' ∧ Machines.Rel R rest rest'

def Started.Rel (R : ValRen) (x y : Requester × EffectV e) : Prop := Requester.Rel R x.1 y.1 ∧ EffectV.Rel R x.2 y.2

def Pending.Rel (R : Renaming) (p q : Pending e) : Prop :=
  R.wire.rel p.id q.id ∧ Requester.Rel R.ctr p.requester q.requester ∧ p.external = q.external ∧
    RequestV.Rel R.ctr p.request q.request

end Rel

def OutLine.Rel (R : Renaming) (o o' : OutLine) : Prop :=
  R.wire.rel o.id o'.id ∧ o.external = o'.external ∧ o.name = o'.name ∧ WireVal.Rel R.ctr o.input o'.input

variable {v : ServiceV}

def StateRel (R : Renaming) (s s' : State v) : Prop :=
  Ty.rel0 R.ctr v.records s.records s'.records ∧ Machines.Rel R.ctr s.machines s'.machines ∧
    Multi (Pending.Rel R) s.pending s'.pending ∧ R.ctr.point .ms s.now s'.now

def Acc.Rel (R : Renaming) (a a' : Acc v) : Prop :=
  StateRel R a.state a'.state ∧ Multi (Ty.rel0 R.ctr v.event) a.events a'.events ∧ Multi (OutLine.Rel R) a.out a'.out ∧
    Multi (OwnEffectV.Rel R.ctr) a.own a'.own

def _root_.Tazuna.Ir.PartialBijection.Extends (W W' : PartialBijection) (N N' : Nat) : Prop := ∀ {i j}, i < N → j < N' → W.rel i j → W'.rel i j

theorem RequestV.ownerIn_rel {R : ValRen} {e : Ty} {r r' : RequestV e} (h : RequestV.Rel R r r') (ds : List (String × ExternalDeclaredV)) :
    r.ownerIn ds = r'.ownerIn ds := by
  cases h; rfl

def Undeclared (ds : List (String × ExternalDeclaredV)) {e : Ty} (x : Requester × EffectV e) : Prop :=
  ∃ r, x.2 = .request r ∧ r.ownerIn ds = none

theorem start_undeclared (effs : List (Requester × EffectV v.event)) (h : ∃ x ∈ effs, Undeclared v.declared x) :
    ∀ a b : Acc v, start a effs ≠ .ok b := by
  induction effs with
  | nil => obtain ⟨_, hx, _⟩ := h; nomatch hx
  | cons x rest ih =>
    intro a b
    obtain ⟨snd, eff⟩ := x
    unfold start
    rw [List.foldlM_cons]
    by_cases hu : Undeclared v.declared (snd, eff)
    · obtain ⟨r, hr, hu⟩ := hu
      simp only at hr
      subst hr
      simp [hu, bind, Except.bind]
    · have h' : ∃ x ∈ rest, Undeclared v.declared x := by
        obtain ⟨x, hx, hux⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hux hu
        · exact ⟨x, hx, hux⟩
      cases eff with
      | request r' =>
        dsimp only
        split
        · simp [bind, Except.bind]
        · exact ih h' _ b
      | own => exact ih h' _ b

theorem writes_of_declared (ds : List (String × ExternalDeclaredV)) {e : Ty} : (l : List (Requester × EffectV e)) → (N : Nat) →
    (∀ x ∈ l, x.2.isRequest = true ∧ ¬ Undeclared ds x) → ∃ ps, Forall2 (Writes ds) (l.zipIdx N) ps
  | [], _, _ => ⟨[], trivial⟩
  | (snd, eff) :: l, N, h => by
    obtain ⟨ps, hps⟩ := writes_of_declared ds l (N + 1) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ⟨hreq, hd⟩ := h _ List.mem_cons_self
    cases eff with
    | request r =>
      cases ho : r.ownerIn ds with
      | none => exact absurd ⟨r, rfl, ho⟩ hd
      | some o => exact ⟨⟨N, snd, o, r⟩ :: ps, ⟨⟨r, o, rfl, ho, rfl⟩, hps⟩⟩
    | own => simp [EffectV.isRequest] at hreq

theorem Pending.rel_line {R : Renaming} {e : Ty} {p q : Pending e} (h : Pending.Rel R p q) : OutLine.Rel R p.line q.line := by
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _⟩⟩ := p
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _⟩⟩ := q
  obtain ⟨hid, _, hx, hr⟩ := h
  cases hr with
  | mk _ _ _ _ hv _ _ => exact ⟨hid, hx, rfl, .mk hv⟩

end Step

theorem Ty.rel0_deq_right {t : Ty} (hc : t.comparable = true) {x y1 y : t.den0} (h : Ty.rel0 R t x y1)
    (e : t.deq0 y1 y = true) : Ty.rel0 R t x y :=
  Ty.rel0_inv.2 (Ty.rel0_deq_left t hc (Ty.deq0_symm hc e) (Ty.rel0_inv.1 h))

mutual
theorem Ty.rel0_refl : (t : Ty) → t.comparable = true → (x : t.den0) → Ty.rel0 ValRen.refl t x x
  | .int, _, _ | .str, _, _ | .span, _, _ | .bool, _, _ => rfl
  | .point u, _, x => by cases u; rfl; exact (Int.add_zero x).symm
  | .param _, _, _ => trivial
  | .id, _, .named _ => .inl ⟨_, rfl, rfl⟩
  | .id, _, .fresh _ _ => .inr ⟨_, _, _, rfl, rfl, rfl⟩
  | .list t, h, _ => forall2_refl_of fun y _ => Ty.rel0_refl t h y
  | .bag t, h, _ => Multi.of_forall2 (forall2_refl_of fun y _ => Ty.rel0_refl t h y)
  | .table k w, h, _ => by
    simp only [Ty.comparable, Bool.and_eq_true] at h
    exact Multi.of_forall2 (forall2_refl_of fun e _ => ⟨Ty.rel0_refl k h.1 e.1, Ty.rel0_refl w h.2 e.2⟩)
  | .tuple ts, h, x => Ty.rels0_refl ts h x
  | .adt _ _ vs, h, x => Ty.relAlts0_refl vs h x
  | .fn .., h, _ => by simp [Ty.comparable] at h
  | .dsl k _, h, _ => by
    simp only [Ty.comparable, beq_iff_eq] at h
    subst h; rfl
theorem Ty.rels0_refl : (ts : List Ty) → Ty.comparables ts = true → (x : (Ty.semsWith Dsl.base ts).1) →
    Ty.relsWith Dsl.base (Dsl.rel0 ValRen.refl) ValRen.refl ts x x
  | [], _, _ => trivial
  | t :: ts, h, x => by
    simp only [Ty.comparables, Bool.and_eq_true] at h
    exact ⟨Ty.rel0_refl t h.1 x.1, Ty.rels0_refl ts h.2 x.2⟩
theorem Ty.relAlts0_refl : (vs : List (Alt Ty)) → Ty.comparabless vs = true →
    (x : (Ty.semAltsWith Dsl.base vs).1) → Ty.relAltsWith Dsl.base (Dsl.rel0 ValRen.refl) ValRen.refl vs x x
  | [], _, x => nomatch x
  | ⟨_, fs⟩ :: _, h, .inl x => by
    simp only [Ty.comparabless, Bool.and_eq_true] at h
    exact Ty.relFields0_refl fs h.1 x
  | _ :: vs, h, .inr x => by
    simp only [Ty.comparabless, Bool.and_eq_true] at h
    exact Ty.relAlts0_refl vs h.2 x
theorem Ty.relFields0_refl : (ts : List (Field Ty)) → Ty.comparableFields ts = true → (x : (Ty.semFieldsWith Dsl.base ts).1) →
    Ty.relFieldsWith Dsl.base (Dsl.rel0 ValRen.refl) ValRen.refl ts x x
  | [], _, _ => trivial
  | ⟨_, t⟩ :: ts, h, x => by
    simp only [Ty.comparableFields, Bool.and_eq_true] at h
    exact ⟨Ty.rel0_refl t h.1 x.1, Ty.relFields0_refl ts h.2 x.2⟩
end

theorem forall2_find? {α β : Type} {r : α → β → Prop} {p : α → Bool} {q : β → Bool} (hpq : ∀ a b, r a b → p a = q b) :
    {xs : List α} → {ys : List β} → Forall2 r xs ys → Option.Rel r (xs.find? p) (ys.find? q)
  | [], [], _ => .none
  | a :: _, b :: _, ⟨hab, h⟩ => by
    simp only [List.find?_cons, hpq a b hab]
    split
    · exact .some hab
    · exact forall2_find? hpq h
  | [], _ :: _, h | _ :: _, [], h => h.elim

namespace Step

section Machine
variable {r e : Ty}

structure _root_.Tazuna.Ir.MachineV.Equivariant (m : MachineV r e) : Prop where
  key : m.key.comparable = true
  self : ∀ R, m.Self R

theorem _root_.Tazuna.Ir.MachineV.Equivariant.effect {m : MachineV r e} (hm : m.Equivariant) (R : ValRen) {xs ys}
    (h : Ty.rel0 R (.tuple [Ty.machineContext r m.key m.state]) xs ys) :
    Ty.relV R (.list (.dsl .effect [e])) (m.effect.apply xs) (m.effect.apply ys) :=
  EffectFun.apply_rel m.effect (hm.self R).effect h

theorem toBool_rel {a b : Ty.bool.den0} (h : Ty.rel0 R Ty.bool a b) : Ty.toBool a = Ty.toBool b := h

theorem broken_rel : {xs ys : Ty.rules.den0} → Ty.rel0 R Ty.rules xs ys → broken xs = broken ys
  | [], [], _ => rfl
  | (n, b, ()) :: xs, (n', b', ()) :: ys, ⟨⟨hn, hb, _⟩, h⟩ => by
    have hn : n = n' := hn
    subst hn
    have ih := broken_rel h
    unfold broken at ih ⊢
    erw [List.filterMap_cons, List.filterMap_cons, ih]
    dsimp only
    rw [toBool_rel hb]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem rulesAt_rel {t : Ty} {x x' : t.den0} (hx : Ty.rel0 R t x x') :
    {rs : List (RuleV t)} → RuleV.Self R rs → Ty.rel0 R Ty.rules (rulesAt rs x) (rulesAt rs x')
  | [], _ => trivial
  | r :: _, h => ⟨⟨rfl, (h r List.mem_cons_self).fn (x, ()) (x', ()) ⟨hx, trivial⟩, trivial⟩,
      rulesAt_rel hx (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

theorem broken_rulesAt_rel {t : Ty} {rs : List (RuleV t)} (h : RuleV.Self R rs) {x x' : t.den0}
    (hx : Ty.rel0 R t x x') : broken (rulesAt rs x) = broken (rulesAt rs x') :=
  broken_rel (rulesAt_rel hx h)

theorem timerVal_rel {st : Ty} {x y : (Ty.option (Ty.timer st)).den0}
    (h : Ty.rel0 R (Ty.option (Ty.timer st)) x y) :
    Option.Rel (fun a b => R.point .ms a.1 b.1 ∧ Ty.rel0 R st a.2 b.2) (timerVal x) (timerVal y) := by
  match x, y, h with
  | .inl (.inl (d, t, ()), ()), .inl (.inl (d', t', ()), ()), ⟨⟨hd, ht, _⟩, _⟩ =>
    exact .some ⟨hd, ht⟩
  | .inr _, .inr _, _ => exact .none

theorem timerAt_rel {m : MachineV r e} (hm : m.Equivariant) {records records' : r.den0} (hrec : Ty.rel0 R r records records')
    {k k' : m.key.den0} (hk : Ty.rel0 R m.key k k') {st st' : m.state.den0} (hst : Ty.rel0 R m.state st st') :
    Option.Rel (fun a b => R.point .ms a.1 b.1 ∧ Ty.rel0 R m.state a.2 b.2) (m.timerAt records k st)
      (m.timerAt records' k' st') := by
  have hself := (hm.self R).timer
  unfold MachineV.timerAt MachineV.timerFn
  cases ht : m.timers with
  | none => exact .none
  | some t => exact timerVal_rel ((hself t ht).fn _ _ ⟨⟨hrec, hk, hst, trivial⟩, trivial⟩)

theorem enter_rel {m : MachineV r e} (hm : m.Equivariant) {records records' : r.den0} (hrec : Ty.rel0 R r records records')
    {now now' : Int} (hnow : R.point .ms now now') {k k' : m.key.den0} (hk : Ty.rel0 R m.key k k')
    {st st' : m.state.den0} (hst : Ty.rel0 R m.state st st') :
    Instance.Rel R (enter m records now k st).1 (enter m records' now' k' st').1 ∧
      Forall2 (Started.Rel R) (enter m records now k st).2 (enter m records' now' k' st').2 := by
  have hctx : Ty.rel0 R (.tuple [Ty.machineContext r m.key m.state]) (.inl (records, k, st, now, ()), ())
      (.inl (records', k', st', now', ()), ()) := ⟨⟨hrec, hk, hst, hnow, trivial⟩, trivial⟩
  refine ⟨⟨hk, hst⟩, ?_⟩
  exact forall2_map2 (fun _ _ h => ⟨.machine _ (.mk hk), h⟩) (hm.effect R hctx)

theorem find_rel {m : MachineV r e} (hm : m.Equivariant) {l l' : Instances m} (hl : Instances.Rel R l l')
    {k k' : m.key.den0} (hk : Ty.rel0 R m.key k k') :
    Option.Rel (Instance.Rel R) (l.1.find? (m.key.deq0 k ·.key)) (l'.1.find? (m.key.deq0 k' ·.key)) := by
  obtain ⟨zs, h, hz⟩ := hl
  have h1 := forall2_find? (p := (m.key.deq0 k ·.key)) (q := (m.key.deq0 k' ·.key))
    (fun a b hab => Ty.rel0_deq m.key hm.key hk hab.1) h
  rwa [find?_perm_unique hz] at h1
  intro a ha b hb hpa hpb
  have hd' : l'.1.Pairwise fun a b => m.key.deq0 a.key b.key = false := l'.distinct
  have hdz : zs.Pairwise fun a b => m.key.deq0 a.key b.key = false := hd'.perm hz.symm fun {x y} h => by
    cases e : m.key.deq0 y.key x.key
    · rfl
    · rw [Ty.deq0_symm hm.key e] at h; cases h
  have hab : m.key.deq0 a.key b.key = true := Ty.deq0_trans hm.key (Ty.deq0_symm hm.key hpa) hpb
  exact pairwise_eq_of hdz ha hb (fun h => by rw [h] at hab; cases hab)
    (fun h => by rw [Ty.deq0_symm hm.key hab] at h; cases h)

def Reacted.Rel (R : ValRen) {m : MachineV r e} (p q : Instance m × List (Requester × EffectV e)) : Prop :=
  Instance.Rel R p.1 q.1 ∧ Forall2 (Started.Rel R) p.2 q.2

theorem reactKey_of_find {m : MachineV r e} (hm : m.Equivariant) {insts insts' : List (Instance m)}
    {records records' : r.den0} (hrec : Ty.rel0 R r records records') {now now' : Int} (hnow : R.point .ms now now')
    {ev ev' : e.den0} (hev : Ty.rel0 R e ev ev') {k k' : m.key.den0} (hk : Ty.rel0 R m.key k k')
    (hf : Option.Rel (Instance.Rel R) (insts.find? (m.key.deq0 k ·.key)) (insts'.find? (m.key.deq0 k' ·.key))) :
    Reacted.Rel R (reactKey m insts records now ev k) (reactKey m insts' records' now' ev' k') := by
  unfold reactKey
  revert hf
  generalize insts.find? _ = a
  generalize insts'.find? _ = b
  intro hf
  cases hf with
  | none => exact enter_rel hm hrec hnow hk (hm.self R).initial
  | @some i i' hi =>
    dsimp only
    have hon := (hm.self R).on.fn (.inl (records, k, i.state, now, ()), ev, ())
      (.inl (records', k', i'.state, now', ()), ev', ()) ⟨⟨hrec, hk, hi.2, hnow, trivial⟩, hev, trivial⟩
    revert hon
    generalize m.on.fn (.inl (records, k, i.state, now, ()), ev, ()) = x
    generalize m.on.fn (.inl (records', k', i'.state, now', ()), ev', ()) = y
    intro hon
    match x, y, hon with
    | .inr (.inl (s, ())), .inr (.inl (s', ())), ⟨hs, _⟩ => exact enter_rel hm hrec hnow hk hs
    | .inl (), .inl (), _ => exact ⟨⟨hk, hi.2⟩, trivial⟩

theorem reactKey_rel {m : MachineV r e} (hm : m.Equivariant) {insts insts' : Instances m} (hl : Instances.Rel R insts insts')
    {records records' : r.den0} (hrec : Ty.rel0 R r records records') {now now' : Int} (hnow : R.point .ms now now')
    {ev ev' : e.den0} (hev : Ty.rel0 R e ev ev') {k k' : m.key.den0} (hk : Ty.rel0 R m.key k k') :
    Reacted.Rel R (reactKey m insts.1 records now ev k) (reactKey m insts'.1 records' now' ev' k') :=
  reactKey_of_find hm hrec hnow hev hk (find_rel hm hl hk)

theorem instanceKeys_rel {m : MachineV r e} (hm : m.Equivariant) {records records' : r.den0}
    (hrec : Ty.rel0 R r records records') :
    Multi (Ty.rel0 R m.key) (dedupBy m.key.deq0 (m.instances.fn (records, ())))
      (dedupBy m.key.deq0 (m.instances.fn (records', ()))) := by
  obtain ⟨zs, h, hz⟩ := (hm.self R).instances.fn (records, ()) (records', ()) ⟨hrec, trivial⟩
  exact ((Multi.of_forall2 (forall2_dedupBy (f := m.key.deq0) (f' := m.key.deq0)
    (fun _ _ _ _ => Ty.rel0_deq m.key hm.key) h)).comp
    (dedupBy_perm_multi (Ty.canon_iff m.key hm.key) hz)).imp fun _ _ ⟨_, h1, h2⟩ => Ty.rel0_deq_right hm.key h1 h2

theorem machineStep_rel {m : MachineV r e} (hm : m.Equivariant) {records records' : r.den0}
    (hrec : Ty.rel0 R r records records') {now now' : Int} (hnow : R.point .ms now now') {ev ev' : e.den0}
    (hev : Ty.rel0 R e ev ev') {insts insts' : Instances m} (hl : Instances.Rel R insts insts') :
    Instances.Rel R (machineStep records now ev m insts).1 (machineStep records' now' ev' m insts').1 ∧
      Multi (Started.Rel R) (machineStep records now ev m insts).2 (machineStep records' now' ev' m insts').2 := by
  have hd := instanceKeys_rel hm hrec
  have hs : Multi (Ty.rel0 R m.key) (Ty.sortBy m.key (dedupBy m.key.deq0 (m.instances.fn (records, ()))))
      (Ty.sortBy m.key (dedupBy m.key.deq0 (m.instances.fn (records', ())))) :=
    (hd.perm_left (List.mergeSort_perm _ _).symm).perm_right (List.mergeSort_perm _ _).symm
  have hr := hs.map (r' := Reacted.Rel R) (fun _ _ hk => reactKey_rel hm hl hrec hnow hev hk)
  exact ⟨hr.map fun _ _ h => h.1, hr.flatMap fun _ _ h => Multi.of_forall2 h.2⟩

theorem reactMachines_rel {records records' : r.den0} (hrec : Ty.rel0 R r records records')
    {now now' : Int} (hnow : R.point .ms now now') {ev ev' : e.den0} (hev : Ty.rel0 R e ev ev') :
    {ms : List (MachineV r e)} → (∀ m ∈ ms, m.Equivariant) → {l l' : Machines ms} → Machines.Rel R l l' →
    Machines.Rel R (reactMachines records now ev l).1 (reactMachines records' now' ev' l').1 ∧
      Multi (Started.Rel R) (reactMachines records now ev l).2 (reactMachines records' now' ev' l').2
  | [], _, .nil, .nil, _ => ⟨trivial, Multi.nil⟩
  | _ :: _, hms, .cons _ _, .cons _ _, h => by
    obtain ⟨hx, hrest⟩ := h
    have h1 := machineStep_rel (hms _ List.mem_cons_self) hrec hnow hev hx
    have h2 := reactMachines_rel hrec hnow hev (fun m h => hms m (List.mem_cons_of_mem _ h)) hrest
    simp only [reactMachines]
    exact ⟨⟨h1.1, h2.1⟩, h1.2.append h2.2⟩

end Machine

variable {v : ServiceV}

structure _root_.Tazuna.Ir.ServiceV.Equivariant (v : ServiceV) : Prop where
  caller : v.caller.comparable = true
  keys : ∀ m ∈ v.machines, m.key.comparable = true
  states : ∀ m ∈ v.machines, m.state.comparable = true
  self : ∀ R, v.Self R

theorem _root_.Tazuna.Ir.ServiceV.Equivariant.machines (hv : v.Equivariant) : ∀ m ∈ v.machines, m.Equivariant :=
  fun m hm => ⟨hv.keys m hm, fun R => (hv.self R).machines m hm⟩

theorem react_rel (hv : v.Equivariant) {R : Renaming} {s s' : State v} (hs : StateRel R s s')
    {ev ev' : v.event.den0} (hev : Ty.rel0 R.ctr v.event ev ev') :
    StateRel R (react s ev).1 (react s' ev').1 ∧
      Multi (Started.Rel R.ctr) (react s ev).2 (react s' ev').2 := by
  obtain ⟨hrec, hmach, hpend, hnow⟩ := hs
  have hrec' : Ty.rel0 R.ctr v.records (v.apply.fn (.inl (s.records, s.now, ()), ev, ()))
      (v.apply.fn (.inl (s'.records, s'.now, ()), ev', ())) :=
    (hv.self R.ctr).apply.fn _ _ ⟨⟨hrec, hnow, trivial⟩, hev, trivial⟩
  have hm := reactMachines_rel hrec' hnow hev hv.machines hmach
  unfold react
  dsimp only
  refine ⟨⟨hrec', hm.1, hpend, hnow⟩, hm.2.append (Multi.of_forall2 ?_)⟩
  have hx : ∀ x ∈ v.reactions, Forall2 (Started.Rel R.ctr)
      ((x.effectsAt ev (v.apply.fn (.inl (s.records, s.now, ()), ev, ())) s.now).map (.reaction x.name, ·))
      ((x.effectsAt ev' (v.apply.fn (.inl (s'.records, s'.now, ()), ev', ())) s'.now).map (.reaction x.name, ·)) :=
    fun x hx => forall2_map2 (fun _ _ h => ⟨.reaction x.name, h⟩)
      (EffectFun.apply_rel x.react ((hv.self R.ctr).reactions x hx) ⟨⟨hrec', hnow, trivial⟩, hev, trivial⟩)
  clear hm hpend
  revert hx
  induction v.reactions with
  | nil => intro; trivial
  | cons x xs ih =>
    intro hx
    simp only [List.flatMap_cons]
    exact forall2_append (hx x List.mem_cons_self) (ih fun y hy => hx y (List.mem_cons_of_mem _ hy))

theorem _root_.Tazuna.Ir.Ty.origin_comparable {c : Ty} (h : c.comparable = true) :
    (Ty.origin c).comparable = true := by
  simp [Ty.origin, Ty.comparable, Ty.comparabless, Ty.comparableFields, h]

theorem rel0_outside {R : ValRen} {c : Ty} {x y : c.den0} (h : Ty.rel0 R c x y) :
    Ty.rel0 R (Ty.origin c) (outside x) (outside y) := ⟨h, trivial⟩

theorem rel0_own {R : ValRen} {c : Ty} : Ty.rel0 R (Ty.origin c) own own := ⟨⟩

theorem admit_rel (hv : v.Equivariant) {R : ValRen} {i : Ty} {callers : List (Ty.origin v.caller).den0}
    (hcl : Ty.rel0 R (.list (Ty.origin v.caller)) callers callers) {accepts : List (RuleV i)}
    (hacc : RuleV.Self R accepts) {c c' : (Ty.origin v.caller).den0} (hc : Ty.rel0 R (Ty.origin v.caller) c c') {x x' : i.den0}
    (hx : Ty.rel0 R i x x') : admit callers accepts c x = admit callers accepts c' x' := by
  unfold admit
  rw [forall2_any (q := (Ty.origin v.caller).deq0 c')
    (fun a b hab => Ty.rel0_deq (Ty.origin v.caller) (Ty.origin_comparable hv.caller) hc hab) hcl,
    broken_rulesAt_rel hacc hx]

theorem okNil_rel {R : ValRen} {j : Ty} : Ty.rel0 R (Ty.result Ty.nil j) okNil okNil := ⟨⟨⟩, trivial⟩

theorem runOwn_lift {P : ValRen} {a a' : Acc v} {Q : Except Fault (Acc v) → Except Fault (Acc v) → Prop}
    (herr : ∀ f, Q (.error f) (.error f))
    (hcmd : ∀ x ∈ v.commands, ∀ i i' : x.input.den0, Ty.rel0 P x.input i i' →
      ∀ f f' : Fun (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event)), Fun.Rel P f f' →
      Q (runCommand a x own i f) (runCommand a' x own i' f'))
    (hqry : ∀ x ∈ v.queries, ∀ i i' : x.input.den0, Ty.rel0 P x.input i i' →
      ∀ f f' : Fun (Ty.fn [x.output] (.list v.event)), Fun.Rel P f f' →
      Q (runQuery a x own i f) (runQuery a' x own i' f'))
    {eff eff' : OwnEffectV v.event} (he : OwnEffectV.Rel P eff eff') : Q (runOwn a eff) (runOwn a' eff') := by
  cases he with
  | command name c i j hval hf =>
    unfold runOwn
    dsimp only
    generalize Ty.same c v.caller = oc
    generalize ownCommand (v := v) name i j = ox
    cases oc with
    | none => exact herr _
    | some hcp =>
      cases ox with
      | none => exact herr _
      | some x =>
        obtain ⟨hcp⟩ := hcp
        obtain ⟨x, hmem, hi, hj⟩ := x
        subst hcp hi hj
        exact hcmd x hmem _ _ hval _ _ hf
  | query name c i o hval hf =>
    unfold runOwn
    dsimp only
    generalize Ty.same c v.caller = oc
    generalize ownQuery (v := v) name i o = ox
    cases oc with
    | none => exact herr _
    | some hcp =>
      cases ox with
      | none => exact herr _
      | some x =>
        obtain ⟨hcp⟩ := hcp
        obtain ⟨x, hmem, hi, ho⟩ := x
        subst hcp hi ho
        exact hqry x hmem _ _ hval _ _ hf

end Step

section Inverse

theorem Fun.Rel.inv {R : ValRen} {t : Ty} {f g : Fun t} (h : Fun.Rel R f g) : Fun.Rel R.inv g f := by
  obtain ⟨env', rfl, he⟩ := h
  exact ⟨f.env, rfl, Ty.rel0_inv.1 he⟩

theorem WireVal.Rel.inv {R : ValRen} {x y : WireVal} (h : WireVal.Rel R x y) : WireVal.Rel R.inv y x := by
  cases h with | mk h => exact .mk (Ty.rel0_inv.1 h)

theorem Requester.Rel.inv {R : ValRen} {x y : Requester} (h : Requester.Rel R x y) : Requester.Rel R.inv y x := by
  cases h with
  | machine _ h => exact .machine _ (WireVal.Rel.inv h)
  | reaction _ => exact .reaction _

theorem RequestV.Rel.inv {R : ValRen} {e : Ty} {x y : RequestV e} (h : RequestV.Rel R x y) : RequestV.Rel R.inv y x := by
  cases h with
  | mk _ _ _ _ hv hh ho =>
    refine .mk _ _ _ _ (Ty.rel0_inv.1 hv) ?_ (Fun.Rel.inv ho)
    cases hh with
    | command => exact .command
    | query h => exact .query (Fun.Rel.inv h)

namespace Step
variable {r e : Ty}

theorem Instance.Rel.inv {R : ValRen} {m : MachineV r e} {i j : Instance m} (h : Instance.Rel R i j) :
    Instance.Rel R.inv j i := by
  obtain ⟨hk, hs⟩ := h
  exact ⟨Ty.rel0_inv.1 hk, Ty.rel0_inv.1 hs⟩

theorem Pending.Rel.inv {R : Renaming} {p q : Pending e} (h : Pending.Rel R p q) : Pending.Rel R.inv q p :=
  ⟨h.1, h.2.1.inv, h.2.2.1.symm, h.2.2.2.inv⟩

variable {v : ServiceV}

end Step

end Inverse

theorem _root_.Tazuna.Ir.DataSite.fn_rel {R : ValRen} {Γ : List Ty} {t : Ty} (s : DataSite Γ t) {env env' : (Ty.tuple Γ).den0}
    (h : Ty.rel0 R (.tuple Γ) env env') : Fun.Rel R (s.fn env) (s.fn env') :=
  ⟨env', rfl, h⟩

theorem CheckedSpec.equivariant (c : CheckedSpec) : ∀ v ∈ c.spec.services, v.Equivariant := by
  intro v hv
  have hk := c.checked v hv
  refine ⟨?_, fun m hm => (hk.machinesComparable m hm).1, fun m hm => (hk.machinesComparable m hm).2, fun R => ?_⟩
  · exact comparable_of_embeddable _ (stateTysOk_iff.1 hk.stateTysOk).2.2.2.2.2.1
  · exact c.self R v hv

end Tazuna.Ir
