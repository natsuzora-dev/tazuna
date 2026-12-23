import Tazuna.Semantics.Equivariance
import Tazuna.Semantics.Checked
import Tazuna.Semantics.Start
import Tazuna.Semantics.Settle

namespace Tazuna.Ir

variable {T T' : Program} {W : NodeRef → Prop}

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

theorem Ty.rel0_deq_left : (t : Ty) → t.comparable T = true → {x x1 : t.den0 T} → {y : t.den0 T'} → t.deq0 x x1 = true →
    Ty.rel0 R t x1 y → Ty.rel0 R t x y
  | .int, _, _, _, _, e, h | .str, _, _, _, _, e, h | .point _, _, _, _, _, e, h | .span, _, _, _, _, e, h | .bool, _, _, _, _, e, h => by
    have e := beq_iff_eq.1 e
    exact e ▸ h
  | .id, _, x, x1, _, e, h => by
    have e : x = x1 := (@decide_eq_true_iff (@Eq IdV x x1) (instDecidableEqIdV x x1)).1 e
    exact e ▸ h
  | .param _, _, _, _, _, _, _ => by simp only [Ty.rel0, Ty.relWith]
  | .list t, hc, _, _, _, e, h => Ty.relWith_list.2
    (forall2_imp (fun _ _ ⟨_, hab, hbc⟩ => Ty.rel0_deq_left t hc hab hbc) (forall2_comp (listBeq_true e) (Ty.relWith_list.1 h)))
  | .bag t, hc, x, x1, _, e, h => by
    have hp := (bagBeq_iff (Ty.canon_iff t hc) x x1).1 e
    exact Ty.relWith_bag.2 (((perm_map_multi hp).comp (Ty.relWith_bag.1 h)).imp fun _ _ ⟨_, hab, hbc⟩ =>
      Ty.rel0_deq_left t hc ((Ty.canon_iff t hc _ _).2 hab) hbc)
  | .table k v, hc, x, x1, _, e, h => by
    simp only [Ty.comparable_table, Bool.and_eq_true] at hc
    have hp := (tableBeq_iff (Ty.canon_iff k hc.1) (Ty.canon_iff v hc.2) x.2 x1.2).1 e
    exact Ty.relWith_table.2 (((perm_map_multi hp).comp (Ty.relWith_table.1 h)).imp fun _ _ ⟨_, hab, hbc⟩ => by
      simp only [Prod.mk.injEq] at hab
      exact ⟨Ty.rel0_deq_left k hc.1 ((Ty.canon_iff k hc.1 _ _).2 hab.1) hbc.1,
        Ty.rel0_deq_left v hc.2 ((Ty.canon_iff v hc.2 _ _).2 hab.2) hbc.2⟩)
  | .tuple ts, hc, _, _, _, e, h => Ty.relWith_tuple.2 (Dens.beq_rel2_left (r := fun t _ x y => Ty.rel0 R t x y)
      (fun t m _ _ _ e h => Ty.rel0_deq_left t (Ty.comparables_iff.1 hc t m) e h) e (Ty.relWith_tuple.1 h))
  | .adt i args, hc, _, _, _, e, h => by
    have ho := Ty.comparable_adt_iff.1 hc
    replace e := (Adt.beq_toAlts (D := Dsl.base) _ _).symm.trans e
    simp only [Ty.rel0, Ty.relWith] at h ⊢
    obtain ⟨ht, h⟩ := h
    exact ⟨ht, Alts.beq_rel2_left (r := fun _ x y => Ty.relsWith (Dsl.rel0 R) R _ x y)
      (fun _ _ _ _ e h => Dens.beq_rel2_left (r := fun t _ x y => Ty.rel0 R t x y)
      (fun t m _ _ _ e h => Ty.rel0_deq_left t (ho _ (List.get_mem _ _) t m) e h) e h) e h⟩
  | .dsl k _, hc, x, x1, y, e, h => by
    cases k <;> simp at hc
    refine Ty.relWith_dsl.2 ?_
    replace h := Ty.relWith_dsl.1 h
    revert x x1 y
    show ∀ x x1 y : Nat, (x == x1) = true → R.rel x1 y → R.rel x y
    intro x x1 y e h
    exact (beq_iff_eq.1 e) ▸ h
  | .fn .., hc, _, _, _, _, _ => by simp at hc
termination_by t => t.size T

end Lists

theorem Multi.mem_left {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β} (h : Multi r xs ys) {x : α}
    (hx : x ∈ xs) : ∃ y ∈ ys, r x y := by
  obtain ⟨zs, hf, hz⟩ := h
  obtain ⟨y, hy, hxy⟩ := forall2_mem_left hf x hx
  exact ⟨y, hz.mem_iff.1 hy, hxy⟩

namespace Step

section Rel
variable {d e : Ty}

/-- Instances of two machines of the same types. -/
def Instance.Rel (R : ValRen) {μ : MachineTys} {m : MachineBody T d e μ} {m' : MachineBody T' d e μ} (i : Instance ⟨μ, m⟩)
    (j : Instance ⟨μ, m'⟩) : Prop :=
  Ty.rel0 R μ.key i.key j.key ∧ Ty.rel0 R μ.state i.state j.state

def Instances.Rel (R : ValRen) {m : MachineV T d e} (l l' : Instances m) : Prop :=
  Multi (Instance.Rel R) l.1 l'.1

def Machines.Rel (R : ValRen) : {ms : List (MachineV T d e)} → Machines ms → Machines ms → Prop
  | _, .nil, .nil => True
  | _, .cons l rest, .cons l' rest' => Instances.Rel R l l' ∧ Machines.Rel R rest rest'

def Started.Rel (R : ValRen) (x : Requester T × RequestV T e) (y : Requester T' × RequestV T' e) : Prop :=
  Requester.Rel R x.1 y.1 ∧ RequestV.Rel R x.2 y.2

def Pending.Rel (R : Renaming) (p : Pending T e) (q : Pending T' e) : Prop :=
  R.wire.rel p.id q.id ∧ Requester.Rel R.ctr p.requester q.requester ∧ p.external = q.external ∧
    ExternalRequestV.Rel R.ctr p.request q.request

end Rel

def OutLine.Rel (R : Renaming) (o : OutLine T) (o' : OutLine T') : Prop :=
  R.wire.rel o.id o'.id ∧ o.external = o'.external ∧ o.name = o'.name ∧ WireVal.Rel R.ctr o.payload o'.payload

variable {v : ServiceV T}

def StateRel (R : Renaming) (s s' : State v) : Prop :=
  Ty.rel0 R.ctr v.data s.data s'.data ∧ Machines.Rel R.ctr s.machines s'.machines ∧
    Multi (Pending.Rel R) s.pending s'.pending ∧ R.ctr.point .ms s.now s'.now

def Acc.Rel (R : Renaming) (a a' : Acc v) : Prop :=
  StateRel R a.state a'.state ∧ Multi (Ty.rel0 R.ctr v.event) a.events a'.events ∧ Multi (OutLine.Rel R) a.out a'.out ∧
    Multi (fun x y : OwnSend v => OwnRequestV.Rel R.ctr x.1 y.1) a.own a'.own

def _root_.Tazuna.Ir.PartialBijection.Extends (W W' : PartialBijection) (N N' : Nat) : Prop := ∀ {i j}, i < N → j < N' → W.rel i j → W'.rel i j

theorem writes_of_declared (ds : List (String × (ExternalDeclaredV T))) {e : Ty} : (l : List (Requester T × RequestV T e)) → (N : Nat) →
    (∀ x ∈ l, ∃ r, x.2 = .external r ∧ (r.ownerIn ds).isSome) → ∃ ps, Forall2 (Writes ds) (l.zipIdx N) ps
  | [], _, _ => ⟨[], trivial⟩
  | (snd, req) :: l, N, h => by
    obtain ⟨ps, hps⟩ := writes_of_declared ds l (N + 1) fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨r, he, ho⟩ := h _ List.mem_cons_self
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 ho
    simp only at he
    subst he
    exact ⟨⟨N, snd, o, r⟩ :: ps, ⟨⟨r, o, rfl, ho, rfl⟩, hps⟩⟩

theorem Pending.rel_line {R : Renaming} {e : Ty} {p : Pending T e} {q : Pending T' e} (h : Pending.Rel R p q) :
    OutLine.Rel R p.line q.line := by
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _⟩⟩ := p
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _⟩⟩ := q
  obtain ⟨hid, _, hx, hr⟩ := h
  cases hr with
  | mk _ _ _ _ hv _ _ => exact ⟨hid, hx, rfl, .mk hv⟩

end Step

theorem Ty.rel0_deq_right {t : Ty} (hc : t.comparable T' = true) {x : t.den0 T} {y1 y : t.den0 T'} (h : Ty.rel0 R t x y1)
    (e : t.deq0 y1 y = true) : Ty.rel0 R t x y :=
  Ty.rel0_inv.2 (Ty.rel0_deq_left t hc (Ty.deq0_symm hc e) (Ty.rel0_inv.1 h))

theorem Ty.rel0_refl : (t : Ty) → t.comparable T = true → (x : t.den0 T) → Ty.rel0 ValRen.refl t x x
  | .int, _, _ => Ty.relWith_int.2 rfl
  | .str, _, _ => Ty.relWith_str.2 rfl
  | .span, _, _ => Ty.relWith_span.2 rfl
  | .bool, _, _ => Ty.relWith_bool.2 rfl
  | .point u, _, x => Ty.relWith_point.2 (by cases u; rfl; exact (Int.add_zero x).symm)
  | .param _, _, _ => by simp only [Ty.rel0, Ty.relWith]
  | .id, _, .named _ => Ty.relWith_id.2 (.inl ⟨_, rfl, rfl⟩)
  | .id, _, .fresh _ _ => Ty.relWith_id.2 (.inr ⟨_, _, _, rfl, rfl, rfl⟩)
  | .list t, h, _ => Ty.relWith_list.2 (forall2_refl_of fun y _ => Ty.rel0_refl t h y)
  | .bag t, h, _ => Ty.relWith_bag.2 (Multi.of_forall2 (forall2_refl_of fun y _ => Ty.rel0_refl t h y))
  | .table k w, h, _ => by
    simp only [Ty.comparable_table, Bool.and_eq_true] at h
    exact Ty.relWith_table.2 (Multi.of_forall2 (forall2_refl_of fun e _ => ⟨Ty.rel0_refl k h.1 e.1, Ty.rel0_refl w h.2 e.2⟩))
  | .tuple ts, h, x => Ty.relWith_tuple.2 (Dens.rel2_refl (fun t m a => Ty.rel0_refl t (Ty.comparables_iff.1 h t m) a) x)
  | .adt i args, h, x => Ty.relWith_adt.2 (Alts.rel2_refl (fun _ a => Dens.rel2_refl
      (fun t m b => Ty.rel0_refl t (Ty.comparable_adt_iff.1 h _ (List.get_mem _ _) t m) b) a) _)
  | .fn .., h, _ => by simp at h
  | .dsl k _, h, _ => by
    simp only [Ty.comparable_dsl, beq_iff_eq] at h
    subst h; exact Ty.relWith_dsl.2 rfl
termination_by t => t.size T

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
variable {d e : Ty}

structure _root_.Tazuna.Ir.MachineV.Equivariant (m : MachineV T d e) : Prop where
  key : m.key.comparable T = true
  self : ∀ R, m.toMachineBody.Rel R m.toMachineBody

theorem toBool_rel {a : Ty.bool.den0 T} {b : Ty.bool.den0 T'} (h : Ty.rel0 R Ty.bool a b) : Ty.toBool a = Ty.toBool b :=
  congrArg _ (Ty.relWith_bool.1 h)

theorem broken_rel {xs : Ty.rules.den0 T} {ys : Ty.rules.den0 T'} (h : Ty.rel0 R Ty.rules xs ys) : broken xs = broken ys :=
  go (Ty.relWith_list.1 h)
where
  go : {xs : Ty.rules.den0 T} → {ys : Ty.rules.den0 T'} → Forall2 (Ty.rel0 R (.tuple [.str, .bool])) xs ys → broken xs = broken ys
  | [], [], _ => rfl
  | (n, b, ()) :: xs, (n', b', ()) :: ys, ⟨hp, h⟩ => by
    obtain ⟨hn, hb, _⟩ := Ty.relWith_tuple.1 hp
    have hn : n = n' := Ty.relWith_str.1 hn
    subst hn
    have ih := go h
    unfold broken at ih ⊢
    erw [List.filterMap_cons, List.filterMap_cons, ih]
    dsimp only
    rw [toBool_rel hb]
  | [], _ :: _, h | _ :: _, [], h => h.elim

section
variable (hT : Program.Rel T T')
include hT

theorem rulesAt_rel {t : Ty} {x : t.den0 T} {x' : t.den0 T'} (hx : Ty.rel0 R t x x') :
    {rs : List (RuleV T t)} → {rs' : List (RuleV T' t)} → Forall2 (RuleV.Rel R) rs rs' →
    Ty.rel0 R Ty.rules (rulesAt rs x) (rulesAt rs' x')
  | [], [], _ => Ty.relWith_list.2 trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => Ty.relWith_list.2 ⟨Ty.relWith_tuple.2
      ⟨Ty.relWith_str.2 (Subtype.ext (congrArg (·.1) h.name)), h.holds.app hT (x, ()) (x', ()) ⟨hx, trivial⟩, trivial⟩,
      Ty.relWith_list.1 (rulesAt_rel hx hs)⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem broken_rulesAt_rel {t : Ty} {rs : List (RuleV T t)} {rs' : List (RuleV T' t)} (h : Forall2 (RuleV.Rel R) rs rs')
    {x : t.den0 T} {x' : t.den0 T'} (hx : Ty.rel0 R t x x') : broken (rulesAt rs x) = broken (rulesAt rs' x') :=
  broken_rel (rulesAt_rel hT hx h)

end

theorem timerVal_rel {st : Ty} {x : (Ty.option (Ty.timer st)).den0 T} {y : (Ty.option (Ty.timer st)).den0 T'}
    (h : Ty.rel0 R (Ty.option (Ty.timer st)) x y) :
    Option.Rel (fun a b => R.point .ms a.1 b.1 ∧ Ty.rel0 R st a.2 b.2) (timerVal x) (timerVal y) := by
  match x, y, h with
  | .inl (.inl (due, t, ()), ()), .inl (.inl (due', t', ()), ()), h =>
    obtain ⟨h1, -⟩ := Ty.relWith_prelude.1 h
    obtain ⟨hd, ht, -⟩ := Ty.relWith_prelude.1 h1
    exact .some ⟨Ty.relWith_point.1 hd, ht⟩
  | .inr _, .inr _, _ => exact .none
  | .inl _, .inr _, h | .inr _, .inl _, h => exact (Ty.relWith_prelude.1 h).elim

section
variable (hT : Program.Rel T T') {μ : MachineTys} {m : MachineBody T d e μ} {m' : MachineBody T' d e μ} (hm : m.Rel R m')
  {data : d.den0 T} {data' : d.den0 T'} (hdata : Ty.rel0 R d data data') {now now' : Int} (hnow : R.point .ms now now')
include hT hm hdata

theorem timerAt_rel {k : μ.key.den0 T} {k' : μ.key.den0 T'} (hk : Ty.rel0 R μ.key k k') {st : μ.state.den0 T}
    {st' : μ.state.den0 T'} (hst : Ty.rel0 R μ.state st st') :
    Option.Rel (fun a b => R.point .ms a.1 b.1 ∧ Ty.rel0 R μ.state a.2 b.2) (MachineV.timerAt ⟨μ, m⟩ data k st)
      (MachineV.timerAt ⟨μ, m'⟩ data' k' st') := by
  have ht := hm.timers
  unfold MachineV.timerAt MachineV.timerFn
  dsimp only
  revert ht
  generalize m.timers = t
  generalize m'.timers = t'
  intro ht
  cases ht with
  | none => exact .none
  | some h =>
    cases h with
    | mk hdue _ => exact timerVal_rel (hdue.app hT _ _ ⟨Ty.relWith_prelude.2 ⟨hdata, hk, hst, trivial⟩, trivial⟩)

include hnow

theorem enter_rel {k : μ.key.den0 T} {k' : μ.key.den0 T'} (hk : Ty.rel0 R μ.key k k')
    {st : μ.state.den0 T} {st' : μ.state.den0 T'} (hst : Ty.rel0 R μ.state st st') :
    Instance.Rel R (enter ⟨μ, m⟩ data now k st).1 (enter ⟨μ, m'⟩ data' now' k' st').1 ∧
      Forall2 (Started.Rel R) (enter ⟨μ, m⟩ data now k st).2 (enter ⟨μ, m'⟩ data' now' k' st').2 := by
  have hctx : Ty.rel0 R (.tuple [Ty.machineContext d μ.key μ.state]) (.inl (data, k, st, now, ()), ())
      (.inl (data', k', st', now', ()), ()) :=
    Ty.relWith_tuple.2 ⟨Ty.relWith_prelude.2 ⟨hdata, hk, hst, Ty.relWith_point.2 hnow, trivial⟩, trivial⟩
  refine ⟨⟨hk, hst⟩, ?_⟩
  exact forall2_map2 (fun _ _ h => ⟨hm.name ▸ .machine _ (.mk hk), Ty.relWith_dsl.1 h⟩)
    (Ty.relWith_list.1 (RequestFun.apply_rel hT hm.entry hctx))

end

theorem find_rel {m : MachineV T d e} (hm : m.Equivariant) {l l' : Instances m} (hl : Instances.Rel R l l')
    {k k' : m.key.den0 T} (hk : Ty.rel0 R m.key k k') :
    Option.Rel (Instance.Rel R) (l.1.find? (m.key.deq0 k ·.key)) (l'.1.find? (m.key.deq0 k' ·.key)) := by
  obtain ⟨zs, h, hz⟩ := hl
  have h1 := forall2_find? (p := (m.key.deq0 k ·.key)) (q := (m.key.deq0 k' ·.key))
    (fun a b hab => Ty.rel0_deq m.key hm.key hm.key hk hab.1) h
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

def Reacted.Rel (R : ValRen) {μ : MachineTys} {m : MachineBody T d e μ} {m' : MachineBody T' d e μ}
    (p : Instance ⟨μ, m⟩ × List (Requester T × RequestV T e)) (q : Instance ⟨μ, m'⟩ × List (Requester T' × RequestV T' e)) :
    Prop :=
  Instance.Rel R p.1 q.1 ∧ Forall2 (Started.Rel R) p.2 q.2

section
variable (hT : Program.Rel T T') {μ : MachineTys} {m : MachineBody T d e μ} {m' : MachineBody T' d e μ} (hm : m.Rel R m')
  {data : d.den0 T} {data' : d.den0 T'} (hdata : Ty.rel0 R d data data')
include hT hm hdata

theorem reactKey_of_find {insts : List (Instance ⟨μ, m⟩)} {insts' : List (Instance ⟨μ, m'⟩)} {now now' : Int}
    (hnow : R.point .ms now now') {ev : e.den0 T} {ev' : e.den0 T'} (hev : Ty.rel0 R e ev ev') {k : μ.key.den0 T}
    {k' : μ.key.den0 T'} (hk : Ty.rel0 R μ.key k k')
    (hf : Option.Rel (Instance.Rel R) (insts.find? (μ.key.deq0 k ·.key)) (insts'.find? (μ.key.deq0 k' ·.key))) :
    Reacted.Rel R (reactKey ⟨μ, m⟩ insts data now ev k) (reactKey ⟨μ, m'⟩ insts' data' now' ev' k') := by
  unfold reactKey
  rw [Ty.eqWith_eq, Ty.eqWith_eq]
  revert hf
  generalize insts.find? _ = a
  generalize insts'.find? _ = b
  intro hf
  cases hf with
  | none => exact enter_rel hT hm hdata hnow hk hm.initial
  | @some i i' hi =>
    dsimp only
    have hon := hm.on.app hT (.inl (data, k, i.state, now, ()), ev, ())
      (.inl (data', k', i'.state, now', ()), ev', ())
      ⟨Ty.relWith_prelude.2 ⟨hdata, hk, hi.2, Ty.relWith_point.2 hnow, trivial⟩, hev, trivial⟩
    revert hon
    generalize m.on.fn (.inl (data, k, i.state, now, ()), ev, ()) = x
    generalize m'.on.fn (.inl (data', k', i'.state, now', ()), ev', ()) = y
    intro hon
    match x, y, hon with
    | .inr (.inl (s, ())), .inr (.inl (s', ())), h => exact enter_rel hT hm hdata hnow hk (Ty.relWith_prelude.1 h).1
    | .inl (), .inl (), _ => exact ⟨⟨hk, hi.2⟩, trivial⟩
    | .inl _, .inr _, h | .inr _, .inl _, h | .inr (.inl _), .inr (.inr _), h | .inr (.inr _), .inr (.inl _), h =>
      exact (Ty.relWith_prelude.1 h).elim

theorem instanceKeys_rel (hc : μ.key.comparable T = true) (hc' : μ.key.comparable T' = true) :
    Multi (Ty.rel0 R μ.key) (dedupBy μ.key.deq0 (m.instances.fn (data, ())))
      (dedupBy μ.key.deq0 (m'.instances.fn (data', ()))) := by
  obtain ⟨zs, h, hz⟩ := Ty.relWith_bag.1 (hm.instances.app hT (data, ()) (data', ()) ⟨hdata, trivial⟩)
  exact ((Multi.of_forall2 (forall2_dedupBy (f := μ.key.deq0) (f' := μ.key.deq0)
    (fun _ _ _ _ => Ty.rel0_deq μ.key hc hc') h)).comp
    (dedupBy_perm_multi (Ty.canon_iff μ.key hc') hz)).imp fun _ _ ⟨_, h1, h2⟩ => Ty.rel0_deq_right hc' h1 h2

end

theorem reactKey_rel {m : MachineV T d e} (hm : m.Equivariant) {insts insts' : Instances m} (hl : Instances.Rel R insts insts')
    {data data' : d.den0 T} (hdata : Ty.rel0 R d data data') {now now' : Int} (hnow : R.point .ms now now')
    {ev ev' : e.den0 T} (hev : Ty.rel0 R e ev ev') {k k' : m.key.den0 T} (hk : Ty.rel0 R m.key k k') :
    Reacted.Rel R (reactKey m insts.1 data now ev k) (reactKey m insts'.1 data' now' ev' k') :=
  reactKey_of_find (.refl T) (hm.self R) hdata hnow hev hk (find_rel hm hl hk)

theorem machineStep_rel {m : MachineV T d e} (hm : m.Equivariant) {data data' : d.den0 T}
    (hdata : Ty.rel0 R d data data') {now now' : Int} (hnow : R.point .ms now now') {ev ev' : e.den0 T}
    (hev : Ty.rel0 R e ev ev') {insts insts' : Instances m} (hl : Instances.Rel R insts insts') :
    Instances.Rel R (machineStep data now ev m insts).1 (machineStep data' now' ev' m insts').1 ∧
      Multi (Started.Rel R) (machineStep data now ev m insts).2 (machineStep data' now' ev' m insts').2 := by
  have hd := instanceKeys_rel (.refl T) (hm.self R) hdata hm.key hm.key
  simp only [Ty.deq0, ← Ty.eqWith_eq] at hd
  have hs : Multi (Ty.rel0 R m.key) (Ty.sortBy m.key (dedupBy (Ty.eqWith Dsl.base T m.key) (m.instances.fn (data, ()))))
      (Ty.sortBy m.key (dedupBy (Ty.eqWith Dsl.base T m.key) (m.instances.fn (data', ())))) :=
    (hd.perm_left (List.mergeSort_perm _ _).symm).perm_right (List.mergeSort_perm _ _).symm
  have hr := hs.map (r' := Reacted.Rel R) (fun _ _ hk => reactKey_rel hm hl hdata hnow hev hk)
  exact ⟨hr.map fun _ _ h => h.1, hr.flatMap fun _ _ h => Multi.of_forall2 h.2⟩

theorem reactMachines_rel {data data' : d.den0 T} (hdata : Ty.rel0 R d data data')
    {now now' : Int} (hnow : R.point .ms now now') {ev ev' : e.den0 T} (hev : Ty.rel0 R e ev ev') :
    {ms : List (MachineV T d e)} → (∀ m ∈ ms, m.Equivariant) → {l l' : Machines ms} → Machines.Rel R l l' →
    Machines.Rel R (reactMachines data now ev l).1 (reactMachines data' now' ev' l').1 ∧
      Multi (Started.Rel R) (reactMachines data now ev l).2 (reactMachines data' now' ev' l').2
  | [], _, .nil, .nil, _ => ⟨trivial, Multi.nil⟩
  | _ :: _, hms, .cons _ _, .cons _ _, h => by
    obtain ⟨hx, hrest⟩ := h
    have h1 := machineStep_rel (hms _ List.mem_cons_self) hdata hnow hev hx
    have h2 := reactMachines_rel hdata hnow hev (fun m h => hms m (List.mem_cons_of_mem _ h)) hrest
    simp only [reactMachines]
    exact ⟨⟨h1.1, h2.1⟩, h1.2.append h2.2⟩

end Machine

variable {v : ServiceV T}

structure _root_.Tazuna.Ir.ServiceV.Equivariant (v : ServiceV T) : Prop where
  caller : v.caller.comparable T = true
  keys : ∀ m ∈ v.machines, m.key.comparable T = true
  states : ∀ m ∈ v.machines, m.state.comparable T = true
  self : ∀ R, v.Self R

theorem _root_.Tazuna.Ir.ServiceV.Equivariant.machines (hv : v.Equivariant) : ∀ m ∈ v.machines, m.Equivariant :=
  fun m hm => ⟨hv.keys m hm, fun R => (MachineV.rel_iff R).1 (forall2_self (hv.self R).machines m hm)⟩

section Self
variable (hv : v.Equivariant) (R : ValRen)
include hv

theorem _root_.Tazuna.Ir.ServiceV.Equivariant.command {x : CommandV T v.data v.event v.caller} (hx : x ∈ v.commands) : x.Rel R x :=
  forall2_self (DeclaredV.rel_commands R (hv.self R).declarations) x hx

theorem _root_.Tazuna.Ir.ServiceV.Equivariant.query {x : QueryV T v.data v.caller} (hx : x ∈ v.queries) : x.Rel R x :=
  forall2_self (DeclaredV.rel_queries R (hv.self R).declarations) x hx

theorem _root_.Tazuna.Ir.ServiceV.Equivariant.ownCommand {x : OwnCommandV T v.data v.event} (hx : x ∈ v.ownCommands) : x.Rel R x :=
  forall2_self (DeclaredV.rel_ownCommands R (hv.self R).declarations) x hx

theorem _root_.Tazuna.Ir.ServiceV.Equivariant.ownQuery {x : OwnQueryV T v.data} (hx : x ∈ v.ownQueries) : x.Rel R x :=
  forall2_self (DeclaredV.rel_ownQueries R (hv.self R).declarations) x hx

end Self

theorem react_rel (hv : v.Equivariant) {R : Renaming} {s s' : State v} (hs : StateRel R s s')
    {ev ev' : v.event.den0 T} (hev : Ty.rel0 R.ctr v.event ev ev') :
    StateRel R (react s ev).1 (react s' ev').1 ∧
      Multi (Started.Rel R.ctr) (react s ev).2 (react s' ev').2 := by
  obtain ⟨hdata, hmach, hpend, hnow⟩ := hs
  have hdata' : Ty.rel0 R.ctr v.data (v.apply.fn (.inl (s.data, s.now, ()), ev, ()))
      (v.apply.fn (.inl (s'.data, s'.now, ()), ev', ())) :=
    (hv.self R.ctr).apply.app (.refl T) _ _ ⟨Ty.relWith_adt.2 ⟨hdata, Ty.relWith_point.2 hnow, trivial⟩, hev, trivial⟩
  have hm := reactMachines_rel hdata' hnow hev hv.machines hmach
  unfold react
  dsimp only
  refine ⟨⟨hdata', hm.1, hpend, hnow⟩, hm.2.append (Multi.of_forall2 ?_)⟩
  have hx : ∀ x ∈ v.reactions, Forall2 (Started.Rel R.ctr)
      ((x.requestsAt ev (v.apply.fn (.inl (s.data, s.now, ()), ev, ())) s.now).map (.reaction x.name, ·))
      ((x.requestsAt ev' (v.apply.fn (.inl (s'.data, s'.now, ()), ev', ())) s'.now).map (.reaction x.name, ·)) :=
    fun x hx => forall2_map2 (fun _ _ h => ⟨.reaction x.name, Ty.relWith_dsl.1 h⟩)
      (Ty.relWith_list.1 (RequestFun.apply_rel (.refl T) (forall2_self (hv.self R.ctr).reactions x hx).react
        (by exact Ty.relWith_tuple.2 ⟨Ty.relWith_adt.2 ⟨hdata', Ty.relWith_point.2 hnow, trivial⟩, hev, trivial⟩)))
  clear hm hpend
  revert hx
  induction v.reactions with
  | nil => intro; trivial
  | cons x xs ih =>
    intro hx
    simp only [List.flatMap_cons]
    exact forall2_append (hx x List.mem_cons_self) (ih fun y hy => hx y (List.mem_cons_of_mem _ hy))

theorem admit_rel (hT : Program.Rel T T') {R : ValRen} {c i : Ty} (hc : c.comparable T = true) (hc' : c.comparable T' = true)
    {callers : { xs : List (c.den0 T) // xs ≠ [] }} {callers' : { xs : List (c.den0 T') // xs ≠ [] }}
        (hcl : Ty.rel0 R (.list c) callers.1 callers'.1)
    {validates : List (RuleV T i)} {validates' : List (RuleV T' i)} (hacc : Forall2 (RuleV.Rel R) validates validates')
    {x : c.den0 T} {x' : c.den0 T'} (hx : Ty.rel0 R c x x') {y : i.den0 T} {y' : i.den0 T'} (hy : Ty.rel0 R i y y') :
    admit callers validates x y = admit callers' validates' x' y' := by
  unfold admit
  rw [Ty.eqWith_eq, Ty.eqWith_eq, forall2_any (q := c.deq0 x') (fun a b hab => Ty.rel0_deq c hc hc' hx hab) (Ty.relWith_list.1 hcl),
    broken_rulesAt_rel hT hacc hy]

theorem okNil_rel {R : ValRen} {j : Ty} : Ty.rel0 (T := T) (T' := T') R (Ty.result Ty.nil j) okNil okNil :=
  Ty.relWith_prelude.2 ⟨Ty.relWith_prelude.2 trivial, trivial⟩

end Step

section Inverse

theorem Fun.Rel.inv {R : ValRen} {t : Ty} {f : Fun T t} {g : Fun T' t} (h : Fun.Rel R f g) : Fun.Rel R.inv g f := by
  obtain ⟨⟨Γ, s, env⟩, ht⟩ := f
  obtain ⟨⟨Γ', s', env'⟩, ht'⟩ := g
  cases h with
  | mk hs he => exact .mk hs.symm (Ty.rel0_inv.1 he)

theorem WireVal.Rel.inv {R : ValRen} {x : WireVal T} {y : WireVal T'} (h : WireVal.Rel R x y) : WireVal.Rel R.inv y x := by
  cases h with | mk h => exact .mk (Ty.rel0_inv.1 h)

theorem Requester.Rel.inv {R : ValRen} {x : Requester T} {y : Requester T'} (h : Requester.Rel R x y) : Requester.Rel R.inv y x := by
  cases h with
  | machine _ h => exact .machine _ (WireVal.Rel.inv h)
  | reaction _ => exact .reaction _

theorem ExternalRequestV.Rel.inv {R : ValRen} {e : Ty} {x : ExternalRequestV T e} {y : ExternalRequestV T' e}
    (h : ExternalRequestV.Rel R x y) : ExternalRequestV.Rel R.inv y x := by
  cases h with
  | mk _ _ _ _ hv hh ho =>
    refine .mk _ _ _ _ (Ty.rel0_inv.1 hv) ?_ (Fun.Rel.inv ho)
    cases hh with
    | command => exact .command
    | query h => exact .query (Fun.Rel.inv h)

namespace Step
variable {d e : Ty}

theorem Instance.Rel.inv {R : ValRen} {μ : MachineTys} {m : MachineBody T d e μ} {m' : MachineBody T' d e μ} {i : Instance ⟨μ, m⟩}
    {j : Instance ⟨μ, m'⟩} (h : Instance.Rel R i j) : Instance.Rel R.inv j i := by
  obtain ⟨hk, hs⟩ := h
  exact ⟨Ty.rel0_inv.1 hk, Ty.rel0_inv.1 hs⟩

theorem Pending.Rel.inv {R : Renaming} {p : Pending T e} {q : Pending T' e} (h : Pending.Rel R p q) : Pending.Rel R.inv q p :=
  ⟨h.1, h.2.1.inv, h.2.2.1.symm, h.2.2.2.inv⟩

end Step

end Inverse

theorem _root_.Tazuna.Ir.StructureFreeSite.fn_rel {R : ValRen} {Γ : List Ty} {t : Ty} (s : StructureFreeSite T Γ t) {env env' : (Ty.tuple Γ).den0 T}
    (h : Ty.rel0 R (.tuple Γ) env env') : Fun.Rel R (s.fn env) (s.fn env') :=
  Fun.rel_iff.2 ⟨env', rfl, h⟩

theorem CheckedSpec.equivariant (c : CheckedSpec T W) : ∀ v ∈ c.spec.services, v.Equivariant := by
  intro v hv
  have hk := c.checked v hv
  refine ⟨?_, fun m hm => (hk.machinesComparable m hm).1, fun m hm => (hk.machinesComparable m hm).2, fun R => ?_⟩
  · exact comparable_of_embeddable _ (stateTysOk_iff.1 hk.stateTysOk).2.2.2.2.1
  · exact c.self R v hv

end Tazuna.Ir
