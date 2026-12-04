import Tazuna.Linter

/-! The generic list lemmas: `Forall2`, `Multi` (related as multisets) and their lemmas, and the lemmas on maps,
permutations and `Nodup` the proofs share. Core Lean has no `List.Forall₂`. -/

namespace Tazuna.Ir

section
variable {α α' β β' γ δ ε : Type}

/-- `R` relates the lists item by item. -/
def Forall2 (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Forall2 R as bs
  | _, _ => False

theorem forall2_length {R : α → β → Prop} : {as : List α} → {bs : List β} → Forall2 R as bs →
    as.length = bs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨_, h⟩ => congrArg (· + 1) (forall2_length h)

theorem forall2_drop {R : α → β → Prop} : (n : Nat) → {as : List α} → {bs : List β} → Forall2 R as bs →
    Forall2 R (as.drop n) (bs.drop n)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: _, _ :: _, ⟨_, h⟩ => forall2_drop n h

theorem forall2_imp {R R' : α → β → Prop} (h : ∀ a b, R a b → R' a b) :
    {as : List α} → {bs : List β} → Forall2 R as bs → Forall2 R' as bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hab, hs⟩ => ⟨h _ _ hab, forall2_imp h hs⟩

theorem forall2_flip {R : α → β → Prop} : {as : List α} → {bs : List β} → Forall2 R as bs →
    Forall2 (fun b a => R a b) bs as
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨h, forall2_flip hs⟩

/-- Related lists read the other way round relate under a relation that reads each pair the other way round. -/
theorem Forall2.inv {r : α → β → Prop} {r' : β → α → Prop} (h : ∀ a b, r a b → r' b a) :
    {xs : List α} → {ys : List β} → Forall2 r xs ys → Forall2 r' ys xs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, hs⟩ => ⟨h _ _ h1, Forall2.inv h hs⟩

theorem forall2_map {R : α → β → Prop} {R' : α' → β → Prop} (f : α → α') (hf : ∀ a b, R a b → R' (f a) b) :
    {as : List α} → {bs : List β} → Forall2 R as bs → Forall2 R' (as.map f) bs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨hf _ _ h, forall2_map f hf hs⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem forall2_map_right {R : α → β → Prop} {R' : α → β' → Prop} (f : β → β')
    (hf : ∀ a b, R a b → R' a (f b)) : {as : List α} → {bs : List β} → Forall2 R as bs → Forall2 R' as (bs.map f)
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨hf _ _ h, forall2_map_right f hf hs⟩

theorem forall2_map_eq {R : α → β → Prop} (f : α → γ) (g : β → γ) (h : ∀ a b, R a b → f a = g b) :
    {as : List α} → {bs : List β} → Forall2 R as bs → as.map f = bs.map g
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨hab, hs⟩ => by simp only [List.map_cons, h _ _ hab, forall2_map_eq f g h hs]

theorem forall2_snd {R : α → β × γ → Prop} : {as : List α} → {bs : List (β × γ)} → Forall2 R as bs →
    Forall2 (fun a c => ∃ b, R a (b, c)) as (bs.map (·.2))
  | [], [], _ => trivial
  | _ :: _, (b, _) :: _, ⟨h, hs⟩ => ⟨⟨b, h⟩, forall2_snd hs⟩

theorem forall2_of_pairs {R : α → β → Prop} : (ps : List (α × β)) → (∀ p ∈ ps, R p.1 p.2) →
    Forall2 R (ps.map (·.1)) (ps.map (·.2))
  | [], _ => trivial
  | p :: ps, h => ⟨h p (by simp), forall2_of_pairs ps fun q hq => h q (by simp [hq])⟩

theorem forall2_zip {R : α → β → Prop} : {as : List α} → {bs : List β} → Forall2 R as bs →
    ∀ p ∈ as.zip bs, R p.1 p.2
  | [], [], _, _, hp => by simp at hp
  | _ :: _, _ :: _, ⟨h, hs⟩, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h
    · exact forall2_zip hs p hp

theorem forall2_and_left {R : α → β → Prop} {P : α → Prop} : {as : List α} → {bs : List β} → Forall2 R as bs →
    (∀ a ∈ as, P a) → Forall2 (fun a b => P a ∧ R a b) as bs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩, hP => ⟨⟨hP _ (by simp), h⟩, forall2_and_left hs fun a ha => hP a (by simp [ha])⟩

theorem forall2_zip_left {R : α × β → γ × δ → Prop} : {as : List α} → {bs : List β} →
    {cs : List (γ × δ)} → as.length ≤ bs.length → Forall2 R (as.zip bs) cs →
    Forall2 (fun a d => ∃ b q, R (a, b) q ∧ d = q.2) as (cs.map (·.2))
  | [], _, [], _, _ => trivial
  | a :: as, b :: bs, q :: cs, hl, ⟨h, hs⟩ =>
    ⟨⟨b, q, h, rfl⟩, forall2_zip_left (by simp at hl; omega) hs⟩
  | _ :: _, [], _, hl, _ => by simp at hl
  | [], _, _ :: _, _, h => by cases ‹List _› <;> exact h.elim
  | _ :: _, _ :: _, [], _, h => h.elim

theorem forall2_zipIdx_length {R : α × Nat → β → Prop} (xs : List α) (n0 : Nat) {ps : List β}
    (h : Forall2 R (xs.zipIdx n0) ps) : ps.length = xs.length := by
  rw [← forall2_length h, List.length_zipIdx]

/-- Sorting two related lists by orders that agree on related items keeps them related. -/
theorem forall2_mergeSort {R : α → β → Prop} {le : α → α → Bool} {le' : β → β → Bool} {as : List α} {bs : List β}
    (h : Forall2 R as bs) (hle : ∀ a b a' b', R a a' → R b b' → le a b = le' a' b') :
    Forall2 R (as.mergeSort le) (bs.mergeSort le') := by
  have hl := forall2_length h
  have hz := forall2_zip h
  let P := as.zip bs
  have h1 : (P.mergeSort fun p q => le p.1 q.1).map (·.1) = as.mergeSort le := by
    rw [List.map_mergeSort (s := le) (fun _ _ _ _ => rfl)]
    simp [P, List.map_fst_zip, hl]
  have h2 : (P.mergeSort fun p q => le p.1 q.1).map (·.2) = bs.mergeSort le' := by
    rw [List.map_mergeSort (s := le') (fun p hp q hq => hle _ _ _ _ (hz p hp) (hz q hq))]
    simp [List.map_snd_zip, hl]
  rw [← h1, ← h2]
  exact forall2_of_pairs _ fun p hp => hz p ((List.mem_mergeSort).1 hp)

theorem forall2_flatMap {R : α → β → Prop} {f : α → List γ} {g : β → List γ} (hfg : ∀ a b, R a b → f a = g b) :
    {as : List α} → {bs : List β} → Forall2 R as bs → as.flatMap f = bs.flatMap g
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h, hs⟩ => by simp only [List.flatMap_cons]; rw [hfg _ _ h, forall2_flatMap hfg hs]

theorem forall2_append {R : α → β → Prop} : {a a' : List α} → {b b' : List β} → Forall2 R a b →
    Forall2 R a' b' → Forall2 R (a ++ a') (b ++ b')
  | [], _, [], _, _, h => h
  | _ :: _, _, _ :: _, _, ⟨h1, h2⟩, h => ⟨h1, forall2_append h2 h⟩

theorem forall2_append_one {R : α → β → Prop} {a : α} {b : β} (hab : R a b) :
    {as : List α} → {bs : List β} → Forall2 R as bs → Forall2 R (as ++ [a]) (bs ++ [b])
  | [], [], _ => ⟨hab, trivial⟩
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨h, forall2_append_one hab hs⟩

theorem forall2_split {R : α → β → Prop} : (as as' : List α) → {bs : List β} →
    Forall2 R (as ++ as') bs →
    ∃ bs1 bs2, bs = bs1 ++ bs2 ∧ Forall2 R as bs1 ∧ Forall2 R as' bs2
  | [], _, bs, h => ⟨[], bs, rfl, trivial, h⟩
  | _ :: as, as', b :: bs, ⟨h1, h2⟩ => by
    obtain ⟨bs1, bs2, rfl, h3, h4⟩ := forall2_split as as' h2
    exact ⟨b :: bs1, bs2, rfl, ⟨h1, h3⟩, h4⟩
  | _ :: _, _, [], h => h.elim

theorem forall2_eraseIdx {r : α → β → Prop} : {xs : List α} → {ys : List β} → Forall2 r xs ys →
    (i : Nat) → Forall2 r (xs.eraseIdx i) (ys.eraseIdx i)
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, ⟨_, h⟩, 0 => h
  | _ :: _, _ :: _, ⟨h1, h⟩, i + 1 => ⟨h1, forall2_eraseIdx h i⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

theorem forall2_ofFn {r : α → β → Prop} : {m m' : Nat} → (hm : m = m') → {F : Fin m → α} → {F' : Fin m' → β} →
    (∀ i : Fin m, r (F i) (F' (Fin.cast hm i))) → Forall2 r (List.ofFn F) (List.ofFn F')
  | 0, _, rfl, _, _, _ => by simp [Forall2]
  | m + 1, _, rfl, F, F', h => by
    simp only [List.ofFn_succ]
    exact ⟨by simpa using h 0, forall2_ofFn rfl fun i => by simpa using h i.succ⟩

theorem forall2_flatMap_fst {r : α → β → Prop} : {xs : List (List α × γ)} → {ys : List (List β × δ)} →
    Forall2 (fun x y => Forall2 r x.1 y.1) xs ys → Forall2 r (xs.flatMap (·.1)) (ys.flatMap (·.1))
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => by simp only [List.flatMap_cons]; exact forall2_append h (forall2_flatMap_fst hs)
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem forall2_getElem? {R : α → β → Prop} : {as : List α} → {bs : List β} → Forall2 R as bs →
    {i : Nat} → {a : α} → as[i]? = some a → ∃ b, bs[i]? = some b ∧ R a b
  | [], [], _, _, _, h => by cases h
  | _ :: _, _ :: _, ⟨hab, _⟩, 0, _, h => by cases h; exact ⟨_, rfl, hab⟩
  | _ :: _, _ :: _, ⟨_, hs⟩, i + 1, _, h => forall2_getElem? hs (i := i) (by simpa using h)

theorem forall2_mem_left {R : α → β → Prop} : {as : List α} → {bs : List β} → Forall2 R as bs → ∀ a ∈ as,
    ∃ b ∈ bs, R a b
  | [], [], _, _, ha => by simp at ha
  | a :: as, b :: bs, ⟨h, hs⟩, a', ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨b, by simp, h⟩
    · obtain ⟨b', hb', h'⟩ := forall2_mem_left hs a' ha; exact ⟨b', by simp [hb'], h'⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

theorem forall2_mem_right {R : α → β → Prop} : {as : List α} → {bs : List β} → Forall2 R as bs → ∀ b ∈ bs,
    ∃ a ∈ as, R a b
  | [], [], _, _, hb => by simp at hb
  | a :: as, b :: bs, ⟨h, hs⟩, b', hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨a, by simp, h⟩
    · obtain ⟨a', ha', h'⟩ := forall2_mem_right hs b' hb; exact ⟨a', by simp [ha'], h'⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

/-- Forall2 survives reordering the right list, with the left list reordered alike. -/
theorem forall2_perm {R : α → β → Prop} {bs bs' : List β} (hp : bs.Perm bs') :
    ∀ {as : List α}, Forall2 R as bs → ∃ as', as'.Perm as ∧ Forall2 R as' bs' := by
  induction hp with
  | nil => intro as h; exact ⟨as, List.Perm.refl _, h⟩
  | cons b _ ih =>
    intro as h
    match as, h with
    | a :: as, ⟨hab, h⟩ =>
      obtain ⟨as', hp', h'⟩ := ih h
      exact ⟨a :: as', hp'.cons a, hab, h'⟩
  | swap b c l =>
    intro as h
    match as, h with
    | a1 :: a2 :: as, ⟨h1, h2, h⟩ => exact ⟨a2 :: a1 :: as, List.Perm.swap a1 a2 as, h2, h1, h⟩
  | trans _ _ ih1 ih2 =>
    intro as h
    obtain ⟨as1, hp1, h1⟩ := ih1 h
    obtain ⟨as2, hp2, h2⟩ := ih2 h1
    exact ⟨as2, hp2.trans hp1, h2⟩

theorem mapM_ok (g : α → Except ε β) : (xs : List α) → (ys : List β) → xs.mapM g = .ok ys →
    Forall2 (fun x y => g x = .ok y) xs ys
  | [], ys, h => by simp [List.mapM_nil, pure, Except.pure] at h; subst h; trivial
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    cases hx : g x with
    | error e => simp [hx, bind, Except.bind] at h
    | ok y =>
      cases hxs : xs.mapM g with
      | error e => simp [hx, hxs, bind, Except.bind] at h
      | ok ys' =>
        simp [hx, hxs, bind, Except.bind, pure, Except.pure] at h
        subst h
        exact ⟨hx, mapM_ok g xs ys' hxs⟩

theorem forall2_mapM_map (g : α → Except ε γ) (p : γ → δ) {S : List α} {outs : List γ}
    (h : S.mapM g = .ok outs) : Forall2 (fun sl r => ∃ o, g sl = .ok o ∧ r = p o) S (outs.map p) :=
  go (mapM_ok g S outs h)
where
  go : {S : List α} → {outs : List γ} → Forall2 (fun x y => g x = .ok y) S outs →
      Forall2 (fun sl r => ∃ o, g sl = .ok o ∧ r = p o) S (outs.map p)
    | [], [], _ => trivial
    | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨⟨_, h, rfl⟩, go hs⟩
    | [], _ :: _, h | _ :: _, [], h => h.elim

theorem forall2_comp {r1 : α → β → Prop} {r2 : β → γ → Prop} :
    {xs : List α} → {ys : List β} → {zs : List γ} → Forall2 r1 xs ys → Forall2 r2 ys zs →
    Forall2 (fun a c => ∃ b, r1 a b ∧ r2 b c) xs zs
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h1, h⟩, ⟨h1', h'⟩ => ⟨⟨_, h1, h1'⟩, forall2_comp h h'⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ | _, [], _ :: _, _, h | _, _ :: _, [], _, h => h.elim

theorem perm_eraseIdx {α : Type} : (xs : List α) → (i : Nat) → (h : i < xs.length) → xs.Perm (xs[i] :: xs.eraseIdx i)
  | x :: xs, 0, _ => .refl _
  | x :: xs, i + 1, h => by
    simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
    exact ((perm_eraseIdx xs i (by simpa using h)).cons x).trans (List.Perm.swap _ _ _)

theorem forall2_self {α : Type} {r : α → α → Prop} : {xs : List α} → Forall2 r xs xs → ∀ x ∈ xs, r x x
  | _ :: _, ⟨h, _⟩, _, .head _ => h
  | _ :: _, ⟨_, h⟩, x, .tail _ hx => forall2_self h x hx

theorem forall2_self_of {α β : Type} {r : α → β → Prop} {s : α → α → Prop} (h : ∀ a b, r a b → s a a) :
    {xs : List α} → {ys : List β} → Forall2 r xs ys → Forall2 s xs xs
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hx, hxs⟩ => ⟨h _ _ hx, forall2_self_of h hxs⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem forall2_refl_of {α : Type} {r : α → α → Prop} : {xs : List α} → (∀ x ∈ xs, r x x) → Forall2 r xs xs
  | [], _ => trivial
  | _ :: _, h => ⟨h _ List.mem_cons_self, forall2_refl_of fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem mapM_forall2 {f : α → Option β} : {as : List α} → {bs : List β} → as.mapM f = some bs →
    Forall2 (fun a b => f a = some b) as bs
  | [], bs, h => by simp at h; subst h; trivial
  | a :: as, bs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs', hbs', rfl⟩ := h
    exact ⟨hb, mapM_forall2 hbs'⟩

end

/-- Lists related as multisets: item by item once the second is reordered. -/
def Multi {α β : Type} (r : α → β → Prop) (xs : List α) (ys : List β) : Prop := ∃ zs, Forall2 r xs zs ∧ zs.Perm ys

section Multi
variable {α β γ δ : Type} {r : α → β → Prop}

theorem forall2_perm_left {as as' : List α} (hp : as.Perm as') {bs : List β} (h : Forall2 r as bs) :
    ∃ bs', bs.Perm bs' ∧ Forall2 r as' bs' := by
  obtain ⟨bs', hp', h'⟩ := forall2_perm (R := fun b a => r a b) hp (forall2_flip h)
  exact ⟨bs', hp'.symm, forall2_flip h'⟩

theorem Multi.of_forall2 {xs : List α} {ys : List β} (h : Forall2 r xs ys) : Multi r xs ys := ⟨ys, h, .refl _⟩

theorem Multi.perm_left {xs xs' : List α} {ys : List β} (hp : xs.Perm xs') : Multi r xs ys → Multi r xs' ys
  | ⟨_, h, hz⟩ => let ⟨zs', hp', h'⟩ := forall2_perm_left hp h; ⟨zs', h', hp'.symm.trans hz⟩

theorem Multi.perm_right {xs : List α} {ys ys' : List β} (hp : ys.Perm ys') : Multi r xs ys → Multi r xs ys'
  | ⟨zs, h, hz⟩ => ⟨zs, h, hz.trans hp⟩

theorem Multi.flip {xs : List α} {ys : List β} : Multi r xs ys → Multi (fun b a => r a b) ys xs
  | ⟨_, h, hz⟩ => (Multi.of_forall2 (forall2_flip h)).perm_left hz

theorem Multi.imp {r' : α → β → Prop} (hr : ∀ a b, r a b → r' a b) {xs : List α} {ys : List β} :
    Multi r xs ys → Multi r' xs ys
  | ⟨zs, h, hz⟩ => ⟨zs, forall2_imp hr h, hz⟩

theorem Multi.length_eq {xs : List α} {ys : List β} : Multi r xs ys → xs.length = ys.length
  | ⟨_, h, hz⟩ => (forall2_length h).trans hz.length_eq

theorem Multi.nil : Multi r ([] : List α) ([] : List β) := ⟨[], trivial, .nil⟩

theorem Multi.cons {a : α} {b : β} {xs : List α} {ys : List β} (hab : r a b) : Multi r xs ys → Multi r (a :: xs) (b :: ys)
  | ⟨zs, h, hz⟩ => ⟨b :: zs, ⟨hab, h⟩, hz.cons b⟩

theorem Multi.append {xs xs' : List α} {ys ys' : List β} : Multi r xs ys → Multi r xs' ys' → Multi r (xs ++ xs') (ys ++ ys')
  | ⟨zs, h, hz⟩, ⟨zs', h', hz'⟩ => ⟨zs ++ zs', forall2_append h h', hz.append hz'⟩

theorem forall2_map2 {r' : γ → δ → Prop} {f : α → γ} {g : β → δ} (hfg : ∀ a b, r a b → r' (f a) (g b)) :
    {xs : List α} → {ys : List β} → Forall2 r xs ys → Forall2 r' (xs.map f) (ys.map g)
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hab, h⟩ => ⟨hfg _ _ hab, forall2_map2 hfg h⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem Multi.map {r' : γ → δ → Prop} {f : α → γ} {g : β → δ} (hfg : ∀ a b, r a b → r' (f a) (g b))
    {xs : List α} {ys : List β} : Multi r xs ys → Multi r' (xs.map f) (ys.map g)
  | ⟨zs, h, hz⟩ => ⟨zs.map g, forall2_map2 hfg h, hz.map g⟩

theorem forall2_filter {p : α → Bool} {q : β → Bool} (hpq : ∀ a b, r a b → p a = q b) :
    {xs : List α} → {ys : List β} → Forall2 r xs ys → Forall2 r (xs.filter p) (ys.filter q)
  | [], [], _ => trivial
  | a :: xs, b :: ys, ⟨hab, h⟩ => by
    simp only [List.filter_cons, hpq _ _ hab]
    split
    · exact ⟨hab, forall2_filter hpq h⟩
    · exact forall2_filter hpq h
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem Multi.filter {p : α → Bool} {q : β → Bool} (hpq : ∀ a b, r a b → p a = q b) {xs : List α} {ys : List β} :
    Multi r xs ys → Multi r (xs.filter p) (ys.filter q)
  | ⟨zs, h, hz⟩ => ⟨zs.filter q, forall2_filter hpq h, hz.filter q⟩

theorem forall2_filterMap {r' : γ → δ → Prop} {f : α → Option γ} {g : β → Option δ}
    (hfg : ∀ a b, r a b → Option.Rel r' (f a) (g b)) :
    {xs : List α} → {ys : List β} → Forall2 r xs ys → Forall2 r' (xs.filterMap f) (ys.filterMap g)
  | [], [], _ => trivial
  | a :: xs, b :: ys, ⟨hab, h⟩ => by
    have hr := hfg _ _ hab
    simp only [List.filterMap_cons]
    revert hr
    cases f a <;> cases g b <;> intro hr
    · exact forall2_filterMap hfg h
    · cases hr
    · cases hr
    · cases hr with | some hc => exact ⟨hc, forall2_filterMap hfg h⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem Multi.filterMap {r' : γ → δ → Prop} {f : α → Option γ} {g : β → Option δ}
    (hfg : ∀ a b, r a b → Option.Rel r' (f a) (g b)) {xs : List α} {ys : List β} :
    Multi r xs ys → Multi r' (xs.filterMap f) (ys.filterMap g)
  | ⟨zs, h, hz⟩ => ⟨zs.filterMap g, forall2_filterMap hfg h, hz.filterMap g⟩

theorem perm_map_inv {f : α → γ} {m k : List γ} (h : m.Perm k) :
    ∀ {l : List α}, k = l.map f → ∃ l' : List α, l'.Perm l ∧ m = l'.map f := by
  induction h with
  | nil => intro l hl; exact ⟨[], by cases l <;> simp_all, rfl⟩
  | cons x _ ih =>
    intro l hl
    cases l with
    | nil => cases hl
    | cons a l =>
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨rfl, hl⟩ := hl
      obtain ⟨l', hp, rfl⟩ := ih hl
      exact ⟨a :: l', hp.cons a, rfl⟩
  | swap x y k =>
    intro l hl
    match l, hl with
    | a :: b :: l, hl =>
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨rfl, rfl, rfl⟩ := hl
      exact ⟨b :: a :: l, .swap a b l, rfl⟩
    | [], hl => cases hl
    | [_], hl => simp at hl
  | trans _ _ ih1 ih2 =>
    intro l hl
    obtain ⟨l2, hp2, rfl⟩ := ih2 hl
    obtain ⟨l1, hp1, rfl⟩ := ih1 rfl
    exact ⟨l1, hp1.trans hp2, rfl⟩

theorem forall2_of_map {r' : γ → δ → Prop} {f : α → γ} {g : β → δ} (hfg : ∀ a b, r' (f a) (g b) → r a b) :
    {xs : List α} → {ys : List β} → Forall2 r' (xs.map f) (ys.map g) → Forall2 r xs ys
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨hab, h⟩ => ⟨hfg _ _ hab, forall2_of_map hfg h⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- Multisets related through maps relate where the relation of the images gives the relation. -/
theorem Multi.of_map {r' : γ → δ → Prop} {f : α → γ} {g : β → δ} (hfg : ∀ a b, r' (f a) (g b) → r a b)
    {xs : List α} {ys : List β} : Multi r' (xs.map f) (ys.map g) → Multi r xs ys
  | ⟨zs, h, hz⟩ => by
    obtain ⟨ys', hp, rfl⟩ := perm_map_inv hz rfl
    exact ⟨ys', forall2_of_map hfg h, hp⟩

theorem forall2_any {p : α → Bool} {q : β → Bool} (hpq : ∀ a b, r a b → p a = q b) :
    {xs : List α} → {ys : List β} → Forall2 r xs ys → xs.any p = ys.any q
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨hab, h⟩ => by simp only [List.any_cons, hpq _ _ hab, forall2_any hpq h]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem Multi.any_eq {p : α → Bool} {q : β → Bool} (hpq : ∀ a b, r a b → p a = q b) {xs : List α} {ys : List β} :
    Multi r xs ys → xs.any p = ys.any q
  | ⟨_, h, hz⟩ => (forall2_any hpq h).trans hz.any_eq

theorem forall2_all_eq {p : α → Bool} {q : β → Bool} (hpq : ∀ a b, r a b → p a = q b) :
    {xs : List α} → {ys : List β} → Forall2 r xs ys → xs.all p = ys.all q
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨hab, h⟩ => by simp only [List.all_cons, hpq _ _ hab, forall2_all_eq hpq h]
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem Multi.all_eq {p : α → Bool} {q : β → Bool} (hpq : ∀ a b, r a b → p a = q b) {xs : List α} {ys : List β} :
    Multi r xs ys → xs.all p = ys.all q
  | ⟨_, h, hz⟩ => (forall2_all_eq hpq h).trans hz.all_eq

theorem Multi.flatMap {r' : γ → δ → Prop} {f : α → List γ} {g : β → List δ}
    (hfg : ∀ a b, r a b → Multi r' (f a) (g b)) {xs : List α} {ys : List β} :
    Multi r xs ys → Multi r' (xs.flatMap f) (ys.flatMap g)
  | ⟨zs, h, hz⟩ => (go h).perm_right (hz.flatMap_right g)
where
  go : {xs : List α} → {zs : List β} → Forall2 r xs zs → Multi r' (xs.flatMap f) (zs.flatMap g)
    | [], [], _ => Multi.nil
    | _ :: _, _ :: _, ⟨hab, h⟩ => by simp only [List.flatMap_cons]; exact (hfg _ _ hab).append (go h)
    | [], _ :: _, h | _ :: _, [], h => h.elim

/-- Where the images have no repeats, the map is one to one on the list. -/
theorem nodup_map_inj {f : α → β} {a b : α} : {l : List α} → (l.map f).Nodup → a ∈ l → b ∈ l → f a = f b →
    a = b
  | x :: l, hnd, ha, hb, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.1 ha with h1 | h1 <;> rcases List.mem_cons.1 hb with h2 | h2
    · exact h1.trans h2.symm
    · subst h1; exact absurd (he ▸ List.mem_map_of_mem h2) hnd.1
    · subst h2; exact absurd (he.symm ▸ List.mem_map_of_mem h1) hnd.1
    · exact nodup_map_inj hnd.2 h1 h2 he

end Multi

/-- Lists whose images under `f` and `g` are the same multiset relate item by item once the second is reordered. -/
theorem multi_of_perm_map {α β γ : Type} {f : α → γ} {g : β → γ} :
    (xs : List α) → (ys : List β) → (xs.map f).Perm (ys.map g) → Multi (fun a b => f a = g b) xs ys
  | [], ys, h => by
    have := h.length_eq; cases ys with
    | nil => exact Multi.nil
    | cons => simp at this
  | x :: xs, ys, h => by
    have hm : f x ∈ ys.map g := h.mem_iff.1 (by simp)
    obtain ⟨y, hy, hfy⟩ := List.mem_map.1 hm
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hy
    have hp : (l1 ++ y :: l2).Perm (y :: (l1 ++ l2)) := List.perm_middle
    have h' : (xs.map f).Perm ((l1 ++ l2).map g) := by
      have := h.trans (hp.map g); rw [List.map_cons, List.map_cons, ← hfy] at this; exact this.cons_inv
    exact (Multi.cons (r := fun a b => f a = g b) hfy.symm (multi_of_perm_map xs _ h')).perm_right hp.symm

theorem map_eq_of_forall2 {α β γ : Type} {f : α → γ} {g : β → γ} :
    {xs : List α} → {zs : List β} → Forall2 (fun a b => f a = g b) xs zs → xs.map f = zs.map g
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h, hs⟩ => by rw [List.map_cons, List.map_cons, h, map_eq_of_forall2 hs]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- Lists related item by item once the second is reordered have images that are the same multiset. -/
theorem perm_map_of_multi {α β γ : Type} {f : α → γ} {g : β → γ} {xs : List α} {ys : List β}
    (h : Multi (fun a b => f a = g b) xs ys) : (xs.map f).Perm (ys.map g) := by
  obtain ⟨zs, h, hz⟩ := h
  rw [map_eq_of_forall2 h]; exact hz.map g

theorem forall2_imp_mem {α β : Type} {r r' : α → β → Prop} :
    {xs : List α} → {ys : List β} → (∀ a ∈ xs, ∀ b ∈ ys, r a b → r' a b) → Forall2 r xs ys → Forall2 r' xs ys
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, ⟨hab, hs⟩ =>
    ⟨h _ List.mem_cons_self _ List.mem_cons_self hab,
      forall2_imp_mem (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) hs⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim

theorem Multi.imp_mem {α β : Type} {r r' : α → β → Prop} {xs : List α} {ys : List β}
    (hr : ∀ a ∈ xs, ∀ b ∈ ys, r a b → r' a b) : Multi r xs ys → Multi r' xs ys
  | ⟨zs, h, hz⟩ => ⟨zs, forall2_imp_mem (fun a ha b hb => hr a ha b (hz.mem_iff.1 hb)) h, hz⟩


section
variable {α β γ δ : Type} {r : α → β → Prop}

theorem forall2_zip_same {κ : Type} : (ks : List κ) → {xs : List α} → {ys : List β} → Forall2 r xs ys →
    Forall2 (fun p q => p.1 = q.1 ∧ r p.2 q.2) (ks.zip xs) (ks.zip ys)
  | [], _, _, _ => by simp only [List.zip_nil_left]; trivial
  | _ :: _, [], [], _ => by simp only [List.zip_nil_right]; trivial
  | k :: ks, _ :: _, _ :: _, ⟨h, hs⟩ => ⟨⟨rfl, h⟩, forall2_zip_same ks hs⟩
  | _ :: _, [], _ :: _, h | _ :: _, _ :: _, [], h => h.elim

theorem forall2_map_mem {r' : γ → δ → Prop} {f : α → γ} {g : β → δ} :
    {xs : List α} → {ys : List β} → (∀ a ∈ xs, ∀ b, r a b → r' (f a) (g b)) → Forall2 r xs ys →
    Forall2 r' (xs.map f) (ys.map g)
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, hfg, ⟨h, hs⟩ =>
    ⟨hfg _ List.mem_cons_self _ h, forall2_map_mem (fun a ha b hab => hfg a (List.mem_cons_of_mem _ ha) b hab) hs⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim

theorem pairwise_forall2 {p : α → α → Prop} {q : β → β → Prop} (hpq : ∀ a b a' b', r a b → r a' b' → (p a a' ↔ q b b')) :
    {xs : List α} → {ys : List β} → Forall2 r xs ys → (xs.Pairwise p ↔ ys.Pairwise q)
  | [], [], _ => by simp
  | a :: xs, b :: ys, ⟨hab, h⟩ => by
    simp only [List.pairwise_cons, pairwise_forall2 hpq h]
    refine and_congr_left fun _ => ⟨fun h' b' hb' => ?_, fun h' a' ha' => ?_⟩
    · obtain ⟨a', ha', hr⟩ := forall2_mem_right h b' hb'
      exact (hpq _ _ _ _ hab hr).1 (h' a' ha')
    · obtain ⟨b', hb', hr⟩ := forall2_mem_left h a' ha'
      exact (hpq _ _ _ _ hab hr).2 (h' b' hb')
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem forall2_flatMap_same {α γ δ : Type} {r : γ → δ → Prop} {f : α → List γ} {g : α → List δ} :
    (xs : List α) → (∀ a ∈ xs, Forall2 r (f a) (g a)) → Forall2 r (xs.flatMap f) (xs.flatMap g)
  | [], _ => trivial
  | x :: xs, h => by
    simp only [List.flatMap_cons]
    exact forall2_append (h x List.mem_cons_self) (forall2_flatMap_same xs fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem forall2_flatMap_mem {α β γ δ : Type} {r : α → β → Prop} {r' : γ → δ → Prop} {f : α → List γ}
    {g : β → List δ} : {xs : List α} → {ys : List β} → (∀ a ∈ xs, ∀ b, r a b → Forall2 r' (f a) (g b)) →
    Forall2 r xs ys → Forall2 r' (xs.flatMap f) (ys.flatMap g)
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, hfg, ⟨h, hs⟩ => by
    simp only [List.flatMap_cons]
    exact forall2_append (hfg _ List.mem_cons_self _ h)
      (forall2_flatMap_mem (fun a ha b hab => hfg a (List.mem_cons_of_mem _ ha) b hab) hs)
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim

end

/-- `mapM` succeeds exactly when `f` succeeds on every item. -/
theorem mapM_isSome {α β : Type} (f : α → Option β) : (xs : List α) → (xs.mapM f).isSome = xs.all fun x => (f x).isSome
  | [] => rfl
  | x :: xs => by
    cases h : f x <;> simp [List.mapM_cons, h, ← mapM_isSome f xs]; cases xs.mapM f <;> rfl

theorem mapM_isSome_iff {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.mapM f).isSome ↔ ∀ x ∈ xs, (f x).isSome := by
  rw [mapM_isSome, List.all_eq_true]

theorem forall2_map_left_iff {α β γ : Type} {r : γ → β → Prop} {f : α → γ} :
    {xs : List α} → {ys : List β} → (Forall2 r (xs.map f) ys ↔ Forall2 (fun a b => r (f a) b) xs ys)
  | [], [] => Iff.rfl
  | _ :: _, _ :: _ => by simp only [List.map_cons, Forall2]; rw [forall2_map_left_iff]
  | [], _ :: _ | _ :: _, [] => Iff.rfl

theorem forall2_of_map_right_iff {α β γ δ : Type} {r : γ → δ → Prop} {f : α → γ} {g : β → δ} :
    {xs : List α} → {ys : List β} → (Forall2 r (xs.map f) (ys.map g) ↔ Forall2 (fun a b => r (f a) (g b)) xs ys)
  | [], [] => Iff.rfl
  | _ :: _, _ :: _ => by simp only [List.map_cons, Forall2]; rw [forall2_of_map_right_iff]
  | [], _ :: _ | _ :: _, [] => Iff.rfl

theorem multi_map_right_iff {α β γ δ : Type} {r : γ → δ → Prop} {f : α → γ} {g : β → δ} {xs : List α} {ys : List β} :
    Multi r (xs.map f) (ys.map g) ↔ Multi (fun a b => r (f a) (g b)) xs ys :=
  ⟨Multi.of_map fun _ _ h => h, fun h => Multi.map (r' := r) (f := f) (g := g) (fun _ _ h => h) h⟩


section
variable {α β γ δ : Type}

theorem mapM_perm {f : α → Option β} : {xs ys : List α} → xs.Perm ys → {bs : List β} → xs.mapM f = some bs →
    ∃ cs, ys.mapM f = some cs ∧ bs.Perm cs
  | _, _, .nil, bs, h => by simp at h; subst h; exact ⟨[], rfl, .nil⟩
  | _, _, .cons x hp, bs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs', hbs, rfl⟩ := h
    obtain ⟨cs, hcs, hp'⟩ := mapM_perm hp hbs
    exact ⟨b :: cs, by simp [List.mapM_cons, hb, hcs], hp'.cons b⟩
  | _, _, .swap x y l, bs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, _, ⟨c, hc, cs, hcs, rfl⟩, rfl⟩ := h
    exact ⟨c :: b :: cs, by simp [List.mapM_cons, hb, hc, hcs], .swap c b cs⟩
  | _, _, .trans h1 h2, bs, h => by
    obtain ⟨cs, hcs, hp1⟩ := mapM_perm h1 h
    obtain ⟨ds, hds, hp2⟩ := mapM_perm h2 hcs
    exact ⟨ds, hds, hp1.trans hp2⟩

theorem mapM_rel2 {r : α → γ → Prop} {S : β → δ → Prop} {f : α → Option β} {g : γ → Option δ}
    (h : ∀ a c, r a c → ∀ b, f a = some b → ∃ d, g c = some d ∧ S b d) :
    {xs : List α} → {ys : List γ} → Forall2 r xs ys → {bs : List β} → xs.mapM f = some bs →
      ∃ ds, ys.mapM g = some ds ∧ Forall2 S bs ds
  | [], [], _, bs, hb => by simp at hb; subst hb; exact ⟨[], rfl, trivial⟩
  | x :: xs, y :: ys, ⟨hxy, hr⟩, bs, hb => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hb
    obtain ⟨b, hb1, bs', hbs, rfl⟩ := hb
    obtain ⟨d, hd, hs⟩ := h x y hxy b hb1
    obtain ⟨ds, hds, hs'⟩ := mapM_rel2 h hr hbs
    exact ⟨d :: ds, by simp [List.mapM_cons, hd, hds], hs, hs'⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => h.elim

theorem mapM_multi {r : α → γ → Prop} {S : β → δ → Prop} {f : α → Option β} {g : γ → Option δ}
    (h : ∀ a c, r a c → ∀ b, f a = some b → ∃ d, g c = some d ∧ S b d) {xs : List α} {ys : List γ}
    (hm : Multi r xs ys) {bs : List β} (hb : xs.mapM f = some bs) : ∃ ds, ys.mapM g = some ds ∧ Multi S bs ds := by
  obtain ⟨zs, hz, hp⟩ := hm
  obtain ⟨ds, hds, hs⟩ := mapM_rel2 h hz hb
  obtain ⟨es, hes, hp'⟩ := mapM_perm hp hds
  exact ⟨es, hes, ds, hs, hp'⟩

/-- Items each written by `f` and read back two ways, by `g` from the item and by `k` from what `f` wrote. -/
theorem mapM_two {f : α → Option β} {g : α → Option γ} {k : β → Option δ} {S : γ → δ → Prop}
    (h : ∀ a b, f a = some b → ∃ c d, g a = some c ∧ k b = some d ∧ S c d) :
    (xs : List α) → (bs : List β) → xs.mapM f = some bs →
      ∃ cs ds, xs.mapM g = some cs ∧ bs.mapM k = some ds ∧ Forall2 S cs ds
  | [], bs, hb => by simp at hb; subst hb; exact ⟨[], [], rfl, rfl, trivial⟩
  | x :: xs, bs, hb => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hb
    obtain ⟨b, hb1, bs', hbs, rfl⟩ := hb
    obtain ⟨c, d, hc, hd, hs⟩ := h x b hb1
    obtain ⟨cs, ds, hcs, hds, hs'⟩ := mapM_two h xs bs' hbs
    exact ⟨c :: cs, d :: ds, by simp [List.mapM_cons, hc, hcs], by simp [List.mapM_cons, hd, hds], hs, hs'⟩


theorem mapM_of_forall2 {α γ : Type} {f : α → Option γ} : {xs : List α} → {ys : List γ} →
    Forall2 (fun x y => f x = some y) xs ys → xs.mapM f = some ys
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h, hs⟩ => by simp [List.mapM_cons, h, mapM_of_forall2 hs]
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- Items read two ways, `f` from one list and `g` from another, whose readings relate item by item, read a third way
`d` from the second list. -/
theorem mapM_back {f : α → Option γ} {g : β → Option δ} {ε : Type} {d : β → Option ε} {R : γ → δ → Prop}
    {S : α → ε → Prop} (h : ∀ x w a c, f x = some a → g w = some c → R a c → ∃ y, d w = some y ∧ S x y) :
    {xs : List α} → {ws : List β} → {as : List γ} → {cs : List δ} → xs.mapM f = some as → ws.mapM g = some cs →
    Forall2 R as cs → ∃ ys, ws.mapM d = some ys ∧ Forall2 S xs ys
  | [], [], _, _, _, _, _ => ⟨[], rfl, trivial⟩
  | x :: xs, w :: ws, as, cs, hx, hw, hr => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx hw
    obtain ⟨a, ha, as', has, rfl⟩ := hx
    obtain ⟨c, hc, cs', hcs, rfl⟩ := hw
    obtain ⟨y, hy, hs⟩ := h x w a c ha hc hr.1
    obtain ⟨ys, hys, hss⟩ := mapM_back h has hcs hr.2
    exact ⟨y :: ys, by simp [List.mapM_cons, hy, hys], hs, hss⟩
  | [], _ :: _, as, cs, hx, hw, hr => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at hx; subst hx
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hw
    obtain ⟨c, -, cs', -, rfl⟩ := hw
    exact hr.elim
  | _ :: _, [], as, cs, hx, hw, hr => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at hw; subst hw
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hx
    obtain ⟨a, -, as', -, rfl⟩ := hx
    exact hr.elim

theorem forall2_and_mem {R : α → β → Prop} {P : α → Prop} : {as : List α} → {bs : List β} → Forall2 R as bs →
    (∀ a ∈ as, P a) → Forall2 (fun a b => R a b ∧ P a) as bs
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩, hp => ⟨⟨h, hp _ List.mem_cons_self⟩, forall2_and_mem hs fun a ha => hp a (.tail _ ha)⟩
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

theorem forall2_multi_comp {α β γ : Type} {A : α → β → Prop} {B : β → γ → Prop} {as : List α} {bs : List β}
    {cs : List γ} (h : Forall2 A as bs) : Multi B bs cs → Multi (fun a c => ∃ b, A a b ∧ B b c) as cs
  | ⟨zs, hz, hp⟩ => ⟨zs, forall2_comp h hz, hp⟩

theorem multi_forall2_comp {α β γ : Type} {B : α → β → Prop} {C : γ → β → Prop} {as : List α} {bs : List β}
    {cs : List γ} (hm : Multi B as bs) (hf : Forall2 C cs bs) : Multi (fun a c => ∃ b, B a b ∧ C c b) as cs := by
  obtain ⟨zs, hz, hp⟩ := hm
  obtain ⟨cs', hcs, hf'⟩ := forall2_perm (R := C) hp.symm hf
  exact ⟨cs', forall2_comp hz (forall2_flip hf'), hcs⟩

theorem forall2_flatMap_perm {α γ δ : Type} {R : α → γ → Prop} {f : α → List δ} {g : γ → List δ}
    (hfg : ∀ a b, R a b → (g b).Perm (f a)) : {xs : List α} → {ys : List γ} → Forall2 R xs ys →
    (ys.flatMap g).Perm (xs.flatMap f)
  | [], [], _ => .refl _
  | _ :: _, _ :: _, ⟨h, hs⟩ => by
    simp only [List.flatMap_cons]; exact (hfg _ _ h).append (forall2_flatMap_perm hfg hs)
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem mapM_getElem? {α β : Type} {f : α → Option β} : {xs : List α} → {ys : List β} → xs.mapM f = some ys →
    ∀ i : Nat, ys[i]? = xs[i]?.bind f
  | [], ys, h, i => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; simp
  | x :: xs, ys, h, i => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨y, hy, ys', hys, rfl⟩ := h
    cases i with
    | zero => simp [hy]
    | succ i => simp [mapM_getElem? hys i]

theorem mapM_some_length {α β : Type} (g : α → Option β) : (xs : List α) → (ys : List β) → xs.mapM g = some ys →
    ys.length = xs.length
  | [], ys, h => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; rfl
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    cases hx : g x with
    | none => simp [hx, bind, Option.bind] at h
    | some y =>
      cases hxs : xs.mapM g with
      | none => simp [hx, hxs, bind, Option.bind] at h
      | some ys' =>
        simp only [hx, hxs, bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        simp [mapM_some_length g xs ys' hxs]

end

end Tazuna.Ir
