import Tazuna.Trace.LineTree
import Tazuna.Trace.WireThm
import Tazuna.Semantics.StepSame

namespace Tazuna.Ir

theorem ValRen.refl_inv : ValRen.refl.inv = ValRen.refl := by
  simp only [ValRen.inv, ValRen.refl, PartialBijection.toValRen, PartialBijection.inv, PartialBijection.refl,
    ValRen.mk.injEq, PartialBijection.mk.injEq, Int.neg_zero, and_true]
  funext a b; exact propext eq_comm

theorem Ty.same_symm {t : Ty} {x y : t.den0} (h : Ty.Same t x y) : Ty.Same t y x := by
  have := Ty.rel0_inv.1 h; rwa [ValRen.refl_inv] at this

end Tazuna.Ir

namespace Tazuna.Trace

open Tazuna.Ir

section Lists
variable {α β γ δ : Type}

theorem keysUnique_forall2 {κ κ' ν ν' : Type} {f : κ → κ → Bool} {g : κ' → κ' → Bool} {r : κ × ν → κ' × ν' → Prop}
    (hfg : ∀ a b a' b', r a a' → r b b' → f a.1 b.1 = g a'.1 b'.1) :
    {l : List (κ × ν)} → {l' : List (κ' × ν')} → Forall2 r l l' → KeysUnique f l → KeysUnique g l'
  | [], [], _, _ => List.Pairwise.nil
  | a :: l, a' :: l', ⟨h, hs⟩, hu => by
    unfold KeysUnique at hu ⊢
    rw [List.pairwise_cons] at hu ⊢
    refine ⟨fun b' hb' => ?_, keysUnique_forall2 hfg hs hu.2⟩
    obtain ⟨b, hb, hbb⟩ := forall2_mem_right hs b' hb'
    have := hu.1 b hb
    rw [← hfg a b a' b' h hbb, ← hfg b a b' a' hbb h]; exact this
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

end Lists

section Trees

theorem encNil_null {vs : List (Alt Ty)} {x : (Ty.semAltsWith Dsl.base vs).1} {w : Wire}
    (h : encNil vs x = some w) : w = .null := by
  match vs, x with
  | [], x => exact nomatch x
  | ⟨_, [], _⟩ :: _, .inl () => have h : some Wire.null = some w := h; cases h; rfl
  | ⟨_, _ :: _, _⟩ :: _, .inl _ => have h : none = some w := h; cases h
  | ⟨_, fs, _⟩ :: _, .inr _ => cases fs <;> (have h : none = some w := h; cases h)

theorem encNil_rel {RD : (k : Dsl) → (a : List Ty) → (Dsl.base k a).1 → (Dsl.base k a).1 → Prop} {R : ValRen}
    {vs : List (Alt Ty)} {x y : (Ty.semAltsWith Dsl.base vs).1} (h : Ty.relAltsWith Dsl.base RD R vs x y) :
    encNil vs x = encNil vs y := by
  match vs, x, y, h with
  | [], x, _, _ => exact nomatch x
  | ⟨_, [], _⟩ :: _, .inl (), .inl (), _ => rfl
  | ⟨_, _ :: _, _⟩ :: _, .inl _, .inl _, _ => rfl
  | ⟨_, fs, _⟩ :: _, .inr _, .inr _, _ => cases fs <;> rfl
  | _ :: _, .inl _, .inr _, h | _ :: _, .inr _, .inl _, h => exact h.elim

mutual
theorem valTree_same : (t : Ty) → (x y : t.den0) → Ty.Same t x y → (te : Tree Key) → valTree t x = some te →
    ∃ te', valTree t y = some te' ∧ Tree.Same te te'
  | .int, x, y, h, te, hx | .str, x, y, h, te, hx | .span, x, y, h, te, hx | .bool, x, y, h, te, hx => by
    have h : x = y := h; subst h; exact ⟨te, hx, rfl⟩
  | .point _, x, y, h, te, hx => by
    have h : x = y := PartialBijection.point_eq h; subst h; exact ⟨te, hx, rfl⟩
  | .id, x, y, h, te, hx => by
    have h : IdV.Rel ValRen.refl x y := h
    rcases h with ⟨s, rfl, rfl⟩ | ⟨c, c', i, hc, rfl, rfl⟩
    · exact ⟨te, hx, rfl⟩
    · have hc : c = c' := hc
      subst hc; exact ⟨te, hx, rfl⟩
  | .list t, xs, ys, h, te, hx => by
    simp only [valTree, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    obtain ⟨tes', h1, h2⟩ := mapM_rel2 (S := Tree.Same) (fun a c hac b hb => valTree_same t a c hac b hb)
      (show Forall2 (Ty.Same t) xs ys from h) htes
    exact ⟨.seq tes', by simp [valTree, h1], Tree.same_seq.2 h2⟩
  | .bag t, xs, ys, h, te, hx => by
    simp only [valTree, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    obtain ⟨tes', h1, h2⟩ := mapM_multi (S := Tree.Same) (fun a c hac b hb => valTree_same t a c hac b hb)
      (show Multi (Ty.Same t) xs ys from h) htes
    exact ⟨.bag tes', by simp [valTree, h1], Tree.same_bag.2 h2⟩
  | .tuple ts, x, y, h, te, hx => by
    simp only [valTree, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    obtain ⟨tes', h1, h2⟩ := valTrees_same ts x y h tes htes
    exact ⟨.seq tes', by simp [valTree, h1], Tree.same_seq.2 h2⟩
  | .adt 0 _ _, _, _, _, _, hx => by simp [valTree] at hx
  | .adt 1 _ vs, x, y, h, te, hx => by
    have e : valTree (.adt 1 _ vs) x = (encNil vs x).bind litTree := rfl
    have e' : valTree (.adt 1 _ vs) y = (encNil vs y).bind litTree := rfl
    rw [e] at hx
    rw [e', ← encNil_rel h]
    exact ⟨te, hx, rfl⟩
  | .adt (i + 2) a vs, x, y, h, te, hx => by
    have e : ∀ z, valTree (.adt (i + 2) a vs) z = if (vs.map (·.name)).Nodup then valAlts vs z else none := fun _ => rfl
    rw [e] at hx ⊢
    split at hx
    · rename_i hnd; simp only [hnd, ↓reduceIte]; exact valAlts_same vs x y h te hx
    · cases hx
  | .table k v, x, y, h, te, hx => by
    simp only [valTree, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    obtain ⟨tes', h1, h2⟩ := mapM_multi (S := Tree.Same)
      (g := fun (e : k.den0 × v.den0) => do pure (Tree.seq [← valTree k e.1, ← valTree v e.2]))
      (fun a c ⟨hk, hv⟩ b hb => by
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hb
        obtain ⟨ta, ha, tb, hb', rfl⟩ := hb
        obtain ⟨ta', ha', hsa⟩ := valTree_same k a.1 c.1 hk ta ha
        obtain ⟨tb', hb'', hsb⟩ := valTree_same v a.2 c.2 hv tb hb'
        exact ⟨.seq [ta', tb'], by simp [ha', hb''], Tree.same_seq.2 ⟨hsa, hsb, trivial⟩⟩)
      (show Multi (fun e e' => Ty.Same k e.1 e'.1 ∧ Ty.Same v e.2 e'.2) x.1 y.1 from h) htes
    exact ⟨.bag tes', by simp only [valTree]; erw [h1]; rfl, Tree.same_bag.2 h2⟩
  | .fn .., _, _, _, _, hx | .param _, _, _, _, _, hx | .dsl .., _, _, _, _, hx => by simp [valTree] at hx
theorem valTrees_same : (ts : List Ty) → (x y : (Ty.semsWith Dsl.base ts).1) →
    Ty.relsWith Dsl.base (Dsl.rel0 ValRen.refl) ValRen.refl ts x y → (tes : List (Tree Key)) → valTrees ts x = some tes →
    ∃ tes', valTrees ts y = some tes' ∧ Forall2 Tree.Same tes tes'
  | [], (), (), _, tes, hx => by simp only [valTrees, Option.some.injEq] at hx; subst hx; exact ⟨[], rfl, trivial⟩
  | t :: ts, (x, xs), (y, ys), ⟨h, hs⟩, tes, hx => by
    simp only [valTrees, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨te, h1, tes0, h2, rfl⟩ := hx
    obtain ⟨te', h1', hs1⟩ := valTree_same t x y h te h1
    obtain ⟨tes', h2', hs2⟩ := valTrees_same ts xs ys hs tes0 h2
    exact ⟨te' :: tes', by simp [valTrees, h1', h2'], hs1, hs2⟩
theorem valAlts_same : (vs : List (Alt Ty)) → (x y : (Ty.semAltsWith Dsl.base vs).1) →
    Ty.relAltsWith Dsl.base (Dsl.rel0 ValRen.refl) ValRen.refl vs x y → (te : Tree Key) → valAlts vs x = some te →
    ∃ te', valAlts vs y = some te' ∧ Tree.Same te te'
  | [], x, _, _, _, _ => nomatch x
  | ⟨n, fs, ls⟩ :: _, .inl x, .inl y, h, te, hx => by
    simp only [valAlts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨keys, hk, ts, hts, rfl⟩ := hx
    obtain ⟨ts', hts', hs⟩ := valTrees_same fs x y h ts hts
    exact ⟨.seq (.atom (.bin n) :: ts'), by simp [valAlts, hk, hts'], Tree.same_seq.2 ⟨rfl, hs⟩⟩
  | _ :: vs, .inr x, .inr y, h, te, hx => by
    simp only [valAlts] at hx ⊢
    exact valAlts_same vs x y h te hx
  | _ :: _, .inl _, .inr _, h, _, _ | _ :: _, .inr _, .inl _, h, _, _ => h.elim
end

theorem encNil_decNil (vs : List (Alt Ty)) (w : Wire) (y : (Ty.semAltsWith Dsl.base vs).1)
    (h : decNil vs w = some y) : encNil vs y = some w := by
  match vs, w with
  | ⟨_, [], _⟩ :: _, .null => simp only [decNil] at h; cases h; rfl
  | [], _ | ⟨_, _ :: _, _⟩ :: _, _ | ⟨_, [], _⟩ :: _, .bool _ | ⟨_, [], _⟩ :: _, .num _ | ⟨_, [], _⟩ :: _, .str _ | ⟨_, [], _⟩ :: _, .arr _
  | ⟨_, [], _⟩ :: _, .obj _ => simp [decNil] at h

theorem litTree_same {α γ : Type} [Leaf γ] {f : α → γ} {w w' : Wire} {t : Tree α} {t' : Tree γ}
    (h : litTree w = some t) (h' : litTree w' = some t') (hs : Tree.Same (t.map f) t') : w = w' := by
  cases w <;> simp only [litTree, reduceCtorEq] at h <;> cases w' <;> simp only [litTree, reduceCtorEq] at h' <;>
    cases h <;> cases h' <;> simp only [Tree.map, Tree.same_atom, ErlangTerm.atom.injEq] at hs
  all_goals first
    | rfl
    | (rename_i b b'; cases b <;> cases b' <;> simp_all)

theorem head_name {α γ : Type} [Leaf γ] {f : α → γ} {a b : String} {ts : List (Tree α)} {ts' : List (Tree γ)}
    (h : Tree.Same ((Tree.seq (.atom (.bin a) :: ts)).map f) (.seq (.atom (.bin b) :: ts'))) : a = b := by
  simp only [Tree.map, Tree.maps, Tree.same_seq] at h
  simpa [Tree.map, Tree.same_atom] using h.1

theorem valAlts_head : (vs : List (Alt Ty)) → (x : (Ty.semAltsWith Dsl.base vs).1) → (te : Tree Key) →
    valAlts vs x = some te → ∃ a ∈ vs, ∃ ts, te = .seq (.atom (.bin a.name) :: ts)
  | [], x, _, _ => nomatch x
  | ⟨n, fs, ls⟩ :: _, .inl x, te, h => by
    simp only [valAlts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨-, -, ts, -, rfl⟩ := h
    exact ⟨_, List.mem_cons_self, ts, rfl⟩
  | _ :: vs, .inr x, te, h => by
    simp only [valAlts] at h
    obtain ⟨a, ha, ts, h⟩ := valAlts_head vs x te h
    exact ⟨a, List.mem_cons_of_mem _ ha, ts, h⟩

theorem wireAlts_head (kvs : List (String × Wire)) (tag : String) : (vs : List (Alt Ty)) → (tl : Tree Name) →
    wireAlts kvs tag vs = some tl → ∃ ts, tl = .seq (.atom (.bin tag) :: ts)
  | [], _, h => by simp [wireAlts] at h
  | ⟨n, fs, ls⟩ :: vs, tl, h => by
    simp only [wireAlts] at h
    split at h
    · rename_i hn
      subst hn
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨keys, -, h⟩ := h
      split at h
      · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
        obtain ⟨ts, -, h⟩ := h
        exact ⟨ts, h.symm⟩
      · cases h
    · exact wireAlts_head kvs tag vs tl h

theorem wireTree_id {w : Wire} {tl : Tree Name} (h : wireTree .id w = some tl) :
    (∃ s, w = .str s ∧ tl = .atom (.bin s)) ∨ ∃ s, w = freshWire s ∧ tl = .leaf (.id s) := by
  rcases w with _ | _ | _ | s | _ | kvs
  · cases h
  · cases h
  · cases h
  · exact .inl ⟨s, rfl, (Option.some.inj h).symm⟩
  · cases h
  · have h : (freshName? kvs).map (fun s => (Tree.leaf (Name.id s) : Tree Name)) = some tl := h
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨s, by rw [freshName?_eq.1 hs]; rfl, rfl⟩

theorem freshOf_eq {i y : IdV} (h : freshOf (some i) = some y) : y = i ∧ ∃ a b, i = .fresh a b := by
  rcases i with ⟨a, b⟩ | s
  · cases h; exact ⟨rfl, a, b, rfl⟩
  · cases h

def Undoes (lookup : String → Option IdV) (β : Key → Name) (ks : List Key) : Prop :=
  ∀ i s, Key.id i ∈ ks → β (.id i) = .id s → lookup s = some i

theorem Undoes.mono {lookup : String → Option IdV} {β : Key → Name} {ks ks' : List Key} (h : Undoes lookup β ks)
    (hs : ∀ k ∈ ks', k ∈ ks) : Undoes lookup β ks' := fun i s hi he => h i s (hs _ hi) he

section
variable (lookup : String → Option IdV) (β : Key → Name)

-- One mutual block proves the theorems together, so each sees the naming hypothesis only some of them use.
set_option linter.unusedSectionVars false

mutual
theorem tree_dec : (t : Ty) → t.comparable = true → (x : t.den0) → (w : Wire) → (te : Tree Key) → (tl : Tree Name) →
    valTree t x = some te → wireTree t w = some tl → Tree.Same (te.map β) tl → Undoes lookup β te.leaves →
    ∃ y, dec lookup t w = some y ∧ Ty.Same t x y
  | .int, _, x, w, te, tl, hx, hw, hs, _ | .span, _, x, w, te, tl, hx, hw, hs, _ => by
    cases w <;> simp only [wireTree, reduceCtorEq] at hw
    simp only [valTree, Option.some.injEq] at hx hw; subst hx hw
    simp only [Tree.map, Tree.same_atom] at hs
    cases ErlangTerm.int.inj hs
    exact ⟨_, rfl, rfl⟩
  | .str, _, x, w, te, tl, hx, hw, hs, _ => by
    cases w <;> simp only [wireTree, reduceCtorEq] at hw
    simp only [valTree, Option.some.injEq] at hx hw; subst hx hw
    simp only [Tree.map, Tree.same_atom] at hs
    cases ErlangTerm.bin.inj hs
    exact ⟨_, Str.of?_val x, rfl⟩
  | .point u, _, x, w, te, tl, hx, hw, hs, _ => by
    cases w <;> simp only [wireTree, reduceCtorEq] at hw
    simp only [valTree, Option.some.injEq] at hx hw; subst hx hw
    simp only [Tree.map, Tree.same_atom] at hs
    cases ErlangTerm.int.inj hs
    cases u
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨_, rfl, (Int.add_zero _).symm⟩
  | .id, _, .fresh a b, w, te, tl, hx, hw, hs, hu => by
    simp only [valTree, Option.some.injEq] at hx; subst hx
    rcases wireTree_id hw with ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩
    · exact absurd (Tree.Same.tag hs) (by simp [Tree.map, Tree.tag])
    · simp only [Tree.map] at hs
      refine ⟨_, ?_, Ty.rel0_refl .id rfl _⟩
      show (freshName? [("fresh", .str s)]).bind (fun s => freshOf (lookup s)) = _
      simp only [freshName?, Option.bind_some, hu _ s (by simp [Tree.leaves]) (Tree.same_leaf.1 hs)]; rfl
  | .id, _, .named n, w, te, tl, hx, hw, hs, _ => by
    simp only [valTree, Option.some.injEq] at hx; subst hx
    rcases wireTree_id hw with ⟨s, rfl, rfl⟩ | ⟨s, rfl, rfl⟩
    · simp only [Tree.map, Tree.same_atom] at hs
      cases ErlangTerm.bin.inj hs
      refine ⟨_, ?_, Ty.rel0_refl .id rfl _⟩
      show (Str.of? n.1).map IdV.named = _
      rw [Str.of?_val]; rfl
    · exact absurd (Tree.Same.tag hs) (by simp [Tree.map, Tree.tag])
  | .list t, hc, xs, w, te, tl, hx, hw, hs, hu => by
    simp only [valTree, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    cases w <;> simp only [wireTree, reduceCtorEq, Option.map_eq_some_iff] at hw
    obtain ⟨tls, htls, rfl⟩ := hw
    simp only [Tree.map, Tree.maps_eq, Tree.same_seq, forall2_map_left_iff] at hs
    exact mapM_back (R := fun a c => Tree.Same (a.map β) c ∧ Undoes lookup β a.leaves)
      (fun x w a c ha hc' h => tree_dec t hc x w a c ha hc' h.1 h.2) htes htls
      (forall2_and_mem hs fun a ha => hu.mono fun _ hk => Tree.mem_leavess ha hk)
  | .bag t, hc, xs, w, te, tl, hx, hw, hs, hu => by
    simp only [valTree, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    cases w <;> simp only [wireTree, reduceCtorEq, Option.map_eq_some_iff] at hw
    obtain ⟨tls, htls, rfl⟩ := hw
    simp only [Tree.map, Tree.maps_eq, Tree.same_bag, multi_map_left_iff] at hs
    obtain ⟨zs, hz, hp⟩ := hs
    obtain ⟨ws', hws', hf⟩ := forall2_perm hp.symm (mapM_forall2 htls)
    obtain ⟨ys', hys', hr⟩ := mapM_back (R := fun a c => Tree.Same (a.map β) c ∧ Undoes lookup β a.leaves)
      (fun x w a c ha hc' h => tree_dec t hc x w a c ha hc' h.1 h.2) htes (mapM_of_forall2 hf)
      (forall2_and_mem hz fun a ha => hu.mono fun _ hk => Tree.mem_leavess ha hk)
    obtain ⟨ys, hys, hp'⟩ := mapM_perm hws' hys'
    exact ⟨ys, hys, ys', hr, hp'⟩
  | .tuple ts, hc, x, w, te, tl, hx, hw, hs, hu => by
    simp only [valTree, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    cases w <;> simp only [wireTree, reduceCtorEq, Option.map_eq_some_iff] at hw
    obtain ⟨tls, htls, rfl⟩ := hw
    simp only [Tree.map, Tree.maps_eq, Tree.same_seq, forall2_map_left_iff] at hs
    exact trees_decs ts hc x _ tes tls htes htls hs hu
  | .bool, _, x, w, te, tl, hx, hw, hs, _ => by
    simp only [valTree] at hx
    cases w <;> simp only [wireTree, reduceCtorEq] at hw
    cases litTree_same hx hw hs
    exact ⟨x, rfl, rfl⟩
  | .adt 0 _ _, _, _, _, _, _, hx, _, _, _ => by simp [valTree] at hx
  | .adt 1 a vs, hc, x, w, te, tl, hx, hw, hs, _ => by
    have e1 : valTree (.adt 1 a vs) x = (encNil vs x).bind litTree := rfl
    have e2 : wireTree (.adt 1 a vs) w = if (decNil vs w).isSome then litTree w else none := rfl
    rw [e1, Option.bind_eq_some_iff] at hx
    obtain ⟨w0, h0, hl0⟩ := hx
    rw [e2] at hw
    split at hw
    · rw [← litTree_same hl0 hw hs]
      exact ⟨x, decNil_encNil vs x w0 h0, Ty.rel0_refl _ hc x⟩
    · cases hw
  | .adt (i + 2) a vs, hc, x, w, te, tl, hx, hw, hs, hu => by
    have hx : (if (vs.map (·.name)).Nodup then valAlts vs x else none) = some te := hx
    split at hx
    case isFalse => cases hx
    case isTrue hnd =>
    cases w with
    | obj kvs =>
      have hw' : (if (vs.map (·.name)).Nodup then (do
          let .str tag ← kvs.lookup "tag" | none
          wireAlts kvs tag vs) else none) = some tl := hw
      simp only [hnd, ↓reduceIte] at hw'
      cases hl : kvs.lookup "tag" with
      | none => simp [hl] at hw'
      | some tw =>
        cases tw with
        | str tag =>
          simp only [hl, Option.bind_eq_bind, Option.bind_some] at hw'
          obtain ⟨y, hy, hr⟩ := alts_dec tag kvs vs hnd hc x te tl hx hw' hs hu
          refine ⟨y, ?_, hr⟩
          show (if (vs.map (·.name)).Nodup then (do
            let .str tag ← kvs.lookup "tag" | none
            decAlts lookup kvs tag vs) else none) = some y
          simp only [hnd, ↓reduceIte, hl, Option.bind_eq_bind, Option.bind_some, hy]
        | _ => simp [hl] at hw'
    | _ =>
      have hw : (if (vs.map (·.name)).Nodup then none else none) = some tl := hw
      simp at hw
  | .table k v, hc, x, w, te, tl, hx, hw, hs, hu => by
    simp only [Ty.comparable, Bool.and_eq_true] at hc
    simp only [valTree, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    cases w <;> simp only [wireTree, reduceCtorEq, Option.map_eq_some_iff] at hw
    obtain ⟨tls, htls, rfl⟩ := hw
    rename_i ws
    simp only [Tree.map, Tree.maps_eq, Tree.same_bag, multi_map_left_iff] at hs
    obtain ⟨zs, hz, hp⟩ := hs
    obtain ⟨ws', hws', hf⟩ := forall2_perm hp.symm (mapM_forall2 htls)
    obtain ⟨ps', hps', hr⟩ := mapM_back (R := fun a c => Tree.Same (a.map β) c ∧ Undoes lookup β a.leaves)
      (S := fun (e e' : k.den0 × v.den0) => Ty.Same k e.1 e'.1 ∧ Ty.Same v e.2 e'.2)
      (d := fun (w : Wire) => match w with
        | .arr [a, b] => do pure (← dec lookup k a, ← dec lookup v b)
        | _ => none)
      (fun p w a c ha hc' h => by
        obtain ⟨pa, pb⟩ := p
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ha
        obtain ⟨ta, hta, tb, htb, rfl⟩ := ha
        match w, hc' with
        | .arr [wa, wb], hc' =>
          simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hc'
          obtain ⟨la, hla, lb, hlb, rfl⟩ := hc'
          obtain ⟨h1, h2⟩ := h
          simp only [Tree.map, Tree.maps, Tree.same_seq, Forall2] at h1
          have hl : Undoes lookup β ta.leaves ∧ Undoes lookup β tb.leaves :=
            ⟨h2.mono fun _ hk => by simp [Tree.leaves, Tree.leavess, hk],
              h2.mono fun _ hk => by simp [Tree.leaves, Tree.leavess, hk]⟩
          obtain ⟨a', ha', hsa⟩ := tree_dec k hc.1 pa wa ta la hta hla h1.1 hl.1
          obtain ⟨b', hb', hsb⟩ := tree_dec v hc.2 pb wb tb lb htb hlb h1.2.1 hl.2
          exact ⟨(a', b'), by simp [ha', hb'], hsa, hsb⟩) htes (mapM_of_forall2 hf)
      (forall2_and_mem hz fun a ha => hu.mono fun _ hk => Tree.mem_leavess ha hk)
    obtain ⟨ps, hps, hpp⟩ := mapM_perm hws' hps'
    have hu' : KeysUnique (Ty.semWith Dsl.base k).2 ps :=
      keysUnique_perm hpp (keysUnique_forall2 (fun _ _ _ _ ha hb => Ty.rel0_deq k hc.1 ha.1 hb.1) hr x.2)
    refine ⟨⟨ps, hu'⟩, ?_, ps', hr, hpp⟩
    show (do
      let pairs ← ws.mapM fun
        | .arr [a, b] => do pure (← dec lookup k a, ← dec lookup v b)
        | _ => none
      if h : KeysUnique (Ty.semWith Dsl.base k).2 pairs then some ⟨pairs, h⟩ else none) =
      (some ⟨ps, hu'⟩ : Option (Ty.table k v).den0)
    rw [hps]
    simp [hu']
  | .fn .., _, _, _, _, _, hx, _, _, _ | .param _, _, _, _, _, _, hx, _, _, _ | .dsl .., _, _, _, _, _, hx, _, _, _ => by
    simp [valTree] at hx
theorem trees_decs : (ts : List Ty) → Ty.comparables ts = true → (x : (Ty.semsWith Dsl.base ts).1) → (ws : List Wire) →
    (tes : List (Tree Key)) → (tls : List (Tree Name)) → valTrees ts x = some tes → wireTrees ts ws = some tls →
    Forall2 (fun a c => Tree.Same (a.map β) c) tes tls → Undoes lookup β (Tree.leavess tes) →
    ∃ y, decs lookup ts ws = some y ∧ Ty.relsWith Dsl.base (Dsl.rel0 ValRen.refl) ValRen.refl ts x y
  | [], _, (), ws, tes, tls, hx, hw, hs, _ => by
    simp only [valTrees, Option.some.injEq] at hx; subst hx
    cases ws with
    | nil => exact ⟨(), rfl, trivial⟩
    | cons => simp [wireTrees] at hw
  | t :: ts, hc, (x, xs), ws, tes, tls, hx, hw, hs, hu => by
    simp only [Ty.comparables, Bool.and_eq_true] at hc
    simp only [valTrees, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨te, h1, tes', h2, rfl⟩ := hx
    cases ws with
    | nil => simp [wireTrees] at hw
    | cons w ws =>
      simp only [wireTrees, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hw
      obtain ⟨tl, h3, tls', h4, rfl⟩ := hw
      obtain ⟨y, hy, hr⟩ := tree_dec t hc.1 x w te tl h1 h3 hs.1 (hu.mono fun _ hk => by simp [Tree.leavess, hk])
      obtain ⟨ys, hys, hrs⟩ := trees_decs ts hc.2 xs ws tes' tls' h2 h4 hs.2
        (hu.mono fun _ hk => by simp [Tree.leavess, hk])
      exact ⟨(y, ys), by simp [decs, hy, hys], hr, hrs⟩
theorem fields_dec (kvs : List (String × Wire)) : (fs : List Ty) → Ty.comparables fs = true →
    (keys : List String) → (x : (Ty.semsWith Dsl.base fs).1) → (tes : List (Tree Key)) → (tls : List (Tree Name)) →
    valTrees fs x = some tes → wireFields kvs fs keys = some tls →
    Forall2 (fun a c => Tree.Same (a.map β) c) tes tls → Undoes lookup β (Tree.leavess tes) →
    ∃ y, decFields lookup kvs fs keys = some y ∧ Ty.relsWith Dsl.base (Dsl.rel0 ValRen.refl) ValRen.refl fs x y
  | [], _, keys, (), tes, tls, hx, hw, _, _ => by
    simp only [valTrees, Option.some.injEq] at hx; subst hx
    cases keys with
    | nil => exact ⟨(), rfl, trivial⟩
    | cons => simp [wireFields] at hw
  | f :: fs, hc, keys, (x, xs), tes, tls, hx, hw, hs, hu => by
    simp only [Ty.comparables, Bool.and_eq_true] at hc
    simp only [valTrees, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨te, h1, tes', h2, rfl⟩ := hx
    cases keys with
    | nil => simp [wireFields] at hw
    | cons key keys =>
      simp only [wireFields, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hw
      obtain ⟨w, hkw, tl, h3, tls', h4, rfl⟩ := hw
      obtain ⟨y, hy, hr⟩ := tree_dec f hc.1 x w te tl h1 h3 hs.1 (hu.mono fun _ hk => by simp [Tree.leavess, hk])
      obtain ⟨ys, hys, hrs⟩ := fields_dec kvs fs hc.2 keys xs tes' tls' h2 h4 hs.2
        (hu.mono fun _ hk => by simp [Tree.leavess, hk])
      exact ⟨(y, ys), by simp [decFields, hkw, hy, hys], hr, hrs⟩
theorem alts_dec (tag : String) (kvs : List (String × Wire)) : (vs : List (Alt Ty)) → (vs.map (·.name)).Nodup →
    Ty.comparabless vs = true → (x : (Ty.semAltsWith Dsl.base vs).1) → (te : Tree Key) → (tl : Tree Name) →
    valAlts vs x = some te → wireAlts kvs tag vs = some tl → Tree.Same (te.map β) tl → Undoes lookup β te.leaves →
    ∃ y, decAlts lookup kvs tag vs = some y ∧ Ty.relAltsWith Dsl.base (Dsl.rel0 ValRen.refl) ValRen.refl vs x y
  | [], _, _, x, _, _, _, _, _, _ => nomatch x
  | ⟨n, fs, ls⟩ :: vs, hnd, hc, .inl x, te, tl, hx, hw, hs, hu => by
    simp only [Ty.comparabless, Bool.and_eq_true] at hc
    simp only [valAlts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨keys0, hk0, ts, hts, rfl⟩ := hx
    by_cases hn : n = tag
    · subst hn
      simp only [wireAlts, ↓reduceIte, hk0, Option.bind_eq_bind, Option.bind_some] at hw
      split at hw
      · rename_i hlen
        simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hw
        obtain ⟨tls, htls, rfl⟩ := hw
        simp only [Tree.map, Tree.maps, Tree.same_seq, Forall2] at hs
        rw [Tree.maps_eq] at hs
        obtain ⟨y, hy, hr⟩ := fields_dec kvs fs hc.1 _ x ts tls hts htls (forall2_map_left_iff.1 hs.2)
          (hu.mono fun _ hk => by simp [Tree.leaves, Tree.leavess, hk])
        refine ⟨.inl y, ?_, hr⟩
        simp [decAlts, hk0, hlen, hy]
      · cases hw
    · simp only [wireAlts, hn, ↓reduceIte] at hw
      obtain ⟨ts', rfl⟩ := wireAlts_head kvs tag vs tl hw
      exact absurd (head_name hs) hn
  | ⟨n, fs, ls⟩ :: vs, hnd, hc, .inr x, te, tl, hx, hw, hs, hu => by
    simp only [Ty.comparabless, Bool.and_eq_true] at hc
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [valAlts] at hx
    by_cases hn : n = tag
    · subst hn
      obtain ⟨a, ha, ts, rfl⟩ := valAlts_head vs x te hx
      obtain ⟨ts', rfl⟩ := wireAlts_head kvs n _ tl hw
      exact absurd (List.mem_map.2 ⟨a, ha, head_name hs⟩) hnd.1
    · simp only [wireAlts, hn, ↓reduceIte] at hw
      obtain ⟨y, hy, hr⟩ := alts_dec tag kvs vs hnd.2 hc.2 x te tl hx hw hs hu
      exact ⟨.inr y, by simp only [decAlts, hn, ↓reduceIte, hy]; rfl, hr⟩
end

end

section
variable (lookup : String → Option IdV) (β : Key → Name) (hβ : ∀ s i, lookup s = some i → β (.id i) = .id s)
include hβ

-- One mutual block proves the theorems together, so each sees the naming hypothesis only some of them use.
set_option linter.unusedSectionVars false

mutual
theorem dec_tree : (t : Ty) → (w : Wire) → (y : t.den0) → dec lookup t w = some y →
    ∃ te tl, valTree t y = some te ∧ wireTree t w = some tl ∧ Tree.Same (te.map β) tl
  | .int, .num n, y, h | .span, .num n, y, h => by
    cases Option.some.inj (show some n = some y from h); exact ⟨_, _, rfl, rfl, rfl⟩
  | .str, .str s, y, h => by
    obtain ⟨y, hy⟩ := y
    have h : Str.of? s = some ⟨y, hy⟩ := h
    simp only [Str.of?] at h
    split at h
    · cases h; exact ⟨_, _, rfl, rfl, rfl⟩
    · cases h
  | .point _, .num n, y, h => by
    cases Option.some.inj (show some n = some y from h); exact ⟨_, _, rfl, rfl, rfl⟩
  | .id, .str s, y, h => by
    have h : (Str.of? s).map IdV.named = some y := h
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 h
    have : n.1 = s := by
      simp only [Str.of?] at hn; split at hn
      · cases hn; rfl
      · cases hn
    subst this
    exact ⟨_, _, rfl, rfl, rfl⟩
  | .id, .obj kvs, y, h => by
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 (show (freshName? kvs).bind _ = some y from h)
    cases hl : lookup s with
    | none => rw [hl] at h; cases h
    | some i =>
      rw [hl] at h
      obtain ⟨rfl, a, b, rfl⟩ := freshOf_eq h
      refine ⟨_, _, rfl, show (freshName? kvs).map _ = _ by rw [hs]; rfl, ?_⟩
      simp only [Tree.map, hβ s _ hl]; rfl
  | .list t, .arr ws, ys, h => by
    have h : ws.mapM (dec lookup t) = some ys := h
    obtain ⟨tls, tes, h1, h2, h3⟩ := mapM_two (S := fun (c : Tree Name) (d : Tree Key) => Tree.Same (d.map β) c)
      (fun w y hy => by
        obtain ⟨te, tl, h1, h2, h3⟩ := dec_tree t w y hy
        exact ⟨tl, te, h2, h1, h3⟩) _ ys h
    refine ⟨.seq tes, .seq tls, by simp [valTree, h2], by simp [wireTree, h1], ?_⟩
    simp only [Tree.map, Tree.maps_eq]
    exact Tree.same_seq.2 (forall2_map_left_iff.2 (forall2_flip h3))
  | .bag t, .arr ws, ys, h => by
    have h : ws.mapM (dec lookup t) = some ys := h
    obtain ⟨tls, tes, h1, h2, h3⟩ := mapM_two (S := fun (c : Tree Name) (d : Tree Key) => Tree.Same (d.map β) c)
      (fun w y hy => by
        obtain ⟨te, tl, h1, h2, h3⟩ := dec_tree t w y hy
        exact ⟨tl, te, h2, h1, h3⟩) _ ys h
    refine ⟨.bag tes, .bag tls, by simp [valTree, h2], by simp [wireTree, h1], ?_⟩
    simp only [Tree.map, Tree.maps_eq]
    exact Tree.same_bag.2 (Multi.of_forall2 (forall2_map_left_iff.2 (forall2_flip h3)))
  | .tuple ts, .arr ws, y, h => by
    obtain ⟨tes, tls, h1, h2, h3⟩ := decs_trees ts ws y h
    refine ⟨.seq tes, .seq tls, by simp [valTree, h1], by simp [wireTree, h2], ?_⟩
    simp only [Tree.map, Tree.maps_eq]
    exact Tree.same_seq.2 (forall2_map_left_iff.2 h3)
  | .bool, .bool b, y, h => by
    cases Option.some.inj (show some b = some y from h); exact ⟨_, _, rfl, rfl, rfl⟩
  | .adt 0 _ _, _, _, h => nomatch (show (none : Option _) = some _ from h)
  | .adt 1 a vs, w, y, h => by
    have h : decNil vs w = some y := h
    have hw := encNil_null (encNil_decNil vs w y h)
    subst hw
    refine ⟨.atom (.atom "nil"), .atom (.atom "nil"), ?_, ?_, rfl⟩
    · show (encNil vs y).bind litTree = _
      rw [encNil_decNil vs _ y h]; rfl
    · show (if (decNil vs .null).isSome then litTree .null else none) = _
      rw [h]; rfl
  | .adt (i + 2) a vs, .obj kvs, y, h => by
    have h' : (if (vs.map (·.name)).Nodup then (do
        let .str tag ← kvs.lookup "tag" | none
        decAlts lookup kvs tag vs) else none) = some y := h
    split at h'
    case isFalse => cases h'
    case isTrue hnd =>
    cases hl : kvs.lookup "tag" with
    | none => simp [hl] at h'
    | some tw =>
      cases tw with
      | str tag =>
        simp only [hl, Option.bind_eq_bind, Option.bind_some] at h'
        obtain ⟨te, tl, h1, h2, h3⟩ := decAlts_trees kvs tag vs y h'
        refine ⟨te, tl, ?_, ?_, h3⟩
        · show (if (vs.map (·.name)).Nodup then valAlts vs y else none) = some te
          simp only [hnd, ↓reduceIte, h1]
        · show (if (vs.map (·.name)).Nodup then (do
            let .str tag ← kvs.lookup "tag" | none
            wireAlts kvs tag vs) else none) = some tl
          simp only [hnd, ↓reduceIte, hl, Option.bind_eq_bind, Option.bind_some, h2]
      | _ => simp [hl] at h'
  | .adt (_ + 2) _ vs, .null, y, h | .adt (_ + 2) _ vs, .bool _, y, h | .adt (_ + 2) _ vs, .num _, y, h
  | .adt (_ + 2) _ vs, .str _, y, h | .adt (_ + 2) _ vs, .arr _, y, h => by
    have h : (if (vs.map (·.name)).Nodup then none else none) = some y := h
    simp at h
  | .table k v, .arr ws, y, h => by
    have e : dec lookup (.table k v) (.arr ws) = (do
        let pairs ← ws.mapM fun (w : Wire) => match w with
          | .arr [a, b] => do pure (← dec lookup k a, ← dec lookup v b)
          | _ => none
        if h : KeysUnique (Ty.semWith Dsl.base k).2 pairs then some ⟨pairs, h⟩ else none) := rfl
    rw [e, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ps, hps, h⟩ := h
    split at h
    · cases h
      obtain ⟨tls, tes, h1, h2, h3⟩ := mapM_two (S := fun (c : Tree Name) (d : Tree Key) => Tree.Same (d.map β) c)
        (g := fun (w : Wire) => match w with
          | .arr [a, b] => do pure (Tree.seq [← wireTree k a, ← wireTree v b])
          | _ => none)
        (k := fun (e : k.den0 × v.den0) => do pure (Tree.seq [← valTree k e.1, ← valTree v e.2]))
        (fun w p hp => by
          match w, hp with
          | .arr [wa, wb], hp =>
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hp
            obtain ⟨a, ha, b, hb, rfl⟩ := hp
            obtain ⟨ta, la, ha1, ha2, ha3⟩ := dec_tree k wa a ha
            obtain ⟨tb, lb, hb1, hb2, hb3⟩ := dec_tree v wb b hb
            refine ⟨.seq [la, lb], .seq [ta, tb], by simp [ha2, hb2], by simp [ha1, hb1], ?_⟩
            simp only [Tree.map, Tree.maps_eq]
            exact Tree.same_seq.2 ⟨ha3, hb3, trivial⟩) ws ps hps
      refine ⟨.bag tes, .bag tls, ?_, by simp only [wireTree]; erw [h1]; rfl, ?_⟩
      · show (ps.mapM fun (a, b) => do pure (Tree.seq [← valTree k a, ← valTree v b])).map Tree.bag = _
        erw [h2]; rfl
      · simp only [Tree.map, Tree.maps_eq]
        exact Tree.same_bag.2 (Multi.of_forall2 (forall2_map_left_iff.2 (forall2_flip h3)))
    · cases h
  | .int, .null, _, h | .int, .bool _, _, h | .int, .str _, _, h | .int, .arr _, _, h | .int, .obj _, _, h
  | .str, .null, _, h | .str, .bool _, _, h | .str, .num _, _, h | .str, .arr _, _, h | .str, .obj _, _, h
  | .point _, .null, _, h | .point _, .bool _, _, h | .point _, .str _, _, h | .point _, .arr _, _, h
  | .point _, .obj _, _, h
  | .id, .null, _, h | .id, .bool _, _, h | .id, .num _, _, h | .id, .arr _, _, h
  | .list _, .null, _, h | .list _, .bool _, _, h | .list _, .num _, _, h | .list _, .str _, _, h
  | .list _, .obj _, _, h | .bag _, .null, _, h | .bag _, .bool _, _, h | .bag _, .num _, _, h
  | .bag _, .str _, _, h | .bag _, .obj _, _, h | .tuple _, .null, _, h | .tuple _, .bool _, _, h
  | .tuple _, .num _, _, h | .tuple _, .str _, _, h | .tuple _, .obj _, _, h
  | .table _ _, .null, _, h | .table _ _, .bool _, _, h | .table _ _, .num _, _, h | .table _ _, .str _, _, h
  | .table _ _, .obj _, _, h | .fn .., _, _, h | .param _, _, _, h | .dsl .., _, _, h => nomatch h
theorem decs_trees : (ts : List Ty) → (ws : List Wire) → (y : (Ty.semsWith Dsl.base ts).1) →
    decs lookup ts ws = some y → ∃ tes tls, valTrees ts y = some tes ∧ wireTrees ts ws = some tls ∧
      Forall2 (fun a c => Tree.Same (a.map β) c) tes tls
  | [], [], (), _ => ⟨[], [], rfl, rfl, trivial⟩
  | t :: ts, w :: ws, y, h => by
    have h : (do pure (← dec lookup t w, ← decs lookup ts ws)) = some y := h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨y, hy, ys, hys, he⟩ := h
    obtain rfl := Option.some.inj he
    obtain ⟨te, tl, h1, h2, h3⟩ := dec_tree t w y hy
    obtain ⟨tes, tls, h4, h5, h6⟩ := decs_trees ts ws ys hys
    exact ⟨te :: tes, tl :: tls, by simp [valTrees, h1, h4], by simp [wireTrees, h2, h5], h3, h6⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => nomatch h
theorem decFields_trees (kvs : List (String × Wire)) : (fs : List Ty) → (keys : List String) →
    (y : (Ty.semsWith Dsl.base fs).1) → decFields lookup kvs fs keys = some y →
    ∃ tes tls, valTrees fs y = some tes ∧ wireFields kvs fs keys = some tls ∧
      Forall2 (fun a c => Tree.Same (a.map β) c) tes tls
  | [], [], (), _ => ⟨[], [], rfl, rfl, trivial⟩
  | f :: fs, key :: keys, y, h => by
    have h : (do pure (← dec lookup f (← kvs.lookup key), ← decFields lookup kvs fs keys)) = some y := h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨w, hw, y, hy, ys, hys, he⟩ := h
    obtain rfl := Option.some.inj he
    obtain ⟨te, tl, h1, h2, h3⟩ := dec_tree f w y hy
    obtain ⟨tes, tls, h4, h5, h6⟩ := decFields_trees kvs fs keys ys hys
    exact ⟨te :: tes, tl :: tls, by simp [valTrees, h1, h4], by simp [wireFields, hw, h2, h5], h3, h6⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => nomatch h
theorem decAlts_trees (kvs : List (String × Wire)) (tag : String) : (vs : List (Alt Ty)) →
    (y : (Ty.semAltsWith Dsl.base vs).1) → decAlts lookup kvs tag vs = some y →
    ∃ te tl, valAlts vs y = some te ∧ wireAlts kvs tag vs = some tl ∧ Tree.Same (te.map β) tl
  | [], _, h => by simp [decAlts] at h
  | ⟨n, fs, ls⟩ :: vs, y, h => by
    by_cases hn : n = tag
    · subst hn
      simp only [decAlts, ↓reduceIte, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨keys, hk, h⟩ := h
      split at h
      · rename_i hc
        simp only [beq_iff_eq] at hc
        simp only [Option.bind_eq_some_iff, Option.pure_def] at h
        obtain ⟨ys, hys, he⟩ := h
        cases Option.some.inj he
        obtain ⟨tes, tls, h1, h2, h3⟩ := decFields_trees kvs fs _ ys hys
        refine ⟨.seq (.atom (.bin n) :: tes), .seq (.atom (.bin n) :: tls), ?_, ?_, ?_⟩
        · simp [valAlts, hk, h1]
        · simp [wireAlts, hk, hc, h2]
        · simp only [Tree.map, Tree.maps, Tree.same_seq]
          refine ⟨rfl, ?_⟩
          rw [Tree.maps_eq]; exact forall2_map_left_iff.2 h3
      · cases h
    · simp only [decAlts, hn, ↓reduceIte] at h
      cases hy : decAlts lookup kvs tag vs with
      | none => rw [hy] at h; cases h
      | some y' =>
      rw [hy] at h
      obtain rfl := Option.some.inj h
      obtain ⟨te, tl, h1, h2, h3⟩ := decAlts_trees kvs tag vs y' hy
      exact ⟨te, tl, by simpa [valAlts] using h1, by simpa [wireAlts, hn] using h2, h3⟩
end

end

end Trees

end Tazuna.Trace
