import Std.Data.String.ToNat
import Tazuna.Trace.VerifyThm
import Tazuna.Trace.Write
import Tazuna.Semantics.StepSame

namespace Tazuna.Trace

variable {T : Ir.TypeTable}

open Tazuna.Ir Tazuna.Ir.Step

section TreeParts
variable {β : Key → Name}

/-- `encsBy` writes what both tree readers read, given it value by value. -/
theorem encsBy_trees : {ts : List Ty} → {f : (t : Ty) → t ∈ ts → t.den0 T → Option Wire} →
    {g : (t : Ty) → t ∈ ts → t.den0 T → Option (Tree Key)} → {k : (t : Ty) → t ∈ ts → Wire → Option (Tree Name)} →
    (∀ t m x w, f t m x = some w → ∃ te tl, g t m x = some te ∧ k t m w = some tl ∧ Tree.Same (te.map β) tl) →
    (x : (Ty.semsWith Dsl.base T ts).1) → (ws : List Wire) → encsBy ts x f = some ws →
    ∃ tes tls, encsBy ts x g = some tes ∧ wireTreesBy ts ws k = some tls ∧
      Forall2 (fun a c => Tree.Same (a.map β) c) tes tls
  | [], _, _, _, _, (), ws, h => by
    simp only [encsBy, Option.some.injEq] at h; subst h; exact ⟨[], [], rfl, rfl, trivial⟩
  | _ :: _, _, _, _, hf, (x, xs), ws, h => by
    simp only [encsBy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, hw, ws', hws', rfl⟩ := h
    obtain ⟨te, tl, h1, h2, h3⟩ := hf _ List.mem_cons_self x w hw
    obtain ⟨tes, tls, h4, h5, h6⟩ := encsBy_trees (fun t' m => hf t' (List.mem_cons_of_mem _ m)) xs ws' hws'
    exact ⟨te :: tes, tl :: tls, by simp [encsBy, h1, h4], by simp [wireTreesBy, h2, h5], h3, h6⟩

/-- `encsBy_trees` for values read from an object by keys. -/
theorem encsBy_fieldTrees : {ts : List Ty} → {f : (t : Ty) → t ∈ ts → t.den0 T → Option Wire} →
    {g : (t : Ty) → t ∈ ts → t.den0 T → Option (Tree Key)} → {k : (t : Ty) → t ∈ ts → Wire → Option (Tree Name)} →
    (∀ t m x w, f t m x = some w → ∃ te tl, g t m x = some te ∧ k t m w = some tl ∧ Tree.Same (te.map β) tl) →
    (x : (Ty.semsWith Dsl.base T ts).1) → (ws : List Wire) → encsBy ts x f = some ws →
    ∀ (keys : List String) (kvs : List (String × Wire)), keys.length = ws.length →
    (∀ k w, (k, w) ∈ keys.zip ws → kvs.lookup k = some w) →
    ∃ tes tls, encsBy ts x g = some tes ∧ wireFieldsBy kvs ts keys k = some tls ∧
      Forall2 (fun a c => Tree.Same (a.map β) c) tes tls
  | [], _, _, _, _, (), ws, h, keys, kvs, hlen, _ => by
    simp only [encsBy, Option.some.injEq] at h; subst h
    cases keys with
    | nil => exact ⟨[], [], rfl, rfl, trivial⟩
    | cons _ _ => simp at hlen
  | _ :: _, _, _, _, hf, (x, xs), ws, h, keys, kvs, hlen, hkv => by
    simp only [encsBy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, hw, ws', hws', rfl⟩ := h
    cases keys with
    | nil => simp at hlen
    | cons key keys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hhead := hkv key w (by simp)
      have hrest : ∀ k w, (k, w) ∈ keys.zip ws' → kvs.lookup k = some w := fun k w hm => hkv k w (by simp [hm])
      obtain ⟨te, tl, h1, h2, h3⟩ := hf _ List.mem_cons_self x w hw
      obtain ⟨tes, tls, h4, h5, h6⟩ :=
        encsBy_fieldTrees (fun t' m => hf t' (List.mem_cons_of_mem _ m)) xs ws' hws' keys kvs hlen hrest
      exact ⟨te :: tes, tl :: tls, by simp [encsBy, h1, h4], by simp [wireFieldsBy, hhead, h2, h5], h3, h6⟩

end TreeParts

/-- `wireAlts` finds the variant a value of variants is of, by its name, and reads its fields as `G` does. -/
theorem wireAlts_view (kvs : List (String × Wire)) : {vs : List (Alt Ty)} → (vs.map (·.name)).Nodup →
    (x : (Ty.semAltsWith Dsl.base T vs).1) → {G : (v : Fin vs.length) → List String → Option (List (Tree Name))} →
    {keys : List String} → (vs.get (Alts.view x).1).keys? = some keys → kvs.length = keys.length →
    {ts : List (Tree Name)} → G (Alts.view x).1 keys = some ts →
    wireAlts kvs (vs.get (Alts.view x).1).name vs G = some (.seq (.atom (.bin (vs.get (Alts.view x).1).name) :: ts))
  | [], _, x, _, _, _, _, _, _ => nomatch x
  | ⟨n, fs⟩ :: _, _, .inl _, G, keys, hk, hlen, ts, hz => by
    have hk' : Alt.keys? ⟨n, fs⟩ = some keys := hk
    have hz' : G ⟨0, by simp⟩ keys = some ts := hz
    show wireAlts kvs n (⟨n, fs⟩ :: _) G = some (.seq (.atom (.bin n) :: ts))
    have hz'' : G 0 keys = some ts := hz
    rw [wireAlts, ite_eq_left rfl, hk']
    simp [hlen, hz'']
  | ⟨n, fs⟩ :: vs, hnd, .inr y, G, keys, hk, hlen, ts, hz => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have ih := wireAlts_view kvs hnd.2 y (G := fun v => G v.succ) hk hlen hz
    have hmem : (vs.get (Alts.view y).1).name ∈ vs.map (·.name) := List.mem_map_of_mem (List.get_mem _ _)
    have hne : n ≠ ((⟨n, fs⟩ :: vs).get (Alts.view y).1.succ).name := by
      intro e; apply hnd.1; show n ∈ _; rw [e]; exact hmem
    simp only [Alts.view, wireAlts, hne, ↓reduceIte]
    exact ih

section Trees
variable (name : IdV → Option String) (β : Key → Name) (hβ : ∀ i s, name i = some s → β (.id i) = .id s)
include hβ

theorem enc_tree : (t : Ty) → (x : t.den0 T) → (w : Wire) → enc name t x = some w →
    ∃ te tl, valTree t x = some te ∧ wireTree (T := T) t w = some tl ∧ Tree.Same (te.map β) tl
  | .int, x, w, h => by
    simp only [enc, Option.some.injEq] at h; subst h
    exact ⟨_, .atom (.int x), valTree_int x, by rw [wireTree.eq_def], rfl⟩
  | .span, x, w, h => by
    simp only [enc, Option.some.injEq] at h; subst h
    exact ⟨_, .atom (.int x), valTree_span x, by rw [wireTree.eq_def], rfl⟩
  | .str, x, w, h => by
    simp only [enc, Option.some.injEq] at h; subst h
    exact ⟨_, .atom (.bin x.1), valTree_str x, by rw [wireTree.eq_def], rfl⟩
  | .bool, x, w, h => by
    simp only [enc, Option.some.injEq] at h; subst h
    refine ⟨.atom (.atom (if (show Bool from x) then "true" else "false")),
      .atom (.atom (if (show Bool from x) then "true" else "false")),
      by rw [valTree_bool]; rfl, by rw [wireTree.eq_def]; rfl, rfl⟩
  | .point _, x, w, h => by
    simp only [enc, Option.some.injEq] at h; subst h
    exact ⟨_, .atom (.int x), valTree_point _ x, by rw [wireTree.eq_def], rfl⟩
  | .id, .fresh a b, w, h => by
    simp only [enc, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    refine ⟨.leaf (.id (.fresh a b)), .leaf (.id s), valTree_id (T := T) (.fresh a b), by rw [wireTree.eq_def]; rfl, ?_⟩
    show Tree.Same (.leaf (β (.id (.fresh a b)))) (.leaf (.id s))
    rw [hβ _ s hs]; rfl
  | .id, .named n, w, h => by
    simp only [enc, Option.some.injEq] at h; subst h
    exact ⟨.atom (.bin n.1), .atom (.bin n.1), valTree_id (T := T) (.named n), by rw [wireTree.eq_def], rfl⟩
  | .list t, xs, w, h => by
    simp only [enc, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨tes, tls, h1, h2, h3⟩ := mapM_two (S := fun (a : Tree Key) (c : Tree Name) => Tree.Same (a.map β) c) (enc_tree t) xs ws hws
    refine ⟨.seq tes, .seq tls, by rw [valTree]; simp [h1], by rw [wireTree.eq_def]; simp [h2], ?_⟩
    simp only [Tree.map, Tree.maps_eq]
    exact Tree.same_seq.2 (forall2_map_left_iff.2 h3)
  | .bag t, xs, w, h => by
    simp only [enc, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨tes, tls, h1, h2, h3⟩ := mapM_two (S := fun (a : Tree Key) (c : Tree Name) => Tree.Same (a.map β) c) (enc_tree t) _ ws hws
    obtain ⟨tes', h1', hp⟩ := mapM_perm (List.mergeSort_perm xs _) h1
    refine ⟨.bag tes', .bag tls, by rw [valTree]; simp [h1'], by rw [wireTree.eq_def]; simp [h2], ?_⟩
    simp only [Tree.map, Tree.maps_eq]
    exact Tree.same_bag.2 ((Multi.of_forall2 (forall2_map_left_iff.2 h3)).perm_left (hp.map _))
  | .tuple ts, x, w, h => by
    rw [enc_tuple, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨tes, tls, h1, h2, h3⟩ := encsBy_trees (fun t m y w hw => enc_tree t y w hw) x ws hws
    refine ⟨.seq tes, .seq tls, by rw [valTree_tuple]; exact congrArg (Option.map _) h1,
      by rw [wireTree_tuple]; exact congrArg (Option.map _) h2, ?_⟩
    simp only [Tree.map, Tree.maps_eq]
    exact Tree.same_seq.2 (forall2_map_left_iff.2 h3)
  | .adt i a, x, w, h => by
    by_cases hi : i = PreludeTy.nil.index
    · subst hi
      rw [enc_nil] at h
      obtain rfl := encNil_null h
      refine ⟨.atom (.atom "nil"), .atom (.atom "nil"), ?_, ?_, rfl⟩
      · rw [valTree_nil, h]; rfl
      · rw [wireTree_nil, decNil_encNil _ _ _ h]; rfl
    rw [enc_adt name hi] at h
    split at h
    case isFalse => cases h
    case isTrue hnd =>
    simp only [encAlts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨keys, hk, ws, hws, rfl⟩ := h
    have hlen : keys.length = ws.length := by
      rw [(Alt.keys?_eq.1 hk).2.1, encsBy_length _ ws hws, Alt.tys, List.length_map]
    obtain ⟨tes, tls, h1, h2, h3⟩ := encsBy_fieldTrees (g := fun t _ z => valTree t z)
      (k := fun t _ w => wireTree (T := T) t w) (fun t m z w hw => enc_tree t z w hw) _ ws hws keys _ hlen
      (keys_lookup hk ws hlen)
    have hlen' : (sortKeys (keys.zip ws)).length = keys.length := by simp [sortKeys, hlen]
    refine ⟨.seq (.atom (.bin ((TypeDecl.altsAt T i a).get (Alts.view (Adt.toAlts x)).1).name) :: tes),
      .seq (.atom (.bin ((TypeDecl.altsAt T i a).get (Alts.view (Adt.toAlts x)).1).name) :: tls), ?_, ?_, ?_⟩
    · rw [valTree_adt hi]
      simp only [hnd, ↓reduceIte, valAlts, hk, Option.bind_eq_bind, Option.bind_some]
      rw [show valTrees _ _ = some tes from h1]; rfl
    · rw [wireTree_adt hi]
      simp only [hnd, ↓reduceIte, variantOf?, Option.bind_some]
      exact wireAlts_view _ hnd (Adt.toAlts x) hk hlen' h2
    · simp only [Tree.map, Tree.maps_eq, List.map_cons]
      exact Tree.same_seq.2 ⟨rfl, forall2_map_left_iff.2 h3⟩
  | .table k v, x, w, h => by
    rw [enc, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨tes, tls, h1, h2, h3⟩ := mapM_two (S := fun (a : Tree Key) (c : Tree Name) => Tree.Same (a.map β) c)
      (g := fun (e : k.den0 T × v.den0 T) => do pure (Tree.seq [← valTree k e.1, ← valTree v e.2]))
      (k := fun (w : Wire) => (pairOf (wireTree (T := T) k) (wireTree (T := T) v) w).map fun (a, b) => Tree.seq [a, b])
      (by
      intro ⟨a, b⟩ w hw
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hw
      obtain ⟨wa, ha, wb, hb, rfl⟩ := hw
      obtain ⟨ta, la, ha1, ha2, ha3⟩ := enc_tree k a wa ha
      obtain ⟨tb, lb, hb1, hb2, hb3⟩ := enc_tree v b wb hb
      refine ⟨.seq [ta, tb], .seq [la, lb], by simp [ha1, hb1], by simp [pairOf, ha2, hb2], ?_⟩
      simp only [Tree.map, Tree.maps_eq]
      exact Tree.same_seq.2 ⟨ha3, hb3, trivial⟩) _ ws hws
    obtain ⟨tes', h1', hp⟩ := mapM_perm (List.mergeSort_perm x.1 _) h1
    refine ⟨.bag tes', .bag tls, ?_, ?_, ?_⟩
    · rw [valTree_table, h1']; rfl
    · rw [wireTree.eq_def]; simp only [h2, Option.map_some]
    · simp only [Tree.map, Tree.maps_eq]
      exact Tree.same_bag.2 ((Multi.of_forall2 (forall2_map_left_iff.2 h3)).perm_left (hp.map _))
  | .fn .., _, _, h | .param _, _, _, h | .dsl .., _, _, h => by simp [enc] at h
termination_by t => t.size T

end Trees

section Same


theorem encNil_ids {vs : List (Alt Ty)} {x : (Ty.semAltsWith Dsl.base T vs).1} {w : Wire}
    (h : encNil vs x = some w) {γ : Type} (f : (t : Ty) → t ∈ (vs.get (Alts.view x).1).tys → t.den0 T → γ) :
    Dens.mapMem _ (Alts.view x).2 f = [] := by
  match vs, x, h, f with
  | [], x, _, _ => exact nomatch x
  | ⟨_, []⟩ :: _, .inl (), _, _ => rfl
  | ⟨_, _ :: _⟩ :: _, .inl _, h, _ => have h : none = some w := h; cases h
  | ⟨_, fs⟩ :: _, .inr _, h, _ => cases fs <;> (have h : none = some w := h; cases h)

theorem freshKeys_append (a b : List IdV) : freshKeys (a ++ b) = freshKeys a ++ freshKeys b := List.filterMap_append

theorem mem_freshKeys {k : Key} {xs : List IdV} (h : k ∈ freshKeys xs) :
    ∃ a b, k = .id (.fresh a b) ∧ IdV.fresh a b ∈ xs := by
  obtain ⟨i, hi, hk⟩ := List.mem_filterMap.1 h
  rcases i with ⟨a, b⟩ | _
  · cases hk; exact ⟨a, b, rfl, hi⟩
  · cases hk

theorem fresh_mem_freshKeys {a : Nat} {b : Str} {xs : List IdV} (h : IdV.fresh a b ∈ xs) :
    Key.id (.fresh a b) ∈ freshKeys xs := List.mem_filterMap.2 ⟨_, h, rfl⟩

theorem perm_flatMap_forall2 {α : Type} {f : α → List IdV} {r : α → Tree Key → Prop}
    (hr : ∀ a te, r a te → te.leaves.Perm (freshKeys (f a))) :
    {xs : List α} → {tes : List (Tree Key)} → Forall2 r xs tes →
      (Tree.leavess tes).Perm (freshKeys (xs.flatMap f))
  | [], [], _ => by simp [Tree.leavess, freshKeys]
  | x :: xs, te :: tes, ⟨h, hs⟩ => by
    simp only [Tree.leavess, List.flatMap_cons, freshKeys_append]
    exact (hr x te h).append (perm_flatMap_forall2 hr hs)
  | [], _ :: _, h | _ :: _, [], h => h.elim

/-- The leaves of a tuple's trees are the fresh ids of its values, given it value by value. -/
theorem encsBy_leaves : {ts : List Ty} → {g : (t : Ty) → t ∈ ts → t.den0 T → Option (Tree Key)} →
    {e : (t : Ty) → t ∈ ts → t.den0 T → List IdV} →
    (∀ t m y te, g t m y = some te → te.leaves.Perm (freshKeys (e t m y))) →
    (x : (Ty.semsWith Dsl.base T ts).1) → (tes : List (Tree Key)) → encsBy ts x g = some tes →
    (Tree.leavess tes).Perm (freshKeys (Dens.mapMem ts x e).flatten)
  | [], _, _, _, (), tes, hx => by
    simp only [encsBy, Option.some.injEq] at hx; subst hx; simp [Tree.leavess, Dens.mapMem_nil, freshKeys]
  | _ :: _, _, _, hg, (x, xs), tes, hx => by
    simp only [encsBy, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨te, h1, tes0, h2, rfl⟩ := hx
    simp only [Tree.leavess, Dens.mapMem_cons, List.flatten_cons, freshKeys_append]
    exact (hg _ _ x te h1).append (encsBy_leaves (fun t' m => hg t' (List.mem_cons_of_mem _ m)) xs tes0 h2)

theorem valTree_leaves : (t : Ty) → (x : t.den0 T) → (te : Tree Key) → valTree t x = some te →
    te.leaves.Perm (freshKeys (idsOf t x))
  | .int, x, te, hx => by
    rw [valTree_int, Option.some.injEq] at hx; subst hx; rw [idsOf.eq_def]; simp [Tree.leaves, freshKeys]
  | .span, x, te, hx => by
    rw [valTree_span, Option.some.injEq] at hx; subst hx; rw [idsOf.eq_def]; simp [Tree.leaves, freshKeys]
  | .point _, x, te, hx => by
    rw [valTree_point, Option.some.injEq] at hx; subst hx; rw [idsOf.eq_def]; simp [Tree.leaves, freshKeys]
  | .str, x, te, hx => by
    rw [valTree_str, Option.some.injEq] at hx; subst hx; rw [idsOf.eq_def]; simp [Tree.leaves, freshKeys]
  | .bool, x, te, hx => by
    rw [valTree_bool] at hx; simp only [litTree, Option.some.injEq] at hx; subst hx; rw [idsOf.eq_def]
    simp [Tree.leaves, freshKeys]
  | .id, .fresh a b, te, hx => by
    rw [valTree_id (T := T) (.fresh a b), Option.some.injEq] at hx; subst hx; erw [idsOf_id]; exact .refl _
  | .id, .named n, te, hx => by
    rw [valTree_id (T := T) (.named n), Option.some.injEq] at hx; subst hx; erw [idsOf_id]; exact .refl _
  | .list t, xs, te, hx => by
    rw [valTree] at hx
    simp only [Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    rw [idsOf]; simp only [Tree.leaves]
    exact perm_flatMap_forall2 (fun a te h => valTree_leaves t a te h) (mapM_forall2 htes)
  | .bag t, xs, te, hx => by
    rw [valTree] at hx
    simp only [Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    rw [idsOf]; simp only [Tree.leaves]
    exact (perm_flatMap_forall2 (fun a te h => valTree_leaves t a te h) (mapM_forall2 htes)).trans
      (((List.mergeSort_perm xs _).symm.flatMap_right _).filterMap _)
  | .tuple ts, x, te, hx => by
    rw [valTree_tuple, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    rw [idsOf]; simp only [Tree.leaves]
    exact encsBy_leaves (fun t m y te h => valTree_leaves t y te h) x tes htes
  | .adt i a, x, te, hx => by
    by_cases hi : i = PreludeTy.nil.index
    · subst hi
      rw [valTree_nil, Option.bind_eq_some_iff] at hx
      obtain ⟨w, hw, hl⟩ := hx
      obtain rfl := encNil_null hw
      simp only [litTree, Option.some.injEq] at hl
      subst hl
      rw [idsOf]; rw [encNil_ids hw]
      simp [Tree.leaves, freshKeys]
    rw [valTree_adt hi] at hx
    split at hx
    · simp only [valAlts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
      obtain ⟨-, -, ts, hts, rfl⟩ := hx
      rw [idsOf]
      simp only [Tree.leaves, Tree.leavess, List.nil_append]
      exact encsBy_leaves (fun t m y te h => valTree_leaves t y te h) _ ts hts
    · cases hx
  | .table k v, x, te, hx => by
    rw [valTree_table, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    rw [idsOf]; simp only [Tree.leaves]
    refine (perm_flatMap_forall2 (f := fun (e : k.den0 T × v.den0 T) => idsOf k e.1 ++ idsOf v e.2)
      (fun e te h => ?_) (mapM_forall2 htes)).trans (((List.mergeSort_perm x.1 _).symm.flatMap_right _).filterMap _)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ta, ha, tb, hb, rfl⟩ := h
    simp only [Tree.leaves, Tree.leavess, List.append_nil, freshKeys_append]
    exact (valTree_leaves k e.1 ta ha).append (valTree_leaves v e.2 tb hb)
  | .fn .., _, _, hx | .param _, _, _, hx | .dsl .., _, _, hx => by rw [valTree] at hx; cases hx
termination_by t => t.size T


end Same

section PartialBinding

theorem numberedName_inj {p : String} {a b : Nat} (h : p ++ toString a = p ++ toString b) : a = b := by
  have h2 : (p ++ toString a).toList = (p ++ toString b).toList := congrArg String.toList h
  simp only [String.toList_append] at h2
  exact Nat.repr_injective (String.toList_injective (List.append_cancel_left h2))

theorem idNames_nodup (n : Nat) : (idNames n).Nodup :=
  List.Pairwise.map _ (fun a b hab he => hab (by have := numberedName_inj (p := "id") (by simpa using he); omega))
    List.nodup_range

theorem wireNames_nodup (n : Nat) : (wireNames n).Nodup :=
  List.Pairwise.map _ (fun a b hab he => hab (by have := numberedName_inj (p := "r") (by simpa using he); omega))
    List.nodup_range

theorem PartialBinding.Good.one {b : PartialBinding} (h : b.Good) : b.OneToOne where
  ids := ⟨fun _ _ _ hs hs' => congrArg Prod.snd (nodup_map_inj h.keys hs hs' rfl),
    fun _ _ _ hs hs' => congrArg Prod.fst (nodup_map_inj (h.ok.names ▸ idNames_nodup _) hs hs' rfl)⟩
  wires := ⟨fun _ _ _ hs hs' => congrArg Prod.snd (nodup_map_inj h.wkeys hs hs' rfl),
    fun _ _ _ hs hs' => congrArg Prod.fst (nodup_map_inj (h.wnames ▸ wireNames_nodup _) hs hs' rfl)⟩

theorem PartialBinding.bindOne_ids (ns : PartialBinding) (x : IdV) : (ns.bindOne x).wires = ns.wires ∧
    ((ns.bindOne x).ids = ns.ids ∨ ns.ids.any (·.1 == x) = false ∧ (∃ a b, x = .fresh a b) ∧
      ∃ n, (ns.bindOne x).ids = ns.ids ++ [(x, n)]) := by
  unfold PartialBinding.bindOne
  cases x with
  | named s => exact ⟨rfl, .inl rfl⟩
  | fresh a b =>
    dsimp only
    split
    · exact ⟨rfl, .inl rfl⟩
    · rename_i hx
      simp only [Bool.not_eq_true] at hx
      exact ⟨rfl, .inr ⟨hx, ⟨a, b, rfl⟩, _, rfl⟩⟩

theorem PartialBinding.bindOne_good {ns : PartialBinding} (h : ns.Good) (x : IdV) :
    (ns.bindOne x).Good ∧ ns.Sub (ns.bindOne x) ∧ (ns.bindOne x).wires = ns.wires := by
  have hok := (PartialBinding.bindOne_ok x).1 h.ok
  obtain ⟨hw, hi⟩ := PartialBinding.bindOne_ids ns x
  refine ⟨⟨hok, ?_, hw ▸ h.wkeys, hw ▸ h.wnames⟩, ⟨?_, fun _ hp => hw ▸ hp⟩, hw⟩
  · rcases hi with hi | ⟨hx, -, n, hi⟩
    · rw [hi]; exact h.keys
    · rw [hi]
      simp only [List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.2 ⟨h.keys, List.nodup_cons.2 ⟨List.not_mem_nil, .nil⟩, fun a ha b hb => ?_⟩
      simp at hb; subst hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      intro he
      have : ns.ids.any (·.1 == b) = true := List.any_eq_true.2 ⟨p, hp, by simp [he]⟩
      rw [hx] at this; cases this
  · rcases hi with hi | ⟨-, -, n, hi⟩
    · rw [hi]; exact fun _ hp => hp
    · rw [hi]; exact fun _ hp => List.mem_append_left _ hp

theorem PartialBinding.bind_good : (xs : List IdV) → {b : PartialBinding} → b.Good →
    (b.bind xs).Good ∧ b.Sub (b.bind xs) ∧ (b.bind xs).wires = b.wires
  | [], b, h => ⟨h, .refl b, rfl⟩
  | x :: xs, b, h => by
    obtain ⟨h1, s1, w1⟩ := PartialBinding.bindOne_good h x
    obtain ⟨h2, s2, w2⟩ := PartialBinding.bind_good xs h1
    exact ⟨h2, s1.trans s2, w2.trans w1⟩

theorem PartialBinding.bind_append (b : PartialBinding) (xs ys : List IdV) : b.bind (xs ++ ys) = (b.bind xs).bind ys := by
  simp [PartialBinding.bind, List.foldl_append]

theorem PartialBinding.bind_mem : (xs : List IdV) → (ns : PartialBinding) → ∀ p ∈ (ns.bind xs).ids, p ∈ ns.ids ∨
    (p.1 ∈ xs ∧ ns.ids.any (·.1 == p.1) = false ∧ ∃ a b, p.1 = .fresh a b)
  | [], ns, p, hp => .inl hp
  | x :: xs, ns, p, hp => by
    have ih := PartialBinding.bind_mem xs (ns.bindOne x) p hp
    obtain ⟨-, hi⟩ := PartialBinding.bindOne_ids ns x
    have grow : ∀ q ∈ ns.ids, q ∈ (ns.bindOne x).ids := fun q hq => by
      rcases hi with hi | ⟨-, -, n, hi⟩
      · rw [hi]; exact hq
      · rw [hi]; exact List.mem_append_left _ hq
    have anyF : ∀ y, (ns.bindOne x).ids.any (·.1 == y) = false → ns.ids.any (·.1 == y) = false := fun y hy => by
      simp only [List.any_eq_false, beq_iff_eq] at hy ⊢; exact fun q hq => hy q (grow q hq)
    rcases ih with ih | ⟨h1, h2, h3⟩
    · rcases hi with hi | ⟨hx, hf, n, hi⟩
      · rw [hi] at ih; exact .inl ih
      · rw [hi] at ih
        rcases List.mem_append.1 ih with ih | ih
        · exact .inl ih
        · simp only [List.mem_singleton] at ih; subst ih
          exact .inr ⟨List.mem_cons_self, hx, hf⟩
    · exact .inr ⟨List.mem_cons_of_mem _ h1, anyF _ h2, h3⟩

theorem PartialBinding.bind_names {ns : PartialBinding} {xs : List IdV} :
    ∀ a b, IdV.fresh a b ∈ xs → ∃ n, (IdV.fresh a b, n) ∈ (ns.bind xs).ids := fun a b hx => by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (PartialBinding.bind_named xs a b hx)
  exact ⟨n, lookup_mem hn⟩

theorem PartialBinding.wire_good {ns : PartialBinding} (h : ns.Good) (n : Nat) :
    (ns.wire n).1.Good ∧ ns.Sub (ns.wire n).1 ∧ (ns.wire n).1.ids = ns.ids ∧ (n, (ns.wire n).2) ∈ (ns.wire n).1.wires ∧
      ∀ p ∈ (ns.wire n).1.wires, p ∈ ns.wires ∨ p.1 = n := by
  unfold PartialBinding.wire
  split
  · rename_i w hw
    exact ⟨h, .refl _, rfl, lookup_mem hw, fun p hp => .inl hp⟩
  · rename_i hw
    dsimp only
    have hnot : n ∉ ns.wires.map (·.1) := fun hm => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      obtain ⟨c, hc⟩ := lookup_isSome hp
      rw [hc] at hw; cases hw
    refine ⟨⟨⟨h.ok.fresh, h.ok.names⟩, h.keys, ?_, ?_⟩,
      ⟨fun _ hp => hp, fun _ hp => List.mem_append_left _ hp⟩, rfl,
      List.mem_append_right _ List.mem_cons_self, fun p hp => ?_⟩
    · simp only [List.map_append, List.map_cons, List.map_nil]
      exact List.nodup_append.2 ⟨h.wkeys, List.nodup_cons.2 ⟨List.not_mem_nil, .nil⟩,
        fun a ha b hb => by simp at hb; subst hb; exact fun he => hnot (he ▸ ha)⟩
    · simp only [List.map_append, List.map_cons, List.map_nil, List.length_append, List.length_cons,
        List.length_nil, h.wnames, wireNames, List.range_succ, List.map_append, List.map_cons, List.map_nil]
    · rcases List.mem_append.1 hp with hp | hp
      · exact .inl hp
      · simp at hp; exact .inr (by rw [hp])

end PartialBinding

section Out
variable {v : ServiceV T}

structure OutNames (b b' : PartialBinding) (K : List Key) : Prop where
  sub : b.Sub b'
  good : b'.Good
  newIds : ∀ p ∈ b'.ids, p ∈ b.ids ∨ Key.id p.1 ∈ K
  newWires : ∀ p ∈ b'.wires, p ∈ b.wires ∨ Key.wire p.1 ∈ K
  covers : ∀ k ∈ K, b'.Binds k

theorem OutNames.refl {b : PartialBinding} (h : b.Good) : OutNames b b [] :=
  ⟨.refl b, h, fun _ hp => .inl hp, fun _ hp => .inl hp, nofun⟩

theorem binds_mono {a b : PartialBinding} (h : a.Sub b) {k : Key} (hk : a.Binds k) : b.Binds k := by
  cases k with
  | id x => obtain ⟨s, hs⟩ := hk; exact ⟨s, h.ids _ hs⟩
  | wire n => obtain ⟨s, hs⟩ := hk; exact ⟨s, h.wires _ hs⟩

theorem OutNames.trans {a b c : PartialBinding} {K K' : List Key} (h : OutNames a b K) (h' : OutNames b c K') :
    OutNames a c (K ++ K') where
  sub := h.sub.trans h'.sub
  good := h'.good
  newIds p hp := by
    rcases h'.newIds p hp with hp | hp
    · rcases h.newIds p hp with hp | hp
      · exact .inl hp
      · exact .inr (List.mem_append_left _ hp)
    · exact .inr (List.mem_append_right _ hp)
  newWires p hp := by
    rcases h'.newWires p hp with hp | hp
    · rcases h.newWires p hp with hp | hp
      · exact .inl hp
      · exact .inr (List.mem_append_left _ hp)
    · exact .inr (List.mem_append_right _ hp)
  covers k hk := by
    rcases List.mem_append.1 hk with hk | hk
    · exact binds_mono h'.sub (h.covers k hk)
    · exact h'.covers k hk

theorem OutNames.congr {a b : PartialBinding} {K K' : List Key} (h : OutNames a b K) (hk : ∀ k, k ∈ K ↔ k ∈ K') :
    OutNames a b K' :=
  ⟨h.sub, h.good, fun p hp => (h.newIds p hp).imp_right (hk _).1, fun p hp => (h.newWires p hp).imp_right (hk _).1,
    fun k hm => h.covers k ((hk k).2 hm)⟩

def PartialBinding.Fits (b : PartialBinding) (β : Key → Name) : Prop :=
  (∀ p ∈ b.ids, β (.id p.1) = .id p.2) ∧ ∀ p ∈ b.wires, β (.wire p.1) = .wire p.2

theorem PartialBinding.Fits.of_sub {a b : PartialBinding} {β : Key → Name} (h : a.Sub b) (hb : b.Fits β) : a.Fits β :=
  ⟨fun p hp => hb.1 p (h.ids p hp), fun p hp => hb.2 p (h.wires p hp)⟩

theorem PartialBinding.Good.fits {b : PartialBinding} (h : b.Good) (β : Binding) : b.Fits (b.name β) :=
  ⟨fun _ hp => PartialBinding.name_id h.one hp, fun _ hp => PartialBinding.name_wire h.one hp⟩

theorem enc_value {ns : PartialBinding} (hg : ns.Good) {t : Ty} (he : t.encodes T = true) {x x' : t.den0 T} (hs : Ty.Same t x x') :
    ∃ te' tl, valTree t x' = some te' ∧ wireTree (T := T) t (ns.enc he x).2 = some tl ∧
      (∀ β, (ns.enc he x).1.Fits β → Tree.Same (te'.map β) tl) ∧ OutNames ns (ns.enc he x).1 te'.leaves ∧
      ∀ a b, IdV.fresh a b ∈ idsOf t x → Key.id (.fresh a b) ∈ te'.leaves := by
  have hw := (PartialBinding.enc_wire ns he x).2
  obtain ⟨g1, s1, w1⟩ := PartialBinding.bind_good (idsOf t x) hg
  have fit : ∀ β, (ns.bind (idsOf t x)).Fits β → ∀ i s, (ns.bind (idsOf t x)).idName i = some s →
      β (.id i) = .id s := fun β hβ i s h => hβ.1 (i, s) (lookup_mem h)
  obtain ⟨te, tl, h1, h2, -⟩ := enc_tree _ _ (fit _ (g1.fits default)) t x _ hw
  obtain ⟨te', h1', hte⟩ := valTree_same t x x' hs te h1
  have hperm : te'.leaves.Perm (freshKeys (idsOf t x)) :=
    (Tree.Same.leaves hte).symm.trans (valTree_leaves t x te h1)
  have hmem : ∀ a b, IdV.fresh a b ∈ idsOf t x → Key.id (.fresh a b) ∈ te'.leaves := fun a b hi =>
    hperm.symm.mem_iff.1 (List.mem_filterMap.2 ⟨_, hi, rfl⟩)
  refine ⟨te', tl, h1', h2, fun β hβ => ?_, ⟨s1, g1, fun p hp => ?_, fun p hp => .inl (w1 ▸ hp), fun k hk => ?_⟩,
    hmem⟩
  · obtain ⟨te2, tl2, h3, h4, h5⟩ := enc_tree _ _ (fit β hβ) t x _ hw
    rw [h1] at h3; cases h3
    rw [h2] at h4; cases h4
    exact (Tree.Same.map β hte).symm.trans h5
  · rcases PartialBinding.bind_mem _ ns p hp with hp | ⟨hm, -, a, b, he⟩
    · exact .inl hp
    · exact .inr (by rw [he]; exact hmem a b (he ▸ hm))
  · obtain ⟨i, hi, hk⟩ := List.mem_filterMap.1 (hperm.mem_iff.1 hk)
    rcases i with ⟨a, b⟩ | _
    · cases hk
      obtain ⟨n, hn⟩ := PartialBinding.bind_names a b hi
      exact ⟨n, hn⟩
    · cases hk

end Out

section OutLines
variable {v : ServiceV T}

theorem wireVal_rel_inv {R : ValRen} {t : Ty} {x : t.den0 T} {w : WireVal T} (h : WireVal.Rel R ⟨t, x⟩ w) :
    ∃ y, w = ⟨t, y⟩ ∧ Ty.rel0 R t x y := by
  cases h with
  | mk h => exact ⟨_, rfl, h⟩

theorem eventLine_reads {ns : PartialBinding} (hg : ns.Good) {he : v.event.encodes T = true} {h0 : True}
    {ev ev' : v.event.den0 T} (hs : Ty.Same v.event ev ev') {ns1 : PartialBinding} {l : Line}
    (hw : eventLine v he ns ev h0 = (ns1, l)) :
    OutNames ns ns1 (Expect.keys v (.applied ev')) ∧ (∀ β, ns1.Fits β → TreeW v β (.applied ev') l) ∧
      l.isIn = false ∧ ∀ k ∈ freshKeys (idsOf v.event ev), k ∈ Expect.keys v (.applied ev') := by
  simp only [eventLine, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  obtain ⟨te', tl, h1, h2, h3, h4, h5⟩ := enc_value hg he hs
  have hb : Expect.body v (.applied ev') = some [te'] := by simp [Expect.body, h1]
  refine ⟨h4.congr fun k => by simp [keys_of hb, Tree.leavess], fun β hβ => treeW_of (bl := [tl]) hb rfl ?_ ⟨h3 β hβ, trivial⟩, rfl,
    fun k hk => ?_⟩
  · simp [Line.body, Expect.ty, h2]
  · obtain ⟨a, b, rfl, hi⟩ := mem_freshKeys hk
    simpa [keys_of hb, Tree.leavess] using h5 a b hi

theorem sentLine_reads {ns : PartialBinding} (hg : ns.Good) {o o' : OutLine T} (ho : OutLine.Rel Renaming.refl o o')
    {he : o.payload.1.encodes T = true} {ns1 : PartialBinding} {l : Line} (hw : sentLine ns o he = (ns1, l)) :
    OutNames ns ns1 (Expect.keys v (.sent o'.id o'.external o'.name o'.payload)) ∧
      (∀ β, ns1.Fits β → TreeW v β (.sent o'.id o'.external o'.name o'.payload) l) ∧ l.isIn = false ∧
      ∀ k ∈ Key.wire o.id :: freshKeys (idsOf o.payload.1 o.payload.2),
        k ∈ Expect.keys v (.sent o'.id o'.external o'.name o'.payload) := by
  obtain ⟨oid, oext, oname, ⟨ty, x⟩⟩ := o
  obtain ⟨oid', oext', oname', w'⟩ := o'
  obtain ⟨hid, hext, hname, hin⟩ := ho
  have hid : oid = oid' := hid
  simp only at hid hext hname hin
  subst hid hext hname
  obtain ⟨x', rfl, hs⟩ := wireVal_rel_inv hin
  have hwg := PartialBinding.wire_good hg oid
  rcases hq : ns.wire oid with ⟨nsw, wn⟩
  rw [hq] at hwg
  obtain ⟨g1, s1, i1, hm1, n1⟩ := hwg
  simp only [sentLine, hq, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  obtain ⟨te', tl, h1, h2, h3, h4, h5⟩ := enc_value g1 he hs
  have hb : Expect.body v (.sent oid oext oname ⟨ty, x'⟩) = some [.leaf (.wire oid), te'] := by
    simp [Expect.body, h1]
  have hwire : OutNames ns nsw [.wire oid] :=
    ⟨s1, g1, fun p hp => .inl (i1 ▸ hp), fun p hp => (n1 p hp).imp_right fun e => by simp [e],
      fun k hk => by simp at hk; subst hk; exact ⟨wn, hm1⟩⟩
  have hk5 : ∀ k ∈ Key.wire oid :: freshKeys (idsOf ty x),
      k ∈ Expect.keys v (.sent oid oext oname ⟨ty, x'⟩) := fun k hk => by
    rcases List.mem_cons.1 hk with rfl | hk
    · simp [keys_of hb, Tree.leavess, Tree.leaves]
    · obtain ⟨a, b, rfl, hi⟩ := mem_freshKeys hk
      simp [keys_of hb, Tree.leavess, Tree.leaves, h5 a b hi]
  refine ⟨(hwire.trans h4).congr fun k => by simp [keys_of hb, Tree.leavess, Tree.leaves], fun β hβ => ?_, rfl, hk5⟩
  refine treeW_of (bl := [.leaf (.wire wn), tl]) hb rfl (by simp [Line.body, Expect.ty, h2]) ⟨?_, h3 β hβ, trivial⟩
  show Tree.Same (.leaf (β (.wire oid))) (.leaf (.wire wn))
  rw [hβ.2 (oid, wn) (h4.sub.wires _ hm1)]
  rfl

def outcomeIds : Outcome T → List IdV
  | .halted (.resolved ⟨t, x⟩) | .halted (.rejected ⟨t, x⟩) => idsOf t x
  | .accepted | .halted (.invalid _) | .halted (.notEnabled _) | .halted (.fault _) => []

theorem responseLine_reads {ns : PartialBinding} (hg : ns.Good) {to : String} {o o' : Outcome T}
    (ho : Outcome.Same o o') {hwr : o.Writes} {ns1 : PartialBinding} {l : Line}
    (hw : responseLine ns to o hwr = (ns1, l)) :
    OutNames ns ns1 (Expect.keys v (.responded to o')) ∧
      (∀ β, ns1.Fits β → TreeW v β (.responded to o') l) ∧ l.isIn = false ∧
      ∀ k ∈ freshKeys (outcomeIds o), k ∈ Expect.keys v (.responded to o') := by
  match o, o', ho with
  | .accepted, .accepted, _ =>
    simp only [responseLine, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hb : Expect.body v (.responded to .accepted) = some [] := rfl
    exact ⟨(OutNames.refl hg).congr fun k => by simp [keys_of hb, Tree.leavess],
      fun β _ => treeW_of hb rfl rfl trivial, rfl, by simp [outcomeIds, freshKeys]⟩
  | .halted (.invalid w), .halted (.invalid w'), ho =>
    have ho : w = w' := ho
    subst ho
    simp only [responseLine, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    cases w with
    | callers =>
      have hb : Expect.body v (.responded to (.halted (.invalid .callers))) = some [.atom (.atom "callers")] := rfl
      refine ⟨(OutNames.refl hg).congr fun k => ?_,
        fun β _ => treeW_of hb rfl rfl ⟨by simp [Tree.Same, Tree.map, Tree.erl], trivial⟩, rfl, by simp [outcomeIds, freshKeys]⟩
      rw [keys_of hb]
      simp [Tree.leavess, Tree.leaves]
    | rules rs =>
      have hb : Expect.body v (.responded to (.halted (.invalid (.rules rs)))) =
          some [.atom (.atom "rules"), .bag (rs.map (.atom ∘ .bin))] := rfl
      have hm : rs.map (Tree.atom (α := Key) ∘ ErlangTerm.bin) = (rs.map ErlangTerm.bin).map Tree.atom := by simp
      refine ⟨(OutNames.refl hg).congr fun k => ?_,
        fun β _ => treeW_of hb rfl rfl ⟨by simp [Tree.Same, Tree.map, Tree.erl], ?_, trivial⟩, rfl, by simp [outcomeIds, freshKeys]⟩
      · rw [keys_of hb]
        simp only [Tree.leavess, Tree.leaves, hm, leavess_atoms]
        simp
      · have e : (Tree.bag (rs.map (Tree.atom (α := Key) ∘ ErlangTerm.bin))).map β = .bag (rs.map (Tree.atom ∘ ErlangTerm.bin)) := by
          rw [hm]
          simp only [Tree.map, Tree.maps_eq, List.map_map]
          rfl
        rw [e]
        rfl
  | .halted (.resolved ⟨ty, x⟩), .halted (.resolved w'), ho =>
    obtain ⟨x', rfl, hs⟩ := wireVal_rel_inv ho
    simp only [responseLine, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    obtain ⟨te', tl, h1, h2, h3, h4, h5⟩ := enc_value hg (hwr.resolved _ rfl) hs
    have hb : Expect.body v (.responded to (.halted (.resolved ⟨ty, x'⟩))) = some [te'] := by simp [Expect.body, h1]
    refine ⟨h4.congr fun k => by simp [keys_of hb, Tree.leavess],
      fun β hβ => treeW_of (bl := [tl]) hb rfl (by simp [Line.body, Expect.ty, h2]) ⟨h3 β hβ, trivial⟩, rfl,
      fun k hk => ?_⟩
    obtain ⟨a, b, rfl, hi⟩ := mem_freshKeys hk
    simpa [keys_of hb, Tree.leavess] using h5 a b hi
  | .halted (.rejected ⟨ty, x⟩), .halted (.rejected w'), ho =>
    obtain ⟨x', rfl, hs⟩ := wireVal_rel_inv ho
    simp only [responseLine, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    obtain ⟨te', tl, h1, h2, h3, h4, h5⟩ := enc_value hg (hwr.rejected _ rfl) hs
    have hb : Expect.body v (.responded to (.halted (.rejected ⟨ty, x'⟩))) = some [te'] := by simp [Expect.body, h1]
    refine ⟨h4.congr fun k => by simp [keys_of hb, Tree.leavess],
      fun β hβ => treeW_of (bl := [tl]) hb rfl (by simp [Line.body, Expect.ty, h2]) ⟨h3 β hβ, trivial⟩, rfl,
      fun k hk => ?_⟩
    obtain ⟨a, b, rfl, hi⟩ := mem_freshKeys hk
    simpa [keys_of hb, Tree.leavess] using h5 a b hi
  | .halted (.fault _), .halted (.fault _), _ => nomatch hwr.taken

theorem writeAll_reads {α γ : Type} {p : α → Prop} {f : PartialBinding → (a : α) → p a → PartialBinding × Line} {E : γ → Expect v}
    {R : α → γ → Prop} {G : α → List Key}
    (hf : ∀ ns a c ns1 l (ha : p a), ns.Good → R a c → f ns a ha = (ns1, l) →
      OutNames ns ns1 (Expect.keys v (E c)) ∧ (∀ β, ns1.Fits β → TreeW v β (E c) l) ∧ l.isIn = false ∧
        ∀ k ∈ G a, k ∈ Expect.keys v (E c)) :
    {as : List α} → {cs : List γ} → Forall2 R as cs → {ns ns' : PartialBinding} → ns.Good → {hp : ∀ a ∈ as, p a} →
      {ls : List Line} → writeAll f ns as hp = (ns', ls) →
      OutNames ns ns' ((cs.map E).flatMap (Expect.keys v)) ∧
        (∀ β, ns'.Fits β → Forall2 (TreeW v β) (cs.map E) ls) ∧ (∀ l ∈ ls, l.isIn = false) ∧
        ∀ a ∈ as, ∀ k ∈ G a, k ∈ (cs.map E).flatMap (Expect.keys v)
  | [], [], _, ns, ns', hg, _, ls, hw => by
    simp only [writeAll, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨OutNames.refl hg, fun _ _ => trivial, nofun, nofun⟩
  | a :: as, c :: cs, ⟨hr, hrs⟩, ns, ns', hg, hp, ls, hw => by
    simp only [writeAll] at hw
    revert hw
    generalize hq : f ns a (hp a List.mem_cons_self) = q
    obtain ⟨ns1, l⟩ := q
    · intro hw
      obtain ⟨o1, lw1, in1, g1⟩ := hf ns a c ns1 l _ hg hr hq
      dsimp only at hw
      rcases hq2 : writeAll f ns1 as (fun b hb => hp b (List.mem_cons_of_mem _ hb)) with ⟨ns2, ls2⟩
      rw [hq2] at hw
      simp only [Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      obtain ⟨o2, lw2, in2, g2⟩ := writeAll_reads hf hrs o1.good hq2
      refine ⟨by simpa using o1.trans o2, fun β hβ => ⟨lw1 β (hβ.of_sub o2.sub), lw2 β hβ⟩, fun l' hl' => ?_,
        fun b hb k hk => ?_⟩
      · rcases List.mem_cons.1 hl' with rfl | hl'
        · exact in1
        · exact in2 l' hl'
      · simp only [List.map_cons, List.flatMap_cons, List.mem_append]
        rcases List.mem_cons.1 hb with rfl | hb
        · exact .inl (g1 k hk)
        · exact .inr (g2 b hb k hk)
  | [], _ :: _, h, _, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _, _ => h.elim

end OutLines

section Finish
variable {v : ServiceV T}

theorem _root_.Tazuna.Ir.Input.Renaming.wraps {v : ServiceV T} {R : Renaming} {now now' : Int} {x x' : Input v}
    (h : Input.Renaming R now now' x x') :
    x.wraps = x'.wraps := by
  cases h <;> rfl

theorem outLines_reads {ns : PartialBinding} (hg : ns.Good) {x x' : Input v} (hx : x.wraps = x'.wraps)
    {responseTo : Option String} {r r' : Stepped v} (hrs : SteppedSame r r')
    (hans : responseTo = none → (∀ w, r.outcome ≠ .halted (.resolved w)) ∧ ∀ w, r.outcome ≠ .halted (.rejected w))
    {hwr : r.Writes responseTo} {ns' : PartialBinding} {outs : List Line} (hw : outLines v ns x responseTo r hwr = (ns', outs)) :
    OutNames ns ns' ((expects v x' responseTo r').flatMap (Expect.keys v)) ∧
      (∀ β, ns'.Fits β → Forall2 (TreeW v β) (expects v x' responseTo r') outs) ∧
      (∀ l ∈ outs, l.isIn = false) ∧
      (∀ k ∈ freshKeys (r.shownIds x), k ∈ (expects v x' responseTo r').flatMap (Expect.keys v)) ∧
      ∀ o ∈ r.out, Key.wire o.id ∈ (expects v x' responseTo r').flatMap (Expect.keys v) := by
  obtain ⟨hst, hout, hev0, hos⟩ := hrs
  have hev : Forall2 (Ty.Same v.event) (x.shownEvents r.events) (x'.shownEvents r'.events) := by
    unfold Input.shownEvents; rw [hx]; split
    · exact forall2_drop 1 hev0
    · exact hev0
  have hsh : ∀ i ∈ r.shownIds x, i ∈ outcomeIds r.outcome ∨ i ∈ (x.shownEvents r.events).flatMap (idsOf v.event) ∨
      i ∈ r.out.flatMap fun o => idsOf o.payload.1 o.payload.2 := fun i hi => by
    simp only [Stepped.shownIds, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact .inl (by revert hi; rcases r.outcome with _ | (_ | _ | _ | _ | _) <;> simp [outcomeIds])
    · exact .inr (.inl hi)
    · exact .inr (.inr hi)
  have rest : ∀ (ns1 : PartialBinding) (a : List Line) (Ea : List (Expect v)), ns1.Good →
      OutNames ns ns1 (Ea.flatMap (Expect.keys v)) →
      (∀ β, ns1.Fits β → Forall2 (TreeW v β) Ea a) → (∀ l ∈ a, l.isIn = false) →
      (∀ k ∈ freshKeys (outcomeIds r.outcome), k ∈ Ea.flatMap (Expect.keys v)) →
      ∀ {ns2 evs ns3 os},
      writeAll (eventLine v hwr.event) ns1 (x.shownEvents r.events) (fun _ _ => trivial) = (ns2, evs) →
      writeAll sentLine ns2 r.out hwr.out = (ns3, os) →
      OutNames ns ns3 ((Ea ++ (x'.shownEvents r'.events).map Expect.applied ++
          r'.out.map fun (o : OutLine T) => Expect.sent o.id o.external o.name o.payload).flatMap (Expect.keys v)) ∧
        (∀ β, ns3.Fits β → Forall2 (TreeW v β) (Ea ++ (x'.shownEvents r'.events).map Expect.applied ++
          r'.out.map fun (o : OutLine T) => Expect.sent o.id o.external o.name o.payload) (a ++ evs ++ os)) ∧
        (∀ l ∈ a ++ evs ++ os, l.isIn = false) ∧
        (∀ k ∈ freshKeys (r.shownIds x), k ∈ (Ea ++ (x'.shownEvents r'.events).map Expect.applied ++
          r'.out.map fun (o : OutLine T) => Expect.sent o.id o.external o.name o.payload).flatMap (Expect.keys v)) ∧
        ∀ o ∈ r.out, Key.wire o.id ∈ (Ea ++ (x'.shownEvents r'.events).map Expect.applied ++
          r'.out.map fun (o : OutLine T) => Expect.sent o.id o.external o.name o.payload).flatMap (Expect.keys v) := by
    intro ns1 a Ea g1 o1 lw1 in1 ga ns2 evs ns3 os he hs
    obtain ⟨o2, lw2, in2, g2⟩ := writeAll_reads (R := Ty.Same v.event) (E := Expect.applied)
      (G := fun ev => freshKeys (idsOf v.event ev))
      (fun ns a c ns1 l _ hg hr hw => by
        exact eventLine_reads hg hr hw)
      hev g1 he
    obtain ⟨o3, lw3, in3, g3⟩ := writeAll_reads (v := v) (R := OutLine.Rel Renaming.refl)
      (E := fun (o : OutLine T) => Expect.sent o.id o.external o.name o.payload)
      (G := fun (o : OutLine T) => Key.wire o.id :: freshKeys (idsOf o.payload.1 o.payload.2))
      (fun ns a c ns1 l _ hg hr hw => by
        exact sentLine_reads (v := v) hg hr hw)
      hos o2.good hs
    have hK : ∀ k, (k ∈ Ea.flatMap (Expect.keys v) ∨
        k ∈ ((x'.shownEvents r'.events).map Expect.applied).flatMap (Expect.keys v) ∨
        k ∈ (r'.out.map fun (o : OutLine T) => Expect.sent o.id o.external o.name o.payload).flatMap
          (Expect.keys v)) →
        k ∈ (Ea ++ (x'.shownEvents r'.events).map Expect.applied ++ r'.out.map fun (o : OutLine T) =>
          Expect.sent o.id o.external o.name o.payload).flatMap (Expect.keys v) := fun k hk => by
      simp only [List.flatMap_append, List.mem_append]
      rcases hk with hk | hk | hk
      · exact .inl (.inl hk)
      · exact .inl (.inr hk)
      · exact .inr hk
    refine ⟨((o1.trans o2).trans o3).congr fun k => by simp [List.flatMap_append], fun β hβ => ?_, fun l hl => ?_,
      fun k hk => ?_, fun o ho => hK _ (.inr (.inr (g3 o ho _ List.mem_cons_self)))⟩
    · have h3 := lw3 β hβ
      have h2 := lw2 β (hβ.of_sub o3.sub)
      have h1 := lw1 β (hβ.of_sub (o2.sub.trans o3.sub))
      exact forall2_append (forall2_append h1 h2) h3
    · simp only [List.mem_append] at hl
      rcases hl with (hl | hl) | hl
      · exact in1 l hl
      · exact in2 l hl
      · exact in3 l hl
    · obtain ⟨a', b', rfl, hi⟩ := mem_freshKeys hk
      rcases hsh _ hi with hi | hi | hi
      · exact hK _ (.inl (ga _ (fresh_mem_freshKeys hi)))
      · obtain ⟨ev, hev', hi⟩ := List.mem_flatMap.1 hi
        exact hK _ (.inr (.inl (g2 ev hev' _ (fresh_mem_freshKeys hi))))
      · obtain ⟨o, ho, hi⟩ := List.mem_flatMap.1 hi
        exact hK _ (.inr (.inr (g3 o ho _ (List.mem_cons_of_mem _ (fresh_mem_freshKeys hi)))))
  unfold outLines at hw
  unfold expects
  cases responseTo with
  | none =>
    have hno : outcomeIds r.outcome = [] := by
      obtain ⟨h1, h2⟩ := hans rfl
      revert h1 h2; rcases r.outcome with _ | (_ | _ | _ | _ | _) <;> simp [outcomeIds]
    dsimp only at hw
    rcases he : writeAll (eventLine v hwr.event) ns (x.shownEvents r.events) (fun _ _ => trivial) with
      ⟨ns2, evs⟩
    rcases hs : writeAll sentLine ns2 r.out hwr.out with ⟨ns3, os⟩
    simp only [he, hs, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact rest ns [] [] hg (OutNames.refl hg) (fun _ _ => trivial) nofun (by simp [hno, freshKeys]) he hs
  | some to =>
    dsimp only at hw
    rcases ha : responseLine ns to r.outcome (hwr.response rfl) with ⟨ns1, l⟩
    rcases he : writeAll (eventLine v hwr.event) ns1 (x.shownEvents r.events) (fun _ _ => trivial) with
      ⟨ns2, evs⟩
    rcases hs : writeAll sentLine ns2 r.out hwr.out with ⟨ns3, os⟩
    simp only [ha, he, hs, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    obtain ⟨o1, lw1, in1, ga⟩ := responseLine_reads hg hout ha
    exact rest ns1 [l] [.responded to r'.outcome] o1.good (o1.congr fun k => by simp)
      (fun β hβ => ⟨lw1 β hβ, trivial⟩) (fun l' hl' => by simp at hl'; subst hl'; exact in1)
      (fun k hk => by simpa using ga _ hk) he hs

end Finish

section InLine
variable {v : ServiceV T}

theorem finish'_reads [Runnable v] {run : Recording v} (hg : run.names.Good) {input : Input v} {inLine : Line}
    {responseTo : Option String} {hwr : (step v run.state input).Writes responseTo} {w' : Recording v}
    (hw : run.finish' v input inLine responseTo hwr = w')
    {x' : Input v} (hx : input.wraps = x'.wraps) {r' : Stepped v} (hrs : SteppedSame (step v run.state input) r')
    (hans : responseTo = none → (∀ w, (step v run.state input).outcome ≠ .halted (.resolved w)) ∧
      ∀ w, (step v run.state input).outcome ≠ .halted (.rejected w)) :
    ∃ outs, w'.lines = run.lines ++ [inLine] ++ outs ∧ w'.state = (step v run.state input).state ∧
      w'.requests = run.requests ∧
      OutNames run.names w'.names ((expects v x' responseTo r').flatMap (Expect.keys v)) ∧
      (∀ β, w'.names.Fits β → Forall2 (TreeW v β) (expects v x' responseTo r') outs) ∧
      (∀ l ∈ outs, l.isIn = false) ∧
      (∀ k ∈ freshKeys ((step v run.state input).shownIds input),
        k ∈ (expects v x' responseTo r').flatMap (Expect.keys v)) ∧
      ∀ o ∈ (step v run.state input).out,
        Key.wire o.id ∈ (expects v x' responseTo r').flatMap (Expect.keys v) := by
  subst hw
  obtain ⟨o1, lw1, in1, g1, g2⟩ := outLines_reads hg hx hrs hans (hwr := hwr) rfl
  exact ⟨_, rfl, rfl, rfl, o1, lw1, in1, g1, g2⟩

theorem dec_same {t : Ty} (ho : t.ordered T = true) (hc : t.comparable T = true) {name : IdV → Option String}
    {lookup : String → Option IdV} (hid : ∀ a b s, name (.fresh a b) = some s → lookup s = some (.fresh a b))
    {x : t.den0 T} {w : Wire}
    (h : enc name t x = some w) : ∃ y, dec lookup t w = some y ∧ Ty.Same t x y := by
  obtain ⟨y, hy, he⟩ := dec_enc name lookup hid t ho x w h
  exact ⟨y, hy, Ty.same_of_deq hc ((Ty.erl_iff t ho x y).2 he.symm)⟩

theorem ids_iff {t : Ty} {name : IdV → Option String} {x x' : t.den0 T} {w : Wire} (h : enc name t x = some w)
    (hs : Ty.Same t x x') (a : Nat) (b : Str) : IdV.fresh a b ∈ idsOf t x ↔ IdV.fresh a b ∈ idsOf t x' := by
  let β : Binding := default
  let named : Binding := { β with ids := fun i => match name i with
    | some s => s
    | none => β.ids i }
  obtain ⟨te, -, h1, -, -⟩ := enc_tree name named.name (fun i s hs => by simp [named, Binding.name, hs]) t x w h
  obtain ⟨te', h1', hte⟩ := valTree_same t x x' hs te h1
  have hp := ((valTree_leaves t x te h1).symm.trans (Tree.Same.leaves hte)).trans (valTree_leaves t x' te' h1')
  have := hp.mem_iff (a := Key.id (.fresh a b))
  exact ⟨fun hi => by obtain ⟨_, _, he, hm⟩ := mem_freshKeys (this.1 (fresh_mem_freshKeys hi)); cases he; exact hm,
    fun hi => by obtain ⟨_, _, he, hm⟩ := mem_freshKeys (this.2 (fresh_mem_freshKeys hi)); cases he; exact hm⟩

theorem idOf_of_bind {ns : PartialBinding} (hg : ns.Good) {xs : List IdV}
    (hk : ∀ a b, IdV.fresh a b ∈ xs → ∃ n, (IdV.fresh a b, n) ∈ ns.ids) :
    ∀ n s, (n, s) ∈ (ns.bind xs).ids → ns.ids.keyOf s = some n := by
  intro n s hm
  rcases PartialBinding.bind_mem xs ns _ hm with hm | ⟨hx, hb, a, b, he⟩
  · exact hg.one.ids.keyOf_of_mem hm
  · simp only at he hx hb
    subst he
    obtain ⟨m, hm'⟩ := hk _ _ hx
    have : ns.ids.any (·.1 == IdV.fresh a b) = true := List.any_eq_true.2 ⟨_, hm', by simp⟩
    rw [hb] at this; cases this

theorem finIdx_eq {α : Type} {xs : List α} {p : α → Bool} {i : Fin xs.length} (hi : p (xs.get i) = true)
    (hu : ∀ j, p (xs.get j) = true → j = i) : finIdx xs p = some i := by
  unfold finIdx
  cases h : (List.finRange xs.length).find? fun i => p (xs.get i) with
  | none =>
    have := List.find?_eq_none.1 h i (List.mem_finRange i)
    exact absurd hi this
  | some j => exact congrArg some (hu j (by simpa using List.find?_some h))

theorem finIdx_none {α : Type} {xs : List α} {p : α → Bool} (h : ∀ j, p (xs.get j) = false) : finIdx xs p = none := by
  unfold finIdx
  exact List.find?_eq_none.2 fun j _ => by rw [h j]; simp

theorem wire_of_mem {b : PartialBinding} (hg : b.Good) {n : Nat} {s : String} (h : (n, s) ∈ b.wires) : b.wire n = (b, s) := by
  obtain ⟨c, hc⟩ := lookup_isSome h
  have : c = s := hg.one.wires.keys n c s (lookup_mem hc) h
  subst this
  simp [PartialBinding.wire, hc]

theorem nodup_get_inj {α β : Type} {f : α → β} {xs : List α} (h : (xs.map f).Nodup) {i j : Fin xs.length}
    (he : f (xs.get j) = f (xs.get i)) : j = i := by
  have := (List.Nodup.getElem_inj h (hi := by simp; exact j.2) (hj := by simp; exact i.2)).1 (by simpa using he)
  exact Fin.ext this

end InLine

section Response
variable {v : ServiceV T}

theorem wire_ordered {P : List (AnySite T)} (chk : Ir.Checked P v) {t : Ty}
    (ht : t ∈ v.wireTys) : t.ordered T = true ∧ t.comparable T = true := by
  have h := chk.wire
  simp only [ServiceIn.wireOk, List.all_eq_true, Bool.and_eq_true] at h
  exact ⟨(h t ht).1.2, (h t ht).2⟩

theorem inv_out [Runnable v] {P : List (AnySite T)} (chk : Ir.Checked P v) {s : State v} (hs : PendingInv P s) (x : Input v) :
    PendingInv P (step v s x).state ∧ OutReadable v (step v s x) := by
  have hc : ∀ t ∈ v.wireTys, t.comparable T = true := fun t ht => (wire_ordered chk ht).2
  refine ⟨step_inv chk.sites chk.reach s hs x, hc _ (List.mem_cons_of_mem _ List.mem_cons_self),
    fun w hw => hc _ ((step_outcome_tys s x).1 w hw), fun w hw => hc _ ((step_outcome_tys s x).2 w hw),
    fun o ho => ?_, fun o ho o' ho' hx hn => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := step_outsWait s x o ho
    exact hc _ (atShapes_tys ((step_inv chk.sites chk.reach s hs x).shaped p hp)).1
  · obtain ⟨p, hp, rfl⟩ := step_outsWait s x o ho
    obtain ⟨p', hp', rfl⟩ := step_outsWait s x o' ho'
    obtain ⟨d, hd, hdn, hdt⟩ := atShapes_declared ((step_inv chk.sites chk.reach s hs x).shaped p hp)
    obtain ⟨d', hd', hdn', hdt'⟩ := atShapes_declared ((step_inv chk.sites chk.reach s hs x).shaped p' hp')
    simp only [Pending.line] at hx hn ⊢
    have := congrArg (fun xd => xd.2.types) (nodup_map_inj chk.declaredOnce hd hd' (by simp [hx, hdn, hdn', hn]))
    simp only [hdt, hdt', List.cons.injEq] at this
    exact this.1

theorem idsOf_ok {o j : Ty} (x : o.den0 T) : idsOf (Ty.result o j) (.inl (x, ())) = idsOf o x := by
  refine (idsOf.eq_def (T := T) _ _).trans ?_
  show (Dens.mapMem [o] (x, ()) fun t _ z => idsOf t z).flatten = _; erw [Dens.mapMem_cons]; simp

theorem idsOf_error {o j : Ty} (x : j.den0 T) : idsOf (Ty.result o j) (.inr (.inl (x, ()))) = idsOf j x := by
  refine (idsOf.eq_def (T := T) _ _).trans ?_
  show (Dens.mapMem [j] (x, ()) fun t _ z => idsOf t z).flatten = _; erw [Dens.mapMem_cons]; simp

theorem responseWire_names (b : PartialBinding) (o : Ty) (he : o.encodes T = true) : (rj : Option Ty) →
    (hj : ∀ j, rj = some j → j.encodes T = true) → (x : (responseTy o rj).den0 T) →
    (b.responseWire o he rj hj x).1 = b.bind (idsOf (responseTy o rj) x)
  | some _, _, .inl (x, ()) => by
    simp only [PartialBinding.responseWire, PartialBinding.enc, responseTy]; exact congrArg b.bind (idsOf_ok x).symm
  | some _, _, .inr (.inl (x, ())) => by
    simp only [PartialBinding.responseWire, PartialBinding.enc, responseTy]; exact congrArg b.bind (idsOf_error x).symm
  | none, _, x => by simp [PartialBinding.responseWire, PartialBinding.enc, responseTy]

theorem responseWire_dec {ns : PartialBinding} {lookup : String → Option IdV} {o : Ty} (ho : o.ordered T = true)
    (hoc : o.comparable T = true) (he : o.encodes T = true) : (rj : Option Ty) →
    (∀ j, rj = some j → j.ordered T = true ∧ j.comparable T = true) → (hj : ∀ j, rj = some j → j.encodes T = true) →
    (x : (responseTy o rj).den0 T) →
    (∀ a b s, (ns.responseWire o he rj hj x).1.idName (.fresh a b) = some s → lookup s = some (.fresh a b)) →
    ∃ x', (∀ b : PartialBinding, b.ids.keyOf = lookup → decResponse b o rj (ns.responseWire o he rj hj x).2 = some x') ∧
      Ty.Same (responseTy o rj) x x' ∧
      ∀ a b, IdV.fresh a b ∈ idsOf (responseTy o rj) x ↔ IdV.fresh a b ∈ idsOf (responseTy o rj) x'
  | some j, hjo, hj, .inl (x, ()), hid => by
    have hw := (PartialBinding.enc_wire ns he x).2
    simp only [PartialBinding.responseWire] at hid ⊢
    obtain ⟨y, hy, hs⟩ := dec_same ho hoc hid hw
    refine ⟨.inl (y, ()), fun b hb => by simp only [decResponse, hb, hy]; rfl, Ty.relWith_adt.2 ⟨hs, trivial⟩,
      fun a' b' => ?_⟩
    show _ ∈ idsOf (Ty.result o j) (.inl (x, ())) ↔ _ ∈ idsOf (Ty.result o j) (.inl (y, ()))
    rw [idsOf_ok x, idsOf_ok y]
    exact ids_iff hw hs a' b'
  | some j, hjo, hj, .inr (.inl (x, ())), hid => by
    have hw := (PartialBinding.enc_wire ns (hj j rfl) x).2
    simp only [PartialBinding.responseWire] at hid ⊢
    obtain ⟨y, hy, hs⟩ := dec_same (hjo j rfl).1 (hjo j rfl).2 hid hw
    refine ⟨.inr (.inl (y, ())), fun b hb => by simp only [decResponse, hb, hy]; rfl, Ty.relWith_adt.2 ⟨hs, trivial⟩,
      fun a' b' => ?_⟩
    show _ ∈ idsOf (Ty.result o j) (.inr (.inl (x, ()))) ↔ _ ∈ idsOf (Ty.result o j) (.inr (.inl (y, ())))
    rw [idsOf_error x, idsOf_error y]
    exact ids_iff hw hs a' b'
  | none, _, _, x, hid => by
    have hw := (PartialBinding.enc_wire ns he x).2
    simp only [PartialBinding.responseWire] at hid ⊢
    obtain ⟨y, hy, hs⟩ := dec_same ho hoc hid hw
    exact ⟨y, fun b hb => by simp only [decResponse, hb, hy], hs, ids_iff hw hs⟩

theorem request_types {R : ValRen} {e : Ty} {a b : ExternalRequestV T e} (h : ExternalRequestV.Rel R a b) :
    b.result = a.result ∧ b.rejection = a.rejection := by
  cases h; exact ⟨rfl, rfl⟩

theorem noResponse [Runnable v] (s : State v) (x : Input v) (hc : ∀ i c y, x ≠ .command i c y) (hq : ∀ i c y, x ≠ .query i c y) :
    (∀ w, (step v s x).outcome ≠ .halted (.resolved w)) ∧ ∀ w, (step v s x).outcome ≠ .halted (.rejected w) := by
  cases x with
  | command i c y => exact absurd rfl (hc i c y)
  | query i c y => exact absurd rfl (hq i c y)
  | response to w =>
    obtain ⟨t, value⟩ := w
    refine step_cases (fun r hb => ?_) fun _ _ =>
      ⟨fun w h => absurd h (finish_responds).1, fun w h => absurd h (finish_responds).2⟩
    obtain ⟨rfl, -⟩ | ⟨p, e, rs, -, -, -, rfl⟩ := done_inv hb <;> exact ⟨nofun, nofun⟩
  | event i value => exact ⟨fun w h => absurd h (finish_responds).1, fun w h => absurd h (finish_responds).2⟩
  | clock | timer =>
    refine step_cases (fun r hb => ?_) fun _ _ =>
      ⟨fun w h => absurd h (finish_responds).1, fun w h => absurd h (finish_responds).2⟩
    obtain ⟨-, rfl⟩ | ⟨-, -, rfl⟩ := done_inv hb <;> exact ⟨nofun, nofun⟩

end Response

section InLineReads
variable {v : ServiceV T} {P : List (AnySite T)}

theorem enc_eq {b b1 : PartialBinding} {t : Ty} {he : t.encodes T = true} {x : t.den0 T} {c : Wire}
    (h : b.enc he x = (b1, c)) : b1 = b.bind (idsOf t x) ∧ enc b1.idName t x = some c := by
  have := PartialBinding.enc_wire b he x
  rw [h] at this
  exact this

theorem inLine_reads [Runnable v] (chk : Ir.Checked P v) {w : Recording v} {s : State v} (hg : w.names.Good)
    (hsame : StateSame w.state s) (hinv : PendingInv P w.state) (hpend : ∀ p ∈ w.state.pending, ∃ n, (p.id, n) ∈ w.names.wires)
    (x : Input v) (hk : ∀ a b, IdV.fresh a b ∈ x.ids → ∃ n, (IdV.fresh a b, n) ∈ w.names.ids)
    (hm : (step v w.state x).outcome ≠ .halted (.notEnabled .unmatched)) {inLine : Line} {ns : PartialBinding} {req : Nat}
    {responseTo : Option String} (hw : w.inLine chk hinv x hm = ⟨inLine, ns, req, responseTo⟩) :
    ∃ x', ns = w.names.bind (x.ids) ∧ inLine.isIn = true ∧
      readIn v s w.names inLine = .ok (x', responseTo) ∧ Input.Same w.state.now s.now x x' ∧
      (responseTo = none → (∀ w', (step v w.state x).outcome ≠ .halted (.resolved w')) ∧
        ∀ w', (step v w.state x).outcome ≠ .halted (.rejected w')) ∧
      ∀ a b, IdV.fresh a b ∈ x.ids ↔ IdV.fresh a b ∈ x'.ids := by
  have hid := idOf_of_bind hg hk
  have hnow : w.state.now = s.now := PartialBijection.point_eq hsame.2.2.2.1
  have hreq := (List.nodup_append.1 (List.nodup_append.1 chk.requests).1).1
  rw [List.nodup_append] at hreq
  have named : ∀ {ns : PartialBinding}, w.names.bind (x.ids) = ns → ∀ {ns' : PartialBinding}, ns'.Sub ns →
      ∀ a b s, ns'.idName (.fresh a b) = some s → w.names.ids.keyOf s = some (.fresh a b) := fun hn _ hs a b s h =>
    hid _ s (hn ▸ hs.ids _ (lookup_mem h))
  cases x with
  | command i caller payload =>
    unfold Recording.inLine Recording.inLine.request at hw
    rcases h1 : w.names.enc (wire_encodes chk caller_wire) caller with ⟨ns1, c⟩
    rcases h2 : ns1.enc (wire_encodes chk (command_wire i)) payload with ⟨ns2, iw⟩
    simp only [h1, h2, InLine.mk.injEq] at hw
    obtain ⟨rfl, rfl, -, rfl⟩ := hw
    obtain ⟨e1, hc⟩ := enc_eq h1
    obtain ⟨e2, hi⟩ := enc_eq h2
    have hn2 : w.names.bind (Input.ids (.command i caller payload)) = ns2 := by
      simp only [Input.ids, PartialBinding.bind_append, ← e1, e2]
    have hs12 : ns1.Sub ns2 := e2 ▸ (PartialBinding.bind_good (idsOf _ payload) (e1 ▸ (PartialBinding.bind_good _ hg).1)).2.1
    obtain ⟨caller', hdc, hsc⟩ := dec_same (wire_ordered chk caller_wire).1 (wire_ordered chk caller_wire).2
      (named hn2 hs12) hc
    obtain ⟨payload', hdi, hsi⟩ := dec_same (wire_ordered chk (command_wire i)).1
      (wire_ordered chk (command_wire i)).2 (named hn2 (.refl _)) hi
    have hfin : finIdx v.commands (·.name == (v.commands.get i).name) = some i :=
      finIdx_eq (by simp) fun j hj => nodup_get_inj hreq.1 (by simpa using hj)
    refine ⟨.command i caller' payload', hn2.symm, rfl, ?_, .command i hsc hsi, nofun, fun a' b' => ?_⟩
    · simp only [List.get_eq_getElem] at hfin hdi
      simp [readIn, hdc, hfin, hdi]; rfl
    · simp only [Input.ids, List.mem_append]
      rw [ids_iff hc hsc a' b', ids_iff hi hsi a' b']
  | query i caller payload =>
    unfold Recording.inLine Recording.inLine.request at hw
    rcases h1 : w.names.enc (wire_encodes chk caller_wire) caller with ⟨ns1, c⟩
    rcases h2 : ns1.enc (wire_encodes chk (query_wire i)) payload with ⟨ns2, iw⟩
    simp only [h1, h2, InLine.mk.injEq] at hw
    obtain ⟨rfl, rfl, -, rfl⟩ := hw
    obtain ⟨e1, hc⟩ := enc_eq h1
    obtain ⟨e2, hi⟩ := enc_eq h2
    have hn2 : w.names.bind (Input.ids (.query i caller payload)) = ns2 := by
      simp only [Input.ids, PartialBinding.bind_append, ← e1, e2]
    have hs12 : ns1.Sub ns2 := e2 ▸ (PartialBinding.bind_good (idsOf _ payload) (e1 ▸ (PartialBinding.bind_good _ hg).1)).2.1
    obtain ⟨caller', hdc, hsc⟩ := dec_same (wire_ordered chk caller_wire).1 (wire_ordered chk caller_wire).2
      (named hn2 hs12) hc
    obtain ⟨payload', hdi, hsi⟩ := dec_same (wire_ordered chk (query_wire i)).1
      (wire_ordered chk (query_wire i)).2 (named hn2 (.refl _)) hi
    have hfin : finIdx v.queries (·.name == (v.queries.get i).name) = some i :=
      finIdx_eq (by simp) fun j hj => nodup_get_inj hreq.2.1 (by simpa using hj)
    have hnc : finIdx v.commands (·.name == (v.queries.get i).name) = none := finIdx_none fun j => by
      have := hreq.2.2 _ (List.mem_map_of_mem (List.get_mem v.commands j)) _
        (List.mem_map_of_mem (List.get_mem v.queries i))
      simpa using this
    refine ⟨.query i caller' payload', hn2.symm, rfl, ?_, .query i hsc hsi, nofun, fun a' b' => ?_⟩
    · simp only [List.get_eq_getElem] at hfin hdi hnc
      simp [readIn, hdc, hfin, hnc, hdi]; rfl
    · simp only [Input.ids, List.mem_append]
      rw [ids_iff hc hsc a' b', ids_iff hi hsi a' b']
  | response to wv =>
    obtain ⟨ty, value⟩ := wv
    simp only [Recording.inLine] at hw
    split at hw
    · rename_i hp
      exact (hm (by rw [step_unmatched fun p h => by rw [hp] at h; cases h])).elim
    rename_i p hp
    split at hw
    · rename_i hty
      exact (hm (by rw [step_unmatched fun p' h => by rw [hp] at h; cases h; exact hty])).elim
    rename_i h hty
    subst h
    have hpm := List.mem_of_find?_eq_some hp
    have hpid : p.id = to := by simpa using List.find?_some hp
    obtain ⟨wn, hwn⟩ := hpend p hpm
    rw [wire_of_mem hg hwn] at hw
    simp only at hw
    obtain ⟨-, hso, hsj⟩ := atShapes_tys (hinv.shaped p hpm)
    rcases ha : w.names.responseWire p.request.result (wire_encodes chk hso) p.request.rejection
      (fun j hj => wire_encodes chk (hsj j hj)) value with ⟨ns1, a⟩
    simp only [ha, InLine.mk.injEq] at hw
    obtain ⟨rfl, rfl, -, rfl⟩ := hw
    have hn1 : w.names.bind (Input.ids (Input.response (v := v) to ⟨_, value⟩)) = ns1 := by
      have := responseWire_names w.names p.request.result (wire_encodes chk hso) p.request.rejection
        (fun j hj => wire_encodes chk (hsj j hj)) value
      rw [ha] at this
      simp only [Input.ids]
      exact this.symm
    obtain ⟨x', hdec, hsx, hids⟩ := responseWire_dec (ns := w.names) (lookup := w.names.ids.keyOf)
      (wire_ordered chk hso).1 (wire_ordered chk hso).2 (wire_encodes chk hso) p.request.rejection
      (fun j hj => wire_ordered chk (hsj j hj)) (fun j hj => wire_encodes chk (hsj j hj)) value
      (by rw [ha]; exact named hn1 (.refl _))
    rw [ha] at hdec
    have hf := forall2_find? (p := (·.id == to)) (q := (·.id == to)) (fun a b h => by
      have : a.id = b.id := h.1
      rw [this]) hsame.2.2.1
    rw [hp] at hf
    revert hf
    generalize hq : s.pending.find? (·.id == to) = q
    intro hf
    cases hf with
    | some hr =>
      rename_i p'
      obtain ⟨hout, hrej⟩ := request_types hr.2.2.2
      obtain ⟨pid', psnd', pext', ⟨n', i', o', rj', val', hold', onA'⟩⟩ := p'
      simp only at hout hrej
      subst hout hrej
      refine ⟨.response to ⟨_, x'⟩, hn1.symm, rfl,
        ?_, .response rfl (.mk hsx), fun _ => noResponse w.state _ (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h),
        fun a' b' => hids a' b'⟩
      have hwire : w.names.wires.keyOf wn = some to := hpid ▸ hg.one.wires.keyOf_of_mem hwn
      simp [readIn, hwire, hq, hdec _ rfl]
  | event i value =>
    unfold Recording.inLine at hw
    rcases h1 : w.names.enc (wire_encodes chk (subscribe_wire i)) value with ⟨ns1, ew⟩
    simp only [h1, InLine.mk.injEq] at hw
    obtain ⟨rfl, rfl, -, rfl⟩ := hw
    obtain ⟨e1, he⟩ := enc_eq h1
    have hn1 : w.names.bind (Input.ids (.event i value)) = ns1 := by simp only [Input.ids, e1]
    obtain ⟨value', hde, hse⟩ := dec_same (wire_ordered chk (subscribe_wire i)).1
      (wire_ordered chk (subscribe_wire i)).2 (named hn1 (.refl _)) he
    have hfin : finIdx v.subscriptions (fun sub => v.eventName sub == v.eventName (v.subscriptions.get i)) = some i :=
      finIdx_eq (by simp) fun j hj => nodup_get_inj (f := v.eventName) chk.subscriptions (by simpa using hj)
    refine ⟨.event i value', hn1.symm, rfl, ?_, .event i hse,
      fun _ => noResponse w.state _ (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h), fun a' b' => ?_⟩
    · simp only [List.get_eq_getElem, ServiceV.eventName] at hfin hde
      simp [readIn, ServiceV.eventName, hfin, hde]
    · simp only [Input.ids]
      exact ids_iff he hse a' b'
  | clock n =>
    simp only [Recording.inLine, InLine.mk.injEq] at hw
    obtain ⟨rfl, rfl, -, rfl⟩ := hw
    exact ⟨.clock n, by simp [Input.ids, PartialBinding.bind], rfl, rfl,
      .clock (PartialBijection.point_of_eq (by rw [hnow])),
      fun _ => noResponse w.state _ (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h), fun _ _ => Iff.rfl⟩
  | timer tm =>
    obtain ⟨j, key⟩ := tm
    · unfold Recording.inLine at hw
      rcases h1 : w.names.enc (wire_encodes chk (key_wire j)) key with ⟨ns1, kw⟩
      simp only [h1, InLine.mk.injEq] at hw
      obtain ⟨rfl, rfl, -, rfl⟩ := hw
      obtain ⟨e1, he⟩ := enc_eq h1
      have hn1 : w.names.bind (Input.ids (.timer ⟨j, key⟩)) = ns1 := by simp only [Input.ids, e1]
      obtain ⟨key', hde, hse⟩ := dec_same (wire_ordered chk (key_wire j)).1
        (wire_ordered chk (key_wire j)).2 (named hn1 (.refl _)) he
      have hfin : finIdx v.machines (·.name == (v.machines.get j).name) = some j :=
        finIdx_eq (by simp) fun i hi => nodup_get_inj chk.machineNames (by simpa using hi)
      refine ⟨.timer ⟨j, key'⟩, hn1.symm, rfl, ?_, .timer (.some j hse),
        fun _ => noResponse w.state _ (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h), fun a' b' => ?_⟩
      · simp only [List.get_eq_getElem] at hfin hde
        simp [readIn, hfin, hde]
      · simp only [Input.ids]
        exact ids_iff he hse a' b'

end InLineReads

section Sim
variable {v : ServiceV T} {P : List (AnySite T)}

structure Sim (P : List (AnySite T)) (w : Recording v) (s : State v) (seen : List IdV) : Prop where
  good : w.names.Good
  same : StateSame w.state s
  inv : PendingInv P w.state
  pend : ∀ p ∈ w.state.pending, ∃ n, (p.id, n) ∈ w.names.wires
  seen : ∀ a b, IdV.fresh a b ∈ seen → ∃ n, (IdV.fresh a b, n) ∈ w.names.ids
  vinv : PendingInv P s

theorem input_reads [Runnable v] (chk : Ir.Checked P v) (ho : Ordered v) {w : Recording v} {s : State v}
    {seen : List IdV} (hsim : Sim P w s seen) (x : Input v) (hnf : (step v w.state x).outcome.taken = true)
    (hknown : ∀ i ∈ x.ids, i.Known seen) {w' : Recording v} (hw : w.input chk hsim.inv x hnf = w') :
    ∃ inLine outs r' es, w'.lines = w.lines ++ inLine :: outs ∧ inLine.isIn = true ∧
      (∀ l ∈ outs, l.isIn = false) ∧ (∀ n, stepIn v s w.names n inLine = .ok (r', es)) ∧
      Grows w.names (es.flatMap (Expect.keys v)) w'.names ∧
      (∀ β, Forall2 (TreeW v (w'.names.name β)) es outs) ∧ w'.state = (step v w.state x).state ∧
      Sim P w' r'.state (seen ++ (step v w.state x).shownIds x) := by
  have hk : ∀ a b, IdV.fresh a b ∈ x.ids → ∃ n, (IdV.fresh a b, n) ∈ w.names.ids := fun a b hi =>
    hsim.seen a b (by simpa [IdV.Known] using hknown _ hi)
  have hm : (step v w.state x).outcome ≠ .halted (.notEnabled .unmatched) := fun h => by rw [h] at hnf; cases hnf
  have hw' : ({ w with names := (w.inLine chk hsim.inv x hm).names, requests := (w.inLine chk hsim.inv x hm).requests } :
      Recording v).finish' v x (w.inLine chk hsim.inv x hm).line (w.inLine chk hsim.inv x hm).responseTo
      (step_writes chk hsim.inv x _ fun _ => hnf) = w' := hw
  clear hw
  generalize hil : w.inLine chk hsim.inv x hm = i at hw'
  obtain ⟨inLine, ns1, req1, responseTo⟩ := i
  obtain ⟨x', hna0, hin, hread, hsame, hans, -⟩ := inLine_reads chk hsim.good hsim.same hsim.inv hsim.pend x hk hm hil
  let run1 : Recording v := { w with names := ns1, requests := req1 }
  obtain ⟨_, hfin⟩ : ∃ hwr, run1.finish' v x inLine responseTo hwr = w' := ⟨_, hw'⟩
  clear hw'
  have hst : run1.state = w.state := rfl
  have hli : run1.lines = w.lines := rfl
  have hna : run1.names = w.names.bind (x.ids) := hna0
  have hrs := step_same ho hsim.same hsame
  obtain ⟨g1, s1, ww1⟩ := PartialBinding.bind_good (x.ids) hsim.good
  rw [← hna] at g1 s1 ww1
  obtain ⟨outs, hlines, hstate, -, on, lw, hout, hshown, hwires⟩ :=
    finish'_reads g1 hfin (Input.Renaming.wraps hsame) (hst ▸ hrs) (hst ▸ hans)
  have hnf' : (step v s x').outcome.taken = true := by
    have h := hrs.2.1
    revert h hnf
    rcases (step v w.state x).outcome with _ | (_ | _ | _ | _ | _) <;>
      rcases (step v s x').outcome with _ | (_ | _ | _ | _ | _) <;> intro hn h <;>
      first | rfl | exact h.elim | cases hn
  have hstep : ∀ n, stepIn v s w.names n inLine = .ok (step v s x', expects v x' responseTo (step v s x')) :=
    fun n => by
      unfold stepIn
      rw [hread]
      dsimp only
      split
      · rename_i f hf; rw [hf] at hnf'; cases hnf'
      · rename_i w hw; rw [hw] at hnf'; cases hnf'
      · rfl
  have hst' : (step v run1.state x) = step v w.state x := by rw [hst]
  refine ⟨inLine, outs, step v s x', expects v x' responseTo (step v s x'), by simp [hlines, hli], hin, hout,
    hstep, ⟨⟨?_, ?_, fun x hx => on.covers _ (Key.mem_ids.1 hx), on.good.one.ids⟩,
      ⟨?_, ?_, fun n hn => on.covers _ (Key.mem_wires.1 hn), on.good.one.wires⟩⟩, fun β => lw _ (on.good.fits β), by rw [hstate, hst'],
    ⟨on.good, ?_, ?_, ?_, ?_, step_inv chk.sites chk.reach s hsim.vinv x'⟩⟩
  · intro p hp
    exact on.sub.ids _ (s1.ids _ hp)
  · intro p hp
    rcases on.newIds p hp with hp | hp
    · rw [hna] at hp
      rcases PartialBinding.bind_mem _ _ p hp with hp | ⟨hx, hb, a, b, he⟩
      · exact .inl hp
      · obtain ⟨i, n⟩ := p
        simp only at he hx hb
        subst he
        obtain ⟨m, hm⟩ := hk _ _ hx
        have : w.names.ids.any (·.1 == IdV.fresh a b) = true := List.any_eq_true.2 ⟨_, hm, by simp⟩
        rw [hb] at this; cases this
    · exact .inr (Key.mem_ids.2 hp)
  · intro p hp
    exact on.sub.wires _ (s1.wires _ hp)
  · intro p hp
    rcases on.newWires p hp with hp | hp
    · exact .inl (show p ∈ w.names.wires by rw [← ww1]; exact hp)
    · exact .inr (Key.mem_wires.2 hp)
  · rw [hstate, hst']; exact hrs.1
  · rw [hstate, hst']; exact step_inv chk.sites chk.reach w.state hsim.inv x
  · intro p hp
    rw [hstate, hst'] at hp
    obtain ⟨base, ps, hsub, hpend, hout'⟩ := step_sent w.state x
    rw [hpend] at hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨n, hn⟩ := hsim.pend p (hsub.subset hp)
      exact ⟨n, on.sub.wires _ (s1.wires _ hn)⟩
    · have hl : p.line ∈ (step v run1.state x).out := by rw [hst', hout']; exact List.mem_map_of_mem hp
      exact on.covers _ (hwires _ hl)
  · intro a b hi
    rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨n, hn⟩ := hsim.seen a b hi
      exact ⟨n, on.sub.ids _ (s1.ids _ hn)⟩
    · exact on.covers _ (hshown _ (fresh_mem_freshKeys (hst' ▸ hi)))

end Sim

section Recording
variable {v : ServiceV T} {P : List (AnySite T)}

def knownRun [Runnable v] : List IdV → State v → List (Input v) → Bool
  | _, _, [] => true
  | seen, s, x :: xs => (x.ids).all (fun
      | .named _ => true
      | i => seen.contains i) && knownRun (seen ++ (step v s x).shownIds x) (step v s x).state xs

theorem numberFrom_append (m : Nat) (A B : List Line) :
    numberFrom m (A ++ B) = numberFrom m A ++ numberFrom (m + A.length) B := by
  simp [numberFrom, List.zipIdx_append]

theorem window_of {outs : List Line} (hout : ∀ l ∈ outs, l.isIn = false) {rest : List (Nat × Line)}
    (hr : ∀ p ∈ rest.head?, p.2.isIn = true) (m : Nat) :
    window (numberFrom m outs ++ rest) = outs ∧ afterWindow (numberFrom m outs ++ rest) = rest := by
  have hA : ∀ p ∈ numberFrom m outs, (!p.2.isIn) = true := fun p hp => by
    simp only [numberFrom, List.mem_map] at hp
    obtain ⟨⟨l, j⟩, hl, rfl⟩ := hp
    have : l ∈ outs := by
      rw [← List.zipIdx_map_fst m outs]; exact List.mem_map_of_mem (f := Prod.fst) hl
    simp [hout l this]
  have hB : ∀ p ∈ rest.head?, (!p.2.isIn) = false := fun p hp => by simp [hr p hp]
  have tw : (numberFrom m outs ++ rest).takeWhile (!·.2.isIn) = numberFrom m outs := by
    rw [List.takeWhile_append_of_pos hA]
    cases rest with
    | nil => simp
    | cons q qs => simp [hB q rfl]
  have dw : (numberFrom m outs ++ rest).dropWhile (!·.2.isIn) = rest := by
    rw [List.dropWhile_append_of_pos hA]
    cases rest with
    | nil => simp
    | cons q qs => simp [hB q rfl]
  refine ⟨?_, dw⟩
  unfold window
  rw [tw]
  simp only [numberFrom, List.map_map]
  conv => rhs; rw [← List.zipIdx_map_fst m outs]
  rfl

theorem known_of [Runnable v] {seen : List IdV} {s : State v} {x : Input v} {xs : List (Input v)}
    (h : knownRun seen s (x :: xs) = true) :
    (∀ i ∈ x.ids, i.Known seen) ∧ knownRun (seen ++ (step v s x).shownIds x) (step v s x).state xs = true := by
  simp only [knownRun, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i hi => ?_, h.2⟩
  have := h.1 i hi
  cases i with
  | named _ => trivial
  | fresh a b => simpa [IdV.Known] using this

theorem run_reads [Runnable v] (chk : Ir.Checked P v) (ho : Ordered v) :
    (xs : List (Input v)) → (w : Recording v) → (s : State v) → (seen : List IdV) → (hsim : Sim P w s seen) →
    knownRun seen w.state xs = true → (h : TakenRun w.state xs) →
    ∃ L, (runOf chk w hsim.inv xs h).lines = w.lines ++ L ∧ (∀ l ∈ L.head?, l.isIn = true) ∧
      ∀ m, Reads v s w.names (numberFrom m L)
  | [], w, s, seen, _, _, _ => ⟨[], by simp [runOf], nofun, fun m => .nil _ _⟩
  | x :: xs, w, s, seen, hsim, hkn, ⟨hnf, hrest⟩ => by
    obtain ⟨hknown, hkn'⟩ := known_of hkn
    obtain ⟨inLine, outs, r', es, hl, hin, hout, hstep, hgrow, hlw, hstate, hsim'⟩ :=
      input_reads chk ho hsim x hnf hknown rfl
    obtain ⟨L, hL, hhead, hreads⟩ := run_reads chk ho xs _ r'.state _ hsim' (hstate ▸ hkn') (hstate ▸ hrest)
    refine ⟨inLine :: outs ++ L, ?_, by simp [hin], fun m => ?_⟩
    · show (runOf chk (w.input chk hsim.inv x hnf) _ xs _).lines = _
      rw [hL, hl]
      simp
    have e : numberFrom m (inLine :: outs ++ L) =
        (m + 2, inLine) :: (numberFrom (m + 1) outs ++ numberFrom (m + 1 + outs.length) L) := by
      rw [List.cons_append, ← numberFrom_append]
      simp [numberFrom, List.zipIdx_cons]
    rw [e]
    have hr : ∀ p ∈ (numberFrom (m + 1 + outs.length) L).head?, p.2.isIn = true := fun p hp => by
      cases L with
      | nil => simp [numberFrom] at hp
      | cons l L => simp [numberFrom, List.zipIdx_cons] at hp; subst hp; exact hhead l rfl
    obtain ⟨hwin, haft⟩ := window_of hout hr (m + 1)
    obtain ⟨x0, a0, hr0, hes0⟩ := stepIn_ok v (hstep 0)
    have hoc := (inv_out chk hsim.vinv x0).2
    rw [← hr0] at hoc
    refine .cons (hstep (m + 2)) hgrow ?_ (by rw [haft]; exact hreads _)
    rw [hwin]
    exact Multi.imp_mem (fun e he l _ h => lineW_of_treeW (β := default) hgrow.one
      (fun k hk => hgrow.covers k (List.mem_flatMap.2 ⟨e, he, hk⟩)) (expects_comparable v hoc x0 a0 e (hes0 ▸ he)) h)
      (Multi.of_forall2 (hlw default))

theorem run_faults [Runnable v] (chk : Ir.Checked P v) (ho : Ordered v) {f : Fault} (x : Input v) :
    (xs : List (Input v)) → (w : Recording v) → (s : State v) → (seen : List IdV) → (hsim : Sim P w s seen) →
    knownRun seen w.state (xs ++ [x]) = true → (h : TakenRun w.state xs) →
    (hf : (step v (runOf chk w hsim.inv xs h).state x).outcome = .halted (.fault f)) →
    ∃ L, (runOf chk w hsim.inv xs h).lines = w.lines ++ L ∧
      (∀ l ∈ (L ++ [((runOf chk w hsim.inv xs h).inLine chk (runOf_inv chk w hsim.inv xs h) x
        (by rw [hf]; nofun)).line]).head?, l.isIn = true) ∧
      ∀ m, FaultReads v f s w.names (numberFrom m (L ++ [((runOf chk w hsim.inv xs h).inLine chk
        (runOf_inv chk w hsim.inv xs h) x (by rw [hf]; nofun)).line]))
  | [], w, s, seen, hsim, hkn, _, hf => by
    obtain ⟨hknown, -⟩ := known_of (xs := []) hkn
    have hk : ∀ a b, IdV.fresh a b ∈ x.ids → ∃ n, (IdV.fresh a b, n) ∈ w.names.ids := fun a b hi =>
      hsim.seen a b (by simpa [IdV.Known] using hknown _ hi)
    have hf' : (step v w.state x).outcome = .halted (.fault f) := hf
    have hm : (step v w.state x).outcome ≠ .halted (.notEnabled .unmatched) := by rw [hf']; nofun
    show ∃ L, w.lines = w.lines ++ L ∧ (∀ l ∈ (L ++ [(w.inLine chk hsim.inv x hm).line]).head?, l.isIn = true) ∧
      ∀ m, FaultReads v f s w.names (numberFrom m (L ++ [(w.inLine chk hsim.inv x hm).line]))
    generalize hil : w.inLine chk hsim.inv x hm = i
    obtain ⟨inLine, ns, req, responseTo⟩ := i
    obtain ⟨x', -, hin, hread, hsame, -, -⟩ := inLine_reads chk hsim.good hsim.same hsim.inv hsim.pend x hk hm hil
    have hrs := (step_same ho hsim.same hsame).2.1
    rw [hf'] at hrs
    have hx' : (step v s x').outcome = .halted (.fault f) := by
      revert hrs
      rcases (step v s x').outcome with _ | (_ | _ | _ | _ | _) <;>
        simp [Outcome.Renaming, Halt.Renaming, eq_comm]
    refine ⟨[], by simp, by simp [hin], fun m => .last ?_⟩
    unfold stepIn
    rw [hread]
    simp only [hx']
  | x0 :: xs, w, s, seen, hsim, hkn, ⟨hnf, hrest⟩, hf => by
    rw [List.cons_append] at hkn
    obtain ⟨hknown, hkn'⟩ := known_of hkn
    obtain ⟨inLine, outs, r', es, hl, hin, hout, hstep, hgrow, hlw, hstate, hsim'⟩ :=
      input_reads chk ho hsim x0 hnf hknown rfl
    obtain ⟨L, hL, hhead, hreads⟩ :=
      run_faults chk ho x xs _ r'.state _ hsim' (hstate ▸ hkn') (hstate ▸ hrest) hf
    let ll := (Recording.inLine chk (runOf chk (w.input chk hsim.inv x0 hnf) (step_inv chk.sites chk.reach w.state hsim.inv x0)
      xs hrest) (runOf_inv chk _ _ xs hrest) x fun h => nomatch hf.symm.trans h).line
    refine ⟨inLine :: outs ++ L, ?_, by simp [hin], fun m => ?_⟩
    · show (runOf chk (w.input chk hsim.inv x0 hnf) _ xs _).lines = _
      rw [hL, hl]
      simp
    show FaultReads v f s w.names (numberFrom m (inLine :: outs ++ L ++ [ll]))
    have e : numberFrom m (inLine :: outs ++ L ++ [ll]) =
        (m + 2, inLine) :: (numberFrom (m + 1) outs ++ numberFrom (m + 1 + outs.length) (L ++ [ll])) := by
      rw [List.append_assoc, List.cons_append, ← numberFrom_append]
      simp [numberFrom, List.zipIdx_cons]
    rw [e]
    have hr : ∀ p ∈ (numberFrom (m + 1 + outs.length) (L ++ [ll])).head?, p.2.isIn = true := fun p hp => by
      rcases hLl : L ++ [ll] with _ | ⟨l, L'⟩
      · simp at hLl
      · rw [hLl] at hp hhead
        simp [numberFrom, List.zipIdx_cons] at hp
        subst hp
        exact hhead l rfl
    obtain ⟨hwin, haft⟩ := window_of hout hr (m + 1)
    obtain ⟨x1, a1, hr1, hes1⟩ := stepIn_ok v (hstep 0)
    have hoc := (inv_out chk hsim.vinv x1).2
    rw [← hr1] at hoc
    refine .cons (hstep (m + 2)) hgrow ?_ (by rw [haft]; exact hreads _)
    rw [hwin]
    exact Multi.imp_mem (fun e he l _ h => lineW_of_treeW (β := default) hgrow.one
      (fun k hk => hgrow.covers k (List.mem_flatMap.2 ⟨e, he, hk⟩)) (expects_comparable v hoc x1 a1 e (hes1 ▸ he)) h)
      (Multi.of_forall2 (hlw default))

theorem init_same (hc : v.data.comparable T = true) : StateSame (State.init v) (State.init v) := by
  refine ⟨Ty.rel0_refl _ hc _, ?_, trivial, rfl, rfl, rfl⟩
  show Machines.Same (PerMachine.ofFn (fun _ => ⟨[], .nil⟩) v.machines) (PerMachine.ofFn (fun _ => ⟨[], .nil⟩) v.machines)
  generalize v.machines = ms
  induction ms with
  | nil => trivial
  | cons m ms ih => exact ⟨trivial, ih⟩

theorem traceOf_reads [Runnable v] (chk : Ir.Checked P v) (ho : Ordered v) {xs : List (Input v)}
    (hnf : TakenRun (State.init v) xs) (hkn : knownRun [] (State.init v) xs = true) :
    Reads v (State.init v) {} (traceOf chk xs hnf).numbered := by
  have hsim : Sim P ({ state := State.init v } : Recording v) (State.init v) [] :=
    ⟨⟨PartialBinding.ok_empty, .nil, .nil, rfl⟩, init_same chk.dataComparable, init_inv, by simp [State.init], nofun, init_inv⟩
  obtain ⟨L, hL, -, hreads⟩ := run_reads chk ho xs _ _ [] hsim hkn hnf
  simp only [List.nil_append] at hL
  have := hreads 0
  rw [← hL] at this
  exact this

end Recording

theorem replayAt_iff {P : List (AnySite T)} {v : ServiceV T} [Runnable v]
    (chk : Ir.Checked P v) (tryLimit : Nat) (lines : List (Nat × Line)) (h : ∀ k, replayAt v tryLimit lines ≠ .tryLimit k) :
    replayAt v tryLimit lines = .passed ↔ Reads v (State.init v) {} lines :=
  readFrom_iff_of v (I := PendingInv P) (fun _ x hs => inv_out chk hs x)
    ⟨by simp [State.init], by simp [State.init]⟩ tryLimit lines (Reads.responded v) h

theorem replayAt_fault {P : List (AnySite T)} {v : ServiceV T} [Runnable v] (chk : Ir.Checked P v) {tryLimit m : Nat} {f : Fault}
    {lines : List (Nat × Line)} (h : replayAt v tryLimit lines = .fault m f) :
    ∃ pre post, lines = pre ++ post ∧ FaultReads v f (State.init v) {} pre :=
  readFrom_fault_of v (I := PendingInv P) (fun _ x hs => inv_out chk hs x)
    ⟨by simp [State.init], by simp [State.init]⟩ h

theorem replayAt_of_faultReads {P : List (AnySite T)} {v : ServiceV T} [Runnable v] (chk : Ir.Checked P v) {f : Fault}
    {lines : List (Nat × Line)} {n : Nat} (h : FaultReads v f (State.init v) {} lines)
    (hn : unresponded lines = some n) (tryLimit : Nat) (ht : ∀ k, replayAt v tryLimit lines ≠ .tryLimit k) :
    ∃ f', replayAt v tryLimit lines = .fault n f' :=
  readFrom_of_faultReads v (I := PendingInv P) (fun _ x hs => inv_out chk hs x)
    ⟨by simp [State.init], by simp [State.init]⟩ h hn tryLimit ht

end Tazuna.Trace
