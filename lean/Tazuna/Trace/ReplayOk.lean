import Std.Data.String.ToNat
import Tazuna.Trace.VerifyThm
import Tazuna.Trace.Write
import Tazuna.Semantics.StepSame

namespace Tazuna.Trace

open Tazuna.Ir Tazuna.Ir.Step

section Trees
variable (name : IdV → Option String) (β : Key → Name) (hβ : ∀ i s, name i = some s → β (.id i) = .id s)
include hβ

-- One mutual block proves the theorems together, so each sees the naming hypothesis only some of them use.
set_option linter.unusedSectionVars false

mutual
theorem enc_tree : (t : Ty) → (x : t.den0) → (w : Wire) → enc name t x = some w →
    ∃ te tl, valTree t x = some te ∧ wireTree t w = some tl ∧ Tree.Same (te.map β) tl
  | .int, x, w, h | .span, x, w, h => by
    simp only [enc, Option.some.injEq] at h; subst h; exact ⟨_, _, rfl, rfl, rfl⟩
  | .str, x, w, h | .bool, x, w, h => by
    simp only [enc, Option.some.injEq] at h; subst h; exact ⟨_, _, rfl, rfl, rfl⟩
  | .point _, x, w, h => by
    simp only [enc, Option.some.injEq] at h; subst h; exact ⟨_, _, rfl, rfl, rfl⟩
  | .id, .fresh a b, w, h => by
    simp only [enc, Option.map_eq_some_iff] at h
    obtain ⟨s, hs, rfl⟩ := h
    refine ⟨_, _, rfl, rfl, ?_⟩
    show Tree.Same (.leaf (β (.id (.fresh a b)))) (.leaf (.id s))
    rw [hβ _ s hs]; rfl
  | .id, .named n, w, h => by
    simp only [enc, Option.some.injEq] at h; subst h; exact ⟨_, _, rfl, rfl, rfl⟩
  | .list t, xs, w, h => by
    simp only [enc, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨tes, tls, h1, h2, h3⟩ := mapM_two (S := fun (a : Tree Key) (c : Tree Name) => Tree.Same (a.map β) c) (enc_tree t) xs ws hws
    refine ⟨.seq tes, .seq tls, by simp [valTree, h1], by simp [wireTree, h2], ?_⟩
    simp only [Tree.map, Tree.maps_eq]
    exact Tree.same_seq.2 (forall2_map_left_iff.2 h3)
  | .bag t, xs, w, h => by
    simp only [enc, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨tes, tls, h1, h2, h3⟩ := mapM_two (S := fun (a : Tree Key) (c : Tree Name) => Tree.Same (a.map β) c) (enc_tree t) _ ws hws
    obtain ⟨tes', h1', hp⟩ := mapM_perm (List.mergeSort_perm xs _) h1
    refine ⟨.bag tes', .bag tls, by simp [valTree, h1'], by simp [wireTree, h2], ?_⟩
    simp only [Tree.map, Tree.maps_eq]
    exact Tree.same_bag.2 ((Multi.of_forall2 (forall2_map_left_iff.2 h3)).perm_left (hp.map _))
  | .tuple ts, x, w, h => by
    simp only [enc, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨tes, tls, h1, h2, h3⟩ := encs_trees ts x ws hws
    refine ⟨.seq tes, .seq tls, by simp [valTree, h1], by simp [wireTree, h2], ?_⟩
    simp only [Tree.map, Tree.maps_eq]
    exact Tree.same_seq.2 (forall2_map_left_iff.2 h3)
  | .adt i a vs, x, w, h => by
    by_cases hi : i = PreludeTy.nil.index
    · subst hi
      have hw : enc name (.adt PreludeTy.nil.index _ vs) x = encNil vs x := rfl
      rw [hw] at h
      obtain rfl := encNil_null h
      refine ⟨.atom (.atom "nil"), .atom (.atom "nil"), by simp [valTree, h, litTree], by simp [wireTree, decNil_encNil vs x _ h, litTree], rfl⟩
    rw [enc_adt name hi] at h
    split at h
    case isFalse => cases h
    case isTrue hnd =>
    obtain ⟨kvs, tag, rfl, htag, te, tl, h1, h2, h3⟩ := encAlts_trees vs hnd x w h
    refine ⟨te, tl, ?_, ?_, h3⟩
    · rw [valTree_adt hi]
      simp only [hnd, ↓reduceIte, h1]
    · rw [wireTree_adt hi]
      simp only [hnd, ↓reduceIte, htag, Option.bind_eq_bind, Option.bind_some, h2]
  | .table k v, x, w, h => by
    rw [enc, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    obtain ⟨tes, tls, h1, h2, h3⟩ := mapM_two (S := fun (a : Tree Key) (c : Tree Name) => Tree.Same (a.map β) c)
      (g := fun (e : k.den0 × v.den0) => do pure (Tree.seq [← valTree k e.1, ← valTree v e.2]))
      (k := fun (w : Wire) => match w with
        | .arr [a, b] => do pure (Tree.seq [← wireTree k a, ← wireTree v b])
        | _ => none) (by
      intro ⟨a, b⟩ w hw
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hw
      obtain ⟨wa, ha, wb, hb, rfl⟩ := hw
      obtain ⟨ta, la, ha1, ha2, ha3⟩ := enc_tree k a wa ha
      obtain ⟨tb, lb, hb1, hb2, hb3⟩ := enc_tree v b wb hb
      refine ⟨.seq [ta, tb], .seq [la, lb], by simp [ha1, hb1], by simp [ha2, hb2], ?_⟩
      simp only [Tree.map, Tree.maps_eq]
      exact Tree.same_seq.2 ⟨ha3, hb3, trivial⟩) _ ws hws
    obtain ⟨tes', h1', hp⟩ := mapM_perm (List.mergeSort_perm x.1 _) h1
    refine ⟨.bag tes', .bag tls, ?_, by simp only [wireTree]; erw [h2]; rfl, ?_⟩
    · show (x.1.mapM fun (a, b) => do pure (Tree.seq [← valTree k a, ← valTree v b])).map Tree.bag = _
      rw [h1']; rfl
    · simp only [Tree.map, Tree.maps_eq]
      exact Tree.same_bag.2 ((Multi.of_forall2 (forall2_map_left_iff.2 h3)).perm_left (hp.map _))
  | .fn .., _, _, h | .param _, _, _, h | .dsl .., _, _, h => by simp [enc] at h
theorem encs_trees : (ts : List Ty) → (x : (Ty.semsWith Dsl.base ts).1) → (ws : List Wire) →
    encs name ts x = some ws → ∃ tes tls, valTrees ts x = some tes ∧ wireTrees ts ws = some tls ∧
      Forall2 (fun a c => Tree.Same (a.map β) c) tes tls
  | [], (), ws, h => by simp only [encs, Option.some.injEq] at h; subst h; exact ⟨[], [], rfl, rfl, trivial⟩
  | t :: ts, (x, xs), ws, h => by
    simp only [encs, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, hw, ws', hws', rfl⟩ := h
    obtain ⟨te, tl, h1, h2, h3⟩ := enc_tree t x w hw
    obtain ⟨tes, tls, h4, h5, h6⟩ := encs_trees ts xs ws' hws'
    exact ⟨te :: tes, tl :: tls, by simp [valTrees, h1, h4], by simp [wireTrees, h2, h5], h3, h6⟩
theorem fields_trees : (fs : List (Field Ty)) → (x : (Ty.semFieldsWith Dsl.base fs).1) → (ws : List Wire) →
    encFields name fs x = some ws → ∀ (keys : List String) (kvs : List (String × Wire)),
    keys.length = ws.length → (∀ k w, (k, w) ∈ keys.zip ws → kvs.lookup k = some w) →
    ∃ tes tls, valFieldTrees fs x = some tes ∧ wireFields kvs fs keys = some tls ∧
      Forall2 (fun a c => Tree.Same (a.map β) c) tes tls
  | [], (), ws, h, keys, kvs, hlen, _ => by
    simp only [encFields, Option.some.injEq] at h; subst h
    cases keys with
    | nil => exact ⟨[], [], rfl, rfl, trivial⟩
    | cons _ _ => simp at hlen
  | ⟨_, f⟩ :: fs, (x, xs), ws, h, keys, kvs, hlen, hkv => by
    simp only [encFields, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨w, hw, ws', hws', rfl⟩ := h
    cases keys with
    | nil => simp at hlen
    | cons key keys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hhead := hkv key w (by simp)
      have hrest : ∀ k w, (k, w) ∈ keys.zip ws' → kvs.lookup k = some w := fun k w hm => hkv k w (by simp [hm])
      obtain ⟨te, tl, h1, h2, h3⟩ := enc_tree f x w hw
      obtain ⟨tes, tls, h4, h5, h6⟩ := fields_trees fs xs ws' hws' keys kvs hlen hrest
      exact ⟨te :: tes, tl :: tls, by simp [valFieldTrees, h1, h4], by simp [wireFields, hhead, h2, h5], h3, h6⟩
theorem encAlts_trees : (vs : List (Alt Ty)) → (vs.map (·.name)).Nodup → (x : (Ty.semAltsWith Dsl.base vs).1) →
    (w : Wire) → encAlts name vs x = some w →
    ∃ kvs tag, w = .obj kvs ∧ kvs.lookup "tag" = some (.str tag) ∧
      ∃ te tl, valAlts vs x = some te ∧ wireAlts kvs tag vs = some tl ∧ Tree.Same (te.map β) tl
  | [], _, x, _, _ => nomatch x
  | ⟨n, fs⟩ :: _, _, .inl x, w, h => by
    simp only [encAlts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨keys, hk, ws, hws, rfl⟩ := h
    have hlen : keys.length = ws.length := by
      rw [(Alt.keys?_eq.1 hk).2.1, encFields_length name fs x ws hws]
    refine ⟨_, n, rfl, alt_lookup_tag hk n ws hlen, ?_⟩
    obtain ⟨tes, tls, h1, h2, h3⟩ := fields_trees fs x ws hws _ _ hlen (keys_lookup hk n ws hlen)
    refine ⟨.seq (.atom (.bin n) :: tes), .seq (.atom (.bin n) :: tls), ?_, ?_, ?_⟩
    · simp [valAlts, hk, h1]
    · simp only [wireAlts, ↓reduceIte, Option.bind_eq_bind, hk, Option.bind_some, length_sortKeys, List.length_cons,
        List.length_zip, hlen, Nat.min_self]
      simp [h2]
    · simp only [Tree.map, Tree.maps_eq, List.map_cons]
      exact Tree.same_seq.2 ⟨rfl, forall2_map_left_iff.2 h3⟩
  | ⟨n, fs⟩ :: vs, hnd, .inr y, w, h => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [encAlts] at h
    obtain ⟨kvs, tag, rfl, htag, te, tl, h1, h2, h3⟩ := encAlts_trees vs hnd.2 y w h
    refine ⟨kvs, tag, rfl, htag, te, tl, by simpa [valAlts] using h1, ?_, h3⟩
    obtain ⟨a, ha, ts, rfl⟩ := valAlts_head vs y te h1
    obtain ⟨ts', rfl⟩ := wireAlts_head kvs tag vs tl h2
    have hne : n ≠ tag := fun e => hnd.1 (List.mem_map.2 ⟨a, ha, (head_name h3).trans e.symm⟩)
    simp only [wireAlts, hne, ↓reduceIte, h2]
end

end Trees

section Same


theorem encNil_ids {vs : List (Alt Ty)} {x : (Ty.semAltsWith Dsl.base vs).1} {w : Wire}
    (h : encNil vs x = some w) : idsOfAlts vs x = [] := by
  match vs, x with
  | [], x => exact nomatch x
  | ⟨_, []⟩ :: _, .inl () => rfl
  | ⟨_, _ :: _⟩ :: _, .inl _ => have h : none = some w := h; cases h
  | ⟨_, fs⟩ :: _, .inr _ => cases fs <;> (have h : none = some w := h; cases h)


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

mutual
theorem valTree_leaves : (t : Ty) → (x : t.den0) → (te : Tree Key) → valTree t x = some te →
    te.leaves.Perm (freshKeys (idsOf t x))
  | .int, _, te, hx | .str, _, te, hx | .point _, _, te, hx | .span, _, te, hx => by
    simp only [valTree, Option.some.injEq] at hx; subst hx; simp [Tree.leaves, idsOf, freshKeys]
  | .bool, _, te, hx => by
    simp only [valTree, litTree, Option.some.injEq] at hx; subst hx; simp [Tree.leaves, idsOf, freshKeys]
  | .id, .fresh a b, te, hx => by
    simp only [valTree, Option.some.injEq] at hx; subst hx; exact .refl _
  | .id, .named _, te, hx => by
    simp only [valTree, Option.some.injEq] at hx; subst hx; simp [Tree.leaves, idsOf, freshKeys]
  | .list t, xs, te, hx => by
    simp only [valTree, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    simp only [Tree.leaves, idsOf]
    exact perm_flatMap_forall2 (fun a te h => valTree_leaves t a te h) (mapM_forall2 htes)
  | .bag t, xs, te, hx => by
    simp only [valTree, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    simp only [Tree.leaves, idsOf]
    exact (perm_flatMap_forall2 (fun a te h => valTree_leaves t a te h) (mapM_forall2 htes)).trans
      (((List.mergeSort_perm xs _).symm.flatMap_right _).filterMap _)
  | .tuple ts, x, te, hx => by
    simp only [valTree, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    simp only [Tree.leaves, idsOf]
    exact valTrees_leaves ts x tes htes
  | .adt i a vs, x, te, hx => by
    by_cases hi : i = PreludeTy.nil.index
    · subst hi
      have e : valTree (.adt PreludeTy.nil.index _ vs) x = (encNil vs x).bind litTree := rfl
      rw [e, Option.bind_eq_some_iff] at hx
      obtain ⟨w, hw, hl⟩ := hx
      obtain rfl := encNil_null hw
      simp only [litTree, Option.some.injEq] at hl
      subst hl
      simp [Tree.leaves, idsOf, encNil_ids hw, freshKeys]
    rw [valTree_adt hi] at hx
    split at hx
    · simp only [idsOf]
      exact valAlts_leaves vs x te hx
    · cases hx
  | .table k v, x, te, hx => by
    simp only [valTree, Option.map_eq_some_iff] at hx
    obtain ⟨tes, htes, rfl⟩ := hx
    simp only [Tree.leaves, idsOf]
    refine (perm_flatMap_forall2 (f := fun (e : k.den0 × v.den0) => idsOf k e.1 ++ idsOf v e.2)
      (fun e te h => ?_) (mapM_forall2 htes)).trans (((List.mergeSort_perm x.1 _).symm.flatMap_right _).filterMap _)
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨ta, ha, tb, hb, rfl⟩ := h
    simp only [Tree.leaves, Tree.leavess, List.append_nil, freshKeys_append]
    exact (valTree_leaves k e.1 ta ha).append (valTree_leaves v e.2 tb hb)
  | .fn .., _, _, hx | .param _, _, _, hx | .dsl .., _, _, hx => by simp [valTree] at hx
theorem valTrees_leaves : (ts : List Ty) → (x : (Ty.semsWith Dsl.base ts).1) → (tes : List (Tree Key)) →
    valTrees ts x = some tes → (Tree.leavess tes).Perm (freshKeys (idsOfs ts x))
  | [], (), tes, hx => by
    simp only [valTrees, Option.some.injEq] at hx; subst hx; simp [Tree.leavess, idsOfs, freshKeys]
  | t :: ts, (x, xs), tes, hx => by
    simp only [valTrees, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨te, h1, tes0, h2, rfl⟩ := hx
    simp only [Tree.leavess, idsOfs, freshKeys_append]
    exact (valTree_leaves t x te h1).append (valTrees_leaves ts xs tes0 h2)
theorem valAlts_leaves : (vs : List (Alt Ty)) → (x : (Ty.semAltsWith Dsl.base vs).1) → (te : Tree Key) →
    valAlts vs x = some te → te.leaves.Perm (freshKeys (idsOfAlts vs x))
  | [], x, _, _ => nomatch x
  | ⟨_, fs⟩ :: _, .inl x, te, hx => by
    simp only [valAlts, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨-, -, ts, hts, rfl⟩ := hx
    simp only [Tree.leaves, Tree.leavess, List.nil_append, idsOfAlts]
    exact valFieldTrees_leaves fs x ts hts
  | _ :: vs, .inr y, te, hx => by
    simp only [valAlts, idsOfAlts] at hx ⊢
    exact valAlts_leaves vs y te hx
theorem valFieldTrees_leaves : (ts : List (Field Ty)) → (x : (Ty.semFieldsWith Dsl.base ts).1) → (tes : List (Tree Key)) →
    valFieldTrees ts x = some tes → (Tree.leavess tes).Perm (freshKeys (idsOfFields ts x))
  | [], (), tes, hx => by
    simp only [valFieldTrees, Option.some.injEq] at hx; subst hx; simp [Tree.leavess, idsOfFields, freshKeys]
  | ⟨_, t⟩ :: ts, (x, xs), tes, hx => by
    simp only [valFieldTrees, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
    obtain ⟨te, h1, tes0, h2, rfl⟩ := hx
    simp only [Tree.leavess, idsOfFields, freshKeys_append]
    exact (valTree_leaves t x te h1).append (valFieldTrees_leaves ts xs tes0 h2)
end

end Same

section Bind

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

theorem Bind.Good.one {ns : Bind} (h : ns.Good) : ns.OneToOne where
  ids := ⟨fun _ _ _ hs hs' => congrArg Prod.snd (nodup_map_inj h.keys hs hs' rfl),
    fun _ _ _ hs hs' => congrArg Prod.fst (nodup_map_inj (h.ok.names ▸ idNames_nodup _) hs hs' rfl)⟩
  wires := ⟨fun _ _ _ hs hs' => congrArg Prod.snd (nodup_map_inj h.wkeys hs hs' rfl),
    fun _ _ _ hs hs' => congrArg Prod.fst (nodup_map_inj (h.wnames ▸ wireNames_nodup _) hs hs' rfl)⟩

theorem Bind.bindOne_ids (ns : Bind) (x : IdV) : (ns.bindOne x).wires = ns.wires ∧
    ((ns.bindOne x).ids = ns.ids ∨ ns.ids.any (·.1 == x) = false ∧ (∃ a b, x = .fresh a b) ∧
      ∃ n, (ns.bindOne x).ids = ns.ids ++ [(x, n)]) := by
  unfold Bind.bindOne
  cases x with
  | named s => exact ⟨rfl, .inl rfl⟩
  | fresh a b =>
    dsimp only
    split
    · exact ⟨rfl, .inl rfl⟩
    · rename_i hx
      simp only [Bool.not_eq_true] at hx
      exact ⟨rfl, .inr ⟨hx, ⟨a, b, rfl⟩, _, rfl⟩⟩

theorem Bind.bindOne_good {ns : Bind} (h : ns.Good) (x : IdV) :
    (ns.bindOne x).Good ∧ ns.Sub (ns.bindOne x) ∧ (ns.bindOne x).wires = ns.wires := by
  have hok := (Bind.bindOne_ok x).1 h.ok
  obtain ⟨hw, hi⟩ := Bind.bindOne_ids ns x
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

theorem Bind.bind_good : (xs : List IdV) → {ns : Bind} → ns.Good →
    (ns.bind xs).Good ∧ ns.Sub (ns.bind xs) ∧ (ns.bind xs).wires = ns.wires
  | [], ns, h => ⟨h, .refl ns, rfl⟩
  | x :: xs, ns, h => by
    obtain ⟨h1, s1, w1⟩ := Bind.bindOne_good h x
    obtain ⟨h2, s2, w2⟩ := Bind.bind_good xs h1
    exact ⟨h2, s1.trans s2, w2.trans w1⟩

theorem Bind.bind_append (ns : Bind) (xs ys : List IdV) : ns.bind (xs ++ ys) = (ns.bind xs).bind ys := by
  simp [Bind.bind, List.foldl_append]

theorem Bind.bind_mem : (xs : List IdV) → (ns : Bind) → ∀ p ∈ (ns.bind xs).ids, p ∈ ns.ids ∨
    (p.1 ∈ xs ∧ ns.ids.any (·.1 == p.1) = false ∧ ∃ a b, p.1 = .fresh a b)
  | [], ns, p, hp => .inl hp
  | x :: xs, ns, p, hp => by
    have ih := Bind.bind_mem xs (ns.bindOne x) p hp
    obtain ⟨-, hi⟩ := Bind.bindOne_ids ns x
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

theorem Bind.bind_names {ns : Bind} {xs : List IdV} :
    ∀ a b, IdV.fresh a b ∈ xs → ∃ n, (IdV.fresh a b, n) ∈ (ns.bind xs).ids := fun a b hx => by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 (Bind.bind_named xs a b hx)
  exact ⟨n, lookup_mem hn⟩

theorem Bind.wire_good {ns : Bind} (h : ns.Good) (n : Nat) :
    (ns.wire n).1.Good ∧ ns.Sub (ns.wire n).1 ∧ (ns.wire n).1.ids = ns.ids ∧ (n, (ns.wire n).2) ∈ (ns.wire n).1.wires ∧
      ∀ p ∈ (ns.wire n).1.wires, p ∈ ns.wires ∨ p.1 = n := by
  unfold Bind.wire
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

end Bind

section Out
variable {T : List TypeDecl} {v : ServiceV}

structure OutNames (ns ns' : Bind) (K : List Key) : Prop where
  sub : ns.Sub ns'
  good : ns'.Good
  newIds : ∀ p ∈ ns'.ids, p ∈ ns.ids ∨ Key.id p.1 ∈ K
  newWires : ∀ p ∈ ns'.wires, p ∈ ns.wires ∨ Key.wire p.1 ∈ K
  covers : ∀ k ∈ K, ns'.Binds k

theorem OutNames.refl {ns : Bind} (h : ns.Good) : OutNames ns ns [] :=
  ⟨.refl ns, h, fun _ hp => .inl hp, fun _ hp => .inl hp, nofun⟩

theorem binds_mono {a b : Bind} (h : a.Sub b) {k : Key} (hk : a.Binds k) : b.Binds k := by
  cases k with
  | id x => obtain ⟨s, hs⟩ := hk; exact ⟨s, h.ids _ hs⟩
  | wire n => obtain ⟨s, hs⟩ := hk; exact ⟨s, h.wires _ hs⟩

theorem OutNames.trans {a b c : Bind} {K K' : List Key} (h : OutNames a b K) (h' : OutNames b c K') :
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

theorem OutNames.congr {a b : Bind} {K K' : List Key} (h : OutNames a b K) (hk : ∀ k, k ∈ K ↔ k ∈ K') :
    OutNames a b K' :=
  ⟨h.sub, h.good, fun p hp => (h.newIds p hp).imp_right (hk _).1, fun p hp => (h.newWires p hp).imp_right (hk _).1,
    fun k hm => h.covers k ((hk k).2 hm)⟩

def Bind.Fits (ns : Bind) (β : Key → Name) : Prop :=
  (∀ p ∈ ns.ids, β (.id p.1) = .id p.2) ∧ ∀ p ∈ ns.wires, β (.wire p.1) = .wire p.2

theorem Bind.Fits.of_sub {a b : Bind} {β : Key → Name} (h : a.Sub b) (hb : b.Fits β) : a.Fits β :=
  ⟨fun p hp => hb.1 p (h.ids p hp), fun p hp => hb.2 p (h.wires p hp)⟩

theorem Bind.Good.fits {ns : Bind} (h : ns.Good) (β : Binding) : ns.Fits (ns.name β) :=
  ⟨fun _ hp => Bind.name_id h.one hp, fun _ hp => Bind.name_wire h.one hp⟩

theorem enc_value {ns : Bind} (hg : ns.Good) {t : Ty} (he : t.encodes = true) {x x' : t.den0} (hs : Ty.Same t x x') :
    ∃ te' tl, valTree t x' = some te' ∧ wireTree t (ns.enc he x).2 = some tl ∧
      (∀ β, (ns.enc he x).1.Fits β → Tree.Same (te'.map β) tl) ∧ OutNames ns (ns.enc he x).1 te'.leaves ∧
      ∀ a b, IdV.fresh a b ∈ idsOf t x → Key.id (.fresh a b) ∈ te'.leaves := by
  have hw := (Bind.enc_wire ns he x).2
  obtain ⟨g1, s1, w1⟩ := Bind.bind_good (idsOf t x) hg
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
  · rcases Bind.bind_mem _ ns p hp with hp | ⟨hm, -, a, b, he⟩
    · exact .inl hp
    · exact .inr (by rw [he]; exact hmem a b (he ▸ hm))
  · obtain ⟨i, hi, hk⟩ := List.mem_filterMap.1 (hperm.mem_iff.1 hk)
    rcases i with ⟨a, b⟩ | _
    · cases hk
      obtain ⟨n, hn⟩ := Bind.bind_names a b hi
      exact ⟨n, hn⟩
    · cases hk

end Out

section OutLines
variable {T : List TypeDecl} {v : ServiceV}

theorem wireVal_rel_inv {R : ValRen} {t : Ty} {x : t.den0} {w : WireVal} (h : WireVal.Rel R ⟨t, x⟩ w) :
    ∃ y, w = ⟨t, y⟩ ∧ Ty.rel0 R t x y := by
  cases h with
  | mk h => exact ⟨_, rfl, h⟩

theorem eventLine_reads {ns : Bind} (hg : ns.Good) {t : Int} {he : v.event.encodes = true} {h0 : True}
    {ev ev' : v.event.den0} (hs : Ty.Same v.event ev ev') {ns1 : Bind} {l : Line}
    (hw : eventLine v t he ns ev h0 = (ns1, l)) :
    OutNames ns ns1 (Expect.keys v t (.applied ev')) ∧ (∀ β, ns1.Fits β → TreeW v β t (.applied ev') l) ∧
      l.isIn = false ∧ ∀ k ∈ freshKeys (idsOf v.event ev), k ∈ Expect.keys v t (.applied ev') := by
  simp only [eventLine, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  obtain ⟨te', tl, h1, h2, h3, h4, h5⟩ := enc_value hg he hs
  have hb : Expect.body v (.applied ev') = some [te'] := by simp [Expect.body, h1]
  refine ⟨h4.congr fun k => by simp [keys_of hb, Tree.leavess], fun β hβ => treeW_of (bl := [tl]) hb rfl ?_ ⟨h3 β hβ, trivial⟩, rfl,
    fun k hk => ?_⟩
  · simp [Line.body, Expect.ty, h2]
  · obtain ⟨a, b, rfl, hi⟩ := mem_freshKeys hk
    simpa [keys_of hb, Tree.leavess] using h5 a b hi

theorem sentLine_reads {ns : Bind} (hg : ns.Good) {t : Int} {o o' : OutLine} (ho : OutLine.Rel Renaming.refl o o')
    {he : o.input.1.encodes = true} {ns1 : Bind} {l : Line} (hw : sentLine t ns o he = (ns1, l)) :
    OutNames ns ns1 (Expect.keys v t (.sent o'.id o'.external o'.name o'.input)) ∧
      (∀ β, ns1.Fits β → TreeW v β t (.sent o'.id o'.external o'.name o'.input) l) ∧ l.isIn = false ∧
      ∀ k ∈ Key.wire o.id :: freshKeys (idsOf o.input.1 o.input.2),
        k ∈ Expect.keys v t (.sent o'.id o'.external o'.name o'.input) := by
  obtain ⟨oid, oext, oname, ⟨ty, x⟩⟩ := o
  obtain ⟨oid', oext', oname', w'⟩ := o'
  obtain ⟨hid, hext, hname, hin⟩ := ho
  have hid : oid = oid' := hid
  simp only at hid hext hname hin
  subst hid hext hname
  obtain ⟨x', rfl, hs⟩ := wireVal_rel_inv hin
  have hwg := Bind.wire_good hg oid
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
      k ∈ Expect.keys v t (.sent oid oext oname ⟨ty, x'⟩) := fun k hk => by
    rcases List.mem_cons.1 hk with rfl | hk
    · simp [keys_of hb, Tree.leavess, Tree.leaves]
    · obtain ⟨a, b, rfl, hi⟩ := mem_freshKeys hk
      simp [keys_of hb, Tree.leavess, Tree.leaves, h5 a b hi]
  refine ⟨(hwire.trans h4).congr fun k => by simp [keys_of hb, Tree.leavess, Tree.leaves], fun β hβ => ?_, rfl, hk5⟩
  refine treeW_of (bl := [.leaf (.wire wn), tl]) hb rfl (by simp [Line.body, Expect.ty, h2]) ⟨?_, h3 β hβ, trivial⟩
  show Tree.Same (.leaf (β (.wire oid))) (.leaf (.wire wn))
  rw [hβ.2 (oid, wn) (h4.sub.wires _ hm1)]
  rfl

def outcomeIds : Outcome → List IdV
  | .halted (.resolved ⟨t, x⟩) | .halted (.rejected ⟨t, x⟩) => idsOf t x
  | .accepted | .halted (.invalid _) | .halted (.notEnabled _) | .halted (.fault _) => []

theorem answerLine_reads {ns : Bind} (hg : ns.Good) {t : Int} {to : String} {o o' : Outcome}
    (ho : Outcome.Same o o') {hwr : o.Writes} {ns1 : Bind} {l : Line}
    (hw : answerLine ns t to o hwr = (ns1, l)) :
    OutNames ns ns1 (Expect.keys v t (.answered to o')) ∧
      (∀ β, ns1.Fits β → TreeW v β t (.answered to o') l) ∧ l.isIn = false ∧
      ∀ k ∈ freshKeys (outcomeIds o), k ∈ Expect.keys v t (.answered to o') := by
  match o, o', ho with
  | .accepted, .accepted, _ =>
    simp only [answerLine, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hb : Expect.body v (.answered to .accepted) = some [] := rfl
    exact ⟨(OutNames.refl hg).congr fun k => by simp [keys_of hb, Tree.leavess],
      fun β _ => treeW_of hb rfl rfl trivial, rfl, by simp [outcomeIds, freshKeys]⟩
  | .halted (.invalid w), .halted (.invalid w'), ho =>
    have ho : w = w' := ho
    subst ho
    simp only [answerLine, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    cases w with
    | callers =>
      have hb : Expect.body v (.answered to (.halted (.invalid .callers))) = some [.atom (.atom "callers")] := rfl
      refine ⟨(OutNames.refl hg).congr fun k => ?_,
        fun β _ => treeW_of hb rfl rfl ⟨by simp [Tree.Same, Tree.map, Tree.erl], trivial⟩, rfl, by simp [outcomeIds, freshKeys]⟩
      rw [keys_of hb]
      simp [Tree.leavess, Tree.leaves]
    | rules rs =>
      have hb : Expect.body v (.answered to (.halted (.invalid (.rules rs)))) =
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
    simp only [answerLine, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    obtain ⟨te', tl, h1, h2, h3, h4, h5⟩ := enc_value hg (hwr.answered _ rfl) hs
    have hb : Expect.body v (.answered to (.halted (.resolved ⟨ty, x'⟩))) = some [te'] := by simp [Expect.body, h1]
    refine ⟨h4.congr fun k => by simp [keys_of hb, Tree.leavess],
      fun β hβ => treeW_of (bl := [tl]) hb rfl (by simp [Line.body, Expect.ty, h2]) ⟨h3 β hβ, trivial⟩, rfl,
      fun k hk => ?_⟩
    obtain ⟨a, b, rfl, hi⟩ := mem_freshKeys hk
    simpa [keys_of hb, Tree.leavess] using h5 a b hi
  | .halted (.rejected ⟨ty, x⟩), .halted (.rejected w'), ho =>
    obtain ⟨x', rfl, hs⟩ := wireVal_rel_inv ho
    simp only [answerLine, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    obtain ⟨te', tl, h1, h2, h3, h4, h5⟩ := enc_value hg (hwr.rejected _ rfl) hs
    have hb : Expect.body v (.answered to (.halted (.rejected ⟨ty, x'⟩))) = some [te'] := by simp [Expect.body, h1]
    refine ⟨h4.congr fun k => by simp [keys_of hb, Tree.leavess],
      fun β hβ => treeW_of (bl := [tl]) hb rfl (by simp [Line.body, Expect.ty, h2]) ⟨h3 β hβ, trivial⟩, rfl,
      fun k hk => ?_⟩
    obtain ⟨a, b, rfl, hi⟩ := mem_freshKeys hk
    simpa [keys_of hb, Tree.leavess] using h5 a b hi
  | .halted (.fault _), .halted (.fault _), _ => nomatch hwr.taken

theorem writeAll_reads {α γ : Type} {p : α → Prop} {f : Bind → (a : α) → p a → Bind × Line} {E : γ → Expect v}
    {R : α → γ → Prop} {now : Int} {G : α → List Key}
    (hf : ∀ ns a c ns1 l (ha : p a), ns.Good → R a c → f ns a ha = (ns1, l) →
      OutNames ns ns1 (Expect.keys v now (E c)) ∧ (∀ β, ns1.Fits β → TreeW v β now (E c) l) ∧ l.isIn = false ∧
        ∀ k ∈ G a, k ∈ Expect.keys v now (E c)) :
    {as : List α} → {cs : List γ} → Forall2 R as cs → {ns ns' : Bind} → ns.Good → {hp : ∀ a ∈ as, p a} →
      {ls : List Line} → writeAll f ns as hp = (ns', ls) →
      OutNames ns ns' ((cs.map E).flatMap (Expect.keys v now)) ∧
        (∀ β, ns'.Fits β → Forall2 (TreeW v β now) (cs.map E) ls) ∧ (∀ l ∈ ls, l.isIn = false) ∧
        ∀ a ∈ as, ∀ k ∈ G a, k ∈ (cs.map E).flatMap (Expect.keys v now)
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
variable {T : List TypeDecl} {v : ServiceV}

theorem _root_.Tazuna.Ir.Input.Renaming.wraps {v : ServiceV} {R : Renaming} {x x' : Input v} (h : Input.Renaming R x x') :
    x.wraps = x'.wraps := by
  cases h <;> rfl

theorem outLines_reads {ns : Bind} (hg : ns.Good) {x x' : Input v} (hx : x.wraps = x'.wraps)
    {answerTo : Option String} {r r' : Result v} (hrs : ResultSame r r')
    (hans : answerTo = none → (∀ w, r.outcome ≠ .halted (.resolved w)) ∧ ∀ w, r.outcome ≠ .halted (.rejected w))
    {hwr : r.Writes answerTo} {ns' : Bind} {outs : List Line} (hw : outLines v ns x answerTo r hwr = (ns', outs)) :
    OutNames ns ns' ((expects v x' answerTo r').flatMap (Expect.keys v r'.state.now)) ∧
      (∀ β, ns'.Fits β → Forall2 (TreeW v β r'.state.now) (expects v x' answerTo r') outs) ∧
      (∀ l ∈ outs, l.isIn = false) ∧
      (∀ k ∈ freshKeys (r.writtenIds x), k ∈ (expects v x' answerTo r').flatMap (Expect.keys v r'.state.now)) ∧
      ∀ o ∈ r.out, Key.wire o.id ∈ (expects v x' answerTo r').flatMap (Expect.keys v r'.state.now) := by
  obtain ⟨hst, hout, hev0, hos⟩ := hrs
  have hev : Forall2 (Ty.Same v.event) (x.shownEvents r.events) (x'.shownEvents r'.events) := by
    unfold Input.shownEvents; rw [hx]; split
    · exact forall2_drop 1 hev0
    · exact hev0
  have hnow : r.state.now = r'.state.now := PartialBijection.point_eq hst.2.2.2.1
  have hsh : ∀ i ∈ r.writtenIds x, i ∈ outcomeIds r.outcome ∨ i ∈ (x.shownEvents r.events).flatMap (idsOf v.event) ∨
      i ∈ r.out.flatMap fun o => idsOf o.input.1 o.input.2 := fun i hi => by
    simp only [Result.writtenIds, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · exact .inl (by revert hi; rcases r.outcome with _ | (_ | _ | _ | _ | _) <;> simp [outcomeIds])
    · exact .inr (.inl hi)
    · exact .inr (.inr hi)
  have rest : ∀ (ns1 : Bind) (a : List Line) (Ea : List (Expect v)), ns1.Good →
      OutNames ns ns1 (Ea.flatMap (Expect.keys v r'.state.now)) →
      (∀ β, ns1.Fits β → Forall2 (TreeW v β r'.state.now) Ea a) → (∀ l ∈ a, l.isIn = false) →
      (∀ k ∈ freshKeys (outcomeIds r.outcome), k ∈ Ea.flatMap (Expect.keys v r'.state.now)) →
      ∀ {ns2 evs ns3 os},
      writeAll (eventLine v r.state.now hwr.event) ns1 (x.shownEvents r.events) (fun _ _ => trivial) = (ns2, evs) →
      writeAll (sentLine r.state.now) ns2 r.out hwr.out = (ns3, os) →
      OutNames ns ns3 ((Ea ++ (x'.shownEvents r'.events).map Expect.applied ++
          r'.out.map fun (o : OutLine) => Expect.sent o.id o.external o.name o.input).flatMap (Expect.keys v r'.state.now)) ∧
        (∀ β, ns3.Fits β → Forall2 (TreeW v β r'.state.now) (Ea ++ (x'.shownEvents r'.events).map Expect.applied ++
          r'.out.map fun (o : OutLine) => Expect.sent o.id o.external o.name o.input) (a ++ evs ++ os)) ∧
        (∀ l ∈ a ++ evs ++ os, l.isIn = false) ∧
        (∀ k ∈ freshKeys (r.writtenIds x), k ∈ (Ea ++ (x'.shownEvents r'.events).map Expect.applied ++
          r'.out.map fun (o : OutLine) => Expect.sent o.id o.external o.name o.input).flatMap (Expect.keys v r'.state.now)) ∧
        ∀ o ∈ r.out, Key.wire o.id ∈ (Ea ++ (x'.shownEvents r'.events).map Expect.applied ++
          r'.out.map fun (o : OutLine) => Expect.sent o.id o.external o.name o.input).flatMap (Expect.keys v r'.state.now) := by
    intro ns1 a Ea g1 o1 lw1 in1 ga ns2 evs ns3 os he hs
    obtain ⟨o2, lw2, in2, g2⟩ := writeAll_reads (R := Ty.Same v.event) (E := Expect.applied) (now := r'.state.now)
      (G := fun ev => freshKeys (idsOf v.event ev))
      (fun ns a c ns1 l _ hg hr hw => by
        rw [hnow] at hw; exact eventLine_reads hg hr hw)
      hev g1 he
    obtain ⟨o3, lw3, in3, g3⟩ := writeAll_reads (v := v) (R := OutLine.Rel Renaming.refl)
      (E := fun (o : OutLine) => Expect.sent o.id o.external o.name o.input) (now := r'.state.now)
      (G := fun (o : OutLine) => Key.wire o.id :: freshKeys (idsOf o.input.1 o.input.2))
      (fun ns a c ns1 l _ hg hr hw => by
        rw [hnow] at hw; exact sentLine_reads (v := v) hg hr hw)
      hos o2.good hs
    have hK : ∀ k, (k ∈ Ea.flatMap (Expect.keys v r'.state.now) ∨
        k ∈ ((x'.shownEvents r'.events).map Expect.applied).flatMap (Expect.keys v r'.state.now) ∨
        k ∈ (r'.out.map fun (o : OutLine) => Expect.sent o.id o.external o.name o.input).flatMap
          (Expect.keys v r'.state.now)) →
        k ∈ (Ea ++ (x'.shownEvents r'.events).map Expect.applied ++ r'.out.map fun (o : OutLine) =>
          Expect.sent o.id o.external o.name o.input).flatMap (Expect.keys v r'.state.now) := fun k hk => by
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
  cases answerTo with
  | none =>
    have hno : outcomeIds r.outcome = [] := by
      obtain ⟨h1, h2⟩ := hans rfl
      revert h1 h2; rcases r.outcome with _ | (_ | _ | _ | _ | _) <;> simp [outcomeIds]
    dsimp only at hw
    rcases he : writeAll (eventLine v r.state.now hwr.event) ns (x.shownEvents r.events) (fun _ _ => trivial) with
      ⟨ns2, evs⟩
    rcases hs : writeAll (sentLine r.state.now) ns2 r.out hwr.out with ⟨ns3, os⟩
    simp only [he, hs, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact rest ns [] [] hg (OutNames.refl hg) (fun _ _ => trivial) nofun (by simp [hno, freshKeys]) he hs
  | some to =>
    dsimp only at hw
    rcases ha : answerLine ns r.state.now to r.outcome (hwr.answer rfl) with ⟨ns1, l⟩
    rcases he : writeAll (eventLine v r.state.now hwr.event) ns1 (x.shownEvents r.events) (fun _ _ => trivial) with
      ⟨ns2, evs⟩
    rcases hs : writeAll (sentLine r.state.now) ns2 r.out hwr.out with ⟨ns3, os⟩
    simp only [ha, he, hs, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    rw [hnow] at ha
    obtain ⟨o1, lw1, in1, ga⟩ := answerLine_reads hg hout ha
    exact rest ns1 [l] [.answered to r'.outcome] o1.good (o1.congr fun k => by simp)
      (fun β hβ => ⟨lw1 β hβ, trivial⟩) (fun l' hl' => by simp at hl'; subst hl'; exact in1)
      (fun k hk => by simpa using ga _ hk) he hs

end Finish

section InLine
variable {T : List TypeDecl} {v : ServiceV}

theorem finish'_reads [Runnable v] {run : Run v} (hg : run.names.Good) {input : Input v} {inLine : Line}
    {answerTo : Option String} {hwr : (step v run.state input).Writes answerTo} {w' : Run v}
    (hw : run.finish' v input inLine answerTo hwr = w')
    {x' : Input v} (hx : input.wraps = x'.wraps) {r' : Result v} (hrs : ResultSame (step v run.state input) r')
    (hans : answerTo = none → (∀ w, (step v run.state input).outcome ≠ .halted (.resolved w)) ∧
      ∀ w, (step v run.state input).outcome ≠ .halted (.rejected w)) :
    ∃ outs, w'.lines = run.lines ++ [inLine] ++ outs ∧ w'.state = (step v run.state input).state ∧
      w'.requests = run.requests ∧
      OutNames run.names w'.names ((expects v x' answerTo r').flatMap (Expect.keys v r'.state.now)) ∧
      (∀ β, w'.names.Fits β → Forall2 (TreeW v β r'.state.now) (expects v x' answerTo r') outs) ∧
      (∀ l ∈ outs, l.isIn = false) ∧
      (∀ k ∈ freshKeys ((step v run.state input).writtenIds input),
        k ∈ (expects v x' answerTo r').flatMap (Expect.keys v r'.state.now)) ∧
      ∀ o ∈ (step v run.state input).out,
        Key.wire o.id ∈ (expects v x' answerTo r').flatMap (Expect.keys v r'.state.now) := by
  subst hw
  obtain ⟨o1, lw1, in1, g1, g2⟩ := outLines_reads hg hx hrs hans (hwr := hwr) rfl
  exact ⟨_, rfl, rfl, rfl, o1, lw1, in1, g1, g2⟩

theorem dec_same {t : Ty} (ho : t.ordered = true) (hc : t.comparable = true) {name : IdV → Option String}
    {lookup : String → Option IdV} (hid : ∀ a b s, name (.fresh a b) = some s → lookup s = some (.fresh a b))
    {x : t.den0} {w : Wire}
    (h : enc name t x = some w) : ∃ y, dec lookup t w = some y ∧ Ty.Same t x y := by
  obtain ⟨y, hy, he⟩ := dec_enc name lookup hid t ho x w h
  exact ⟨y, hy, Ty.same_of_deq hc ((Ty.erl_iff t ho x y).2 he.symm)⟩

-- Which ids a value holds does not depend on their names, so `name` over any binding serves.
theorem ids_iff {t : Ty} {name : IdV → Option String} {x x' : t.den0} {w : Wire} (h : enc name t x = some w)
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

theorem idOf_of_bind {ns : Bind} (hg : ns.Good) {xs : List IdV}
    (hk : ∀ a b, IdV.fresh a b ∈ xs → ∃ n, (IdV.fresh a b, n) ∈ ns.ids) :
    ∀ n s, (n, s) ∈ (ns.bind xs).ids → ns.ids.keyOf s = some n := by
  intro n s hm
  rcases Bind.bind_mem xs ns _ hm with hm | ⟨hx, hb, a, b, he⟩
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

theorem wire_of_mem {ns : Bind} (hg : ns.Good) {n : Nat} {s : String} (h : (n, s) ∈ ns.wires) : ns.wire n = (ns, s) := by
  obtain ⟨c, hc⟩ := lookup_isSome h
  have : c = s := hg.one.wires.keys n c s (lookup_mem hc) h
  subst this
  simp [Bind.wire, hc]

theorem nodup_get_inj {α β : Type} {f : α → β} {xs : List α} (h : (xs.map f).Nodup) {i j : Fin xs.length}
    (he : f (xs.get j) = f (xs.get i)) : j = i := by
  have := (List.Nodup.getElem_inj h (hi := by simp; exact j.2) (hj := by simp; exact i.2)).1 (by simpa using he)
  exact Fin.ext this

end InLine

section Answer
variable {T : List TypeDecl} {v : ServiceV}

theorem wire_ordered {P : List AnySite} (chk : Ir.Checked P v) {t : Ty}
    (ht : t ∈ v.wireTys) : t.ordered = true ∧ t.comparable = true := by
  have h := chk.wire
  simp only [ServiceV.wireOk, List.all_eq_true, Bool.and_eq_true] at h
  exact ⟨(h t ht).1.2, (h t ht).2⟩

theorem inv_out [Runnable v] {P : List AnySite} (chk : Ir.Checked P v) {s : State v} (hs : PendingInv P s) (x : Input v) :
    PendingInv P (step v s x).state ∧ OutReadable v (step v s x) := by
  have hc : ∀ t ∈ v.wireTys, t.comparable = true := fun t ht => (wire_ordered chk ht).2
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

theorem answerWire_names (ns : Bind) (o : Ty) (he : o.encodes = true) : (rj : Option Ty) →
    (hj : ∀ j, rj = some j → j.encodes = true) → (x : (answerTy o rj).den0) →
    (ns.answerWire o he rj hj x).1 = ns.bind (idsOf (answerTy o rj) x)
  | some _, _, .inl (x, ()) => by simp [Bind.answerWire, Bind.enc, answerTy, Ty.result, idsOf, idsOfAlts, idsOfFields]
  | some _, _, .inr (.inl (x, ())) => by simp [Bind.answerWire, Bind.enc, answerTy, Ty.result, idsOf, idsOfAlts, idsOfFields]
  | none, _, x => by simp [Bind.answerWire, Bind.enc, answerTy]

theorem answerWire_dec {ns : Bind} {lookup : String → Option IdV} {o : Ty} (ho : o.ordered = true)
    (hoc : o.comparable = true) (he : o.encodes = true) : (rj : Option Ty) →
    (∀ j, rj = some j → j.ordered = true ∧ j.comparable = true) → (hj : ∀ j, rj = some j → j.encodes = true) →
    (x : (answerTy o rj).den0) →
    (∀ a b s, (ns.answerWire o he rj hj x).1.idName (.fresh a b) = some s → lookup s = some (.fresh a b)) →
    ∃ x', (∀ b : Bind, b.ids.keyOf = lookup → decAnswer b o rj (ns.answerWire o he rj hj x).2 = some x') ∧
      Ty.Same (answerTy o rj) x x' ∧
      ∀ a b, IdV.fresh a b ∈ idsOf (answerTy o rj) x ↔ IdV.fresh a b ∈ idsOf (answerTy o rj) x'
  | some j, hjo, hj, .inl (x, ()), hid => by
    have hw := (Bind.enc_wire ns he x).2
    simp only [Bind.answerWire] at hid ⊢
    obtain ⟨y, hy, hs⟩ := dec_same ho hoc hid hw
    refine ⟨.inl (y, ()), fun b hb => by simp only [decAnswer, hb, hy]; rfl, ⟨hs, trivial⟩, fun a' b' => ?_⟩
    simp only [answerTy, Ty.result, idsOf, idsOfAlts, idsOfFields, List.append_nil]
    exact ids_iff hw hs a' b'
  | some j, hjo, hj, .inr (.inl (x, ())), hid => by
    have hw := (Bind.enc_wire ns (hj j rfl) x).2
    simp only [Bind.answerWire] at hid ⊢
    obtain ⟨y, hy, hs⟩ := dec_same (hjo j rfl).1 (hjo j rfl).2 hid hw
    refine ⟨.inr (.inl (y, ())), fun b hb => by simp only [decAnswer, hb, hy]; rfl, ⟨hs, trivial⟩, fun a' b' => ?_⟩
    simp only [answerTy, Ty.result, idsOf, idsOfAlts, idsOfFields, List.append_nil]
    exact ids_iff hw hs a' b'
  | none, _, _, x, hid => by
    have hw := (Bind.enc_wire ns he x).2
    simp only [Bind.answerWire] at hid ⊢
    obtain ⟨y, hy, hs⟩ := dec_same ho hoc hid hw
    exact ⟨y, fun b hb => by simp only [decAnswer, hb, hy], hs, ids_iff hw hs⟩

theorem request_types {R : ValRen} {e : Ty} {a b : RequestV e} (h : RequestV.Rel R a b) :
    b.output = a.output ∧ b.rejection = a.rejection := by
  cases h; exact ⟨rfl, rfl⟩

theorem noAnswer [Runnable v] (s : State v) (x : Input v) (hc : ∀ i c y, x ≠ .command i c y) (hq : ∀ i c y, x ≠ .query i c y) :
    (∀ w, (step v s x).outcome ≠ .halted (.resolved w)) ∧ ∀ w, (step v s x).outcome ≠ .halted (.rejected w) := by
  cases x with
  | command i c y => exact absurd rfl (hc i c y)
  | query i c y => exact absurd rfl (hq i c y)
  | answer to w =>
    obtain ⟨t, value⟩ := w
    refine step_cases (fun r hb => ?_) fun _ _ =>
      ⟨fun w h => absurd h (finish_answers).1, fun w h => absurd h (finish_answers).2⟩
    obtain ⟨rfl, -⟩ | ⟨p, e, rs, -, -, -, rfl⟩ := done_inv hb <;> exact ⟨nofun, nofun⟩
  | event i value => exact ⟨fun w h => absurd h (finish_answers).1, fun w h => absurd h (finish_answers).2⟩
  | clock t tm =>
    refine step_cases (fun r hb => ?_) fun _ _ =>
      ⟨fun w h => absurd h (finish_answers).1, fun w h => absurd h (finish_answers).2⟩
    obtain ⟨why, -, rfl⟩ | ⟨-, -, rfl⟩ := done_inv hb <;> exact ⟨nofun, nofun⟩

end Answer

section InLineReads
variable {T : List TypeDecl} {v : ServiceV} {P : List AnySite}

theorem enc_eq {ns ns1 : Bind} {t : Ty} {he : t.encodes = true} {x : t.den0} {c : Wire}
    (h : ns.enc he x = (ns1, c)) : ns1 = ns.bind (idsOf t x) ∧ enc ns1.idName t x = some c := by
  have := Bind.enc_wire ns he x
  rw [h] at this
  exact this

theorem inLine_reads [Runnable v] (chk : Ir.Checked P v) {w : Run v} {s : State v} (hg : w.names.Good)
    (hsame : StateSame w.state s) (hinv : PendingInv P w.state) (hpend : ∀ p ∈ w.state.pending, ∃ n, (p.id, n) ∈ w.names.wires)
    (x : Input v) (hk : ∀ a b, IdV.fresh a b ∈ x.ids → ∃ n, (IdV.fresh a b, n) ∈ w.names.ids)
    (hm : (step v w.state x).outcome ≠ .halted (.notEnabled .unmatched)) {inLine : Line} {ns : Bind} {req : Nat}
    {answerTo : Option String} (hw : w.inLine chk hinv x hm = ⟨inLine, ns, req, answerTo⟩) :
    ∃ x', ns = w.names.bind (x.ids) ∧ inLine.isIn = true ∧
      readIn v s w.names inLine = .ok (x', answerTo) ∧ Input.Same x x' ∧
      (answerTo = none → (∀ w', (step v w.state x).outcome ≠ .halted (.resolved w')) ∧
        ∀ w', (step v w.state x).outcome ≠ .halted (.rejected w')) ∧
      ∀ a b, IdV.fresh a b ∈ x.ids ↔ IdV.fresh a b ∈ x'.ids := by
  have hid := idOf_of_bind hg hk
  have hnow : w.state.now = s.now := PartialBijection.point_eq hsame.2.2.2.1
  have hreq := chk.requests
  rw [List.nodup_append] at hreq
  have named : ∀ {ns : Bind}, w.names.bind (x.ids) = ns → ∀ {ns' : Bind}, ns'.Sub ns →
      ∀ a b s, ns'.idName (.fresh a b) = some s → w.names.ids.keyOf s = some (.fresh a b) := fun hn _ hs a b s h =>
    hid _ s (hn ▸ hs.ids _ (lookup_mem h))
  cases x with
  | command i caller input =>
    unfold Run.inLine Run.inLine.request at hw
    rcases h1 : w.names.enc (wire_encodes chk caller_wire) caller with ⟨ns1, c⟩
    rcases h2 : ns1.enc (wire_encodes chk (command_wire i)) input with ⟨ns2, iw⟩
    simp only [h1, h2, InLine.mk.injEq] at hw
    obtain ⟨rfl, rfl, -, rfl⟩ := hw
    obtain ⟨e1, hc⟩ := enc_eq h1
    obtain ⟨e2, hi⟩ := enc_eq h2
    have hn2 : w.names.bind (Input.ids (.command i caller input)) = ns2 := by
      simp only [Input.ids, Bind.bind_append, ← e1, e2]
    have hs12 : ns1.Sub ns2 := e2 ▸ (Bind.bind_good (idsOf _ input) (e1 ▸ (Bind.bind_good _ hg).1)).2.1
    obtain ⟨caller', hdc, hsc⟩ := dec_same (wire_ordered chk caller_wire).1 (wire_ordered chk caller_wire).2
      (named hn2 hs12) hc
    obtain ⟨input', hdi, hsi⟩ := dec_same (wire_ordered chk (command_wire i)).1
      (wire_ordered chk (command_wire i)).2 (named hn2 (.refl _)) hi
    have hfin : finIdx v.commands (·.name == (v.commands.get i).name) = some i :=
      finIdx_eq (by simp) fun j hj => nodup_get_inj hreq.1 (by simpa using hj)
    refine ⟨.command i caller' input', hn2.symm, rfl, ?_, .command i hsc hsi, nofun, fun a' b' => ?_⟩
    · simp only [List.get_eq_getElem] at hfin hdi
      simp [readIn, hnow, hdc, hfin, hdi]; rfl
    · simp only [Input.ids, List.mem_append]
      rw [ids_iff hc hsc a' b', ids_iff hi hsi a' b']
  | query i caller input =>
    unfold Run.inLine Run.inLine.request at hw
    rcases h1 : w.names.enc (wire_encodes chk caller_wire) caller with ⟨ns1, c⟩
    rcases h2 : ns1.enc (wire_encodes chk (query_wire i)) input with ⟨ns2, iw⟩
    simp only [h1, h2, InLine.mk.injEq] at hw
    obtain ⟨rfl, rfl, -, rfl⟩ := hw
    obtain ⟨e1, hc⟩ := enc_eq h1
    obtain ⟨e2, hi⟩ := enc_eq h2
    have hn2 : w.names.bind (Input.ids (.query i caller input)) = ns2 := by
      simp only [Input.ids, Bind.bind_append, ← e1, e2]
    have hs12 : ns1.Sub ns2 := e2 ▸ (Bind.bind_good (idsOf _ input) (e1 ▸ (Bind.bind_good _ hg).1)).2.1
    obtain ⟨caller', hdc, hsc⟩ := dec_same (wire_ordered chk caller_wire).1 (wire_ordered chk caller_wire).2
      (named hn2 hs12) hc
    obtain ⟨input', hdi, hsi⟩ := dec_same (wire_ordered chk (query_wire i)).1
      (wire_ordered chk (query_wire i)).2 (named hn2 (.refl _)) hi
    have hfin : finIdx v.queries (·.name == (v.queries.get i).name) = some i :=
      finIdx_eq (by simp) fun j hj => nodup_get_inj hreq.2.1 (by simpa using hj)
    have hnc : finIdx v.commands (·.name == (v.queries.get i).name) = none := finIdx_none fun j => by
      have := hreq.2.2 _ (List.mem_map_of_mem (List.get_mem v.commands j)) _
        (List.mem_map_of_mem (List.get_mem v.queries i))
      simpa using this
    refine ⟨.query i caller' input', hn2.symm, rfl, ?_, .query i hsc hsi, nofun, fun a' b' => ?_⟩
    · simp only [List.get_eq_getElem] at hfin hdi hnc
      simp [readIn, hnow, hdc, hfin, hnc, hdi]; rfl
    · simp only [Input.ids, List.mem_append]
      rw [ids_iff hc hsc a' b', ids_iff hi hsi a' b']
  | answer to wv =>
    obtain ⟨ty, value⟩ := wv
    simp only [Run.inLine] at hw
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
    rcases ha : w.names.answerWire p.request.output (wire_encodes chk hso) p.request.rejection
      (fun j hj => wire_encodes chk (hsj j hj)) value with ⟨ns1, a⟩
    simp only [ha, InLine.mk.injEq] at hw
    obtain ⟨rfl, rfl, -, rfl⟩ := hw
    have hn1 : w.names.bind (Input.ids (Input.answer (v := v) to ⟨_, value⟩)) = ns1 := by
      have := answerWire_names w.names p.request.output (wire_encodes chk hso) p.request.rejection
        (fun j hj => wire_encodes chk (hsj j hj)) value
      rw [ha] at this
      simp only [Input.ids]
      exact this.symm
    obtain ⟨x', hdec, hsx, hids⟩ := answerWire_dec (ns := w.names) (lookup := w.names.ids.keyOf)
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
      refine ⟨.answer to ⟨_, x'⟩, hn1.symm, rfl,
        ?_, .answer rfl (.mk hsx), fun _ => noAnswer w.state _ (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h),
        fun a' b' => hids a' b'⟩
      have hwire : w.names.wires.keyOf wn = some to := hpid ▸ hg.one.wires.keyOf_of_mem hwn
      simp [readIn, hnow, hwire, hq, hdec _ rfl]
  | event i value =>
    unfold Run.inLine at hw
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
      fun _ => noAnswer w.state _ (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h), fun a' b' => ?_⟩
    · simp only [List.get_eq_getElem] at hfin hde
      simp [readIn, hnow, hfin, hde]
    · simp only [Input.ids]
      exact ids_iff he hse a' b'
  | clock t tm =>
    rcases tm with _ | ⟨j, key⟩
    · simp only [Run.inLine, InLine.mk.injEq] at hw
      obtain ⟨rfl, rfl, -, rfl⟩ := hw
      exact ⟨.clock t none, by simp [Input.ids, Bind.bind], rfl, rfl,
        .clock (t := t) (PartialBijection.point_of_eq rfl) .none, fun _ => noAnswer w.state _ (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h),
        fun _ _ => Iff.rfl⟩
    · unfold Run.inLine at hw
      rcases h1 : w.names.enc (wire_encodes chk (key_wire j)) key with ⟨ns1, kw⟩
      simp only [h1, InLine.mk.injEq] at hw
      obtain ⟨rfl, rfl, -, rfl⟩ := hw
      obtain ⟨e1, he⟩ := enc_eq h1
      have hn1 : w.names.bind (Input.ids (.clock t (some ⟨j, key⟩))) = ns1 := by simp only [Input.ids, e1]
      obtain ⟨key', hde, hse⟩ := dec_same (wire_ordered chk (key_wire j)).1
        (wire_ordered chk (key_wire j)).2 (named hn1 (.refl _)) he
      have hfin : finIdx v.machines (·.name == (v.machines.get j).name) = some j :=
        finIdx_eq (by simp) fun i hi => nodup_get_inj chk.machineNames (by simpa using hi)
      refine ⟨.clock t (some ⟨j, key'⟩), hn1.symm, rfl, ?_, .clock (PartialBijection.point_of_eq rfl) (.some j hse),
        fun _ => noAnswer w.state _ (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h), fun a' b' => ?_⟩
      · simp only [List.get_eq_getElem] at hfin hde
        simp [readIn, hfin, hde]
      · simp only [Input.ids]
        exact ids_iff he hse a' b'

end InLineReads

section Sim
variable {T : List TypeDecl} {v : ServiceV} {P : List AnySite}

structure Sim (P : List AnySite) (w : Run v) (s : State v) (seen : List IdV) : Prop where
  good : w.names.Good
  same : StateSame w.state s
  inv : PendingInv P w.state
  pend : ∀ p ∈ w.state.pending, ∃ n, (p.id, n) ∈ w.names.wires
  seen : ∀ a b, IdV.fresh a b ∈ seen → ∃ n, (IdV.fresh a b, n) ∈ w.names.ids
  vinv : PendingInv P s

theorem input_reads [Runnable v] (chk : Ir.Checked P v) (ho : Ordered v) {w : Run v} {s : State v}
    {seen : List IdV} (hsim : Sim P w s seen) (x : Input v) (hnf : (step v w.state x).outcome.taken = true)
    (hknown : ∀ i ∈ x.ids, i.Known seen) {w' : Run v} (hw : w.input chk hsim.inv x hnf = w') :
    ∃ inLine outs r' es, w'.lines = w.lines ++ inLine :: outs ∧ inLine.isIn = true ∧
      (∀ l ∈ outs, l.isIn = false) ∧ (∀ n, stepIn v s w.names n inLine = .ok (r', es)) ∧
      Grows w.names (es.flatMap (Expect.keys v r'.state.now)) w'.names ∧
      (∀ β, Forall2 (TreeW v (w'.names.name β) r'.state.now) es outs) ∧ w'.state = (step v w.state x).state ∧
      Sim P w' r'.state (seen ++ (step v w.state x).writtenIds x) := by
  have hk : ∀ a b, IdV.fresh a b ∈ x.ids → ∃ n, (IdV.fresh a b, n) ∈ w.names.ids := fun a b hi =>
    hsim.seen a b (by simpa [IdV.Known] using hknown _ hi)
  have hm : (step v w.state x).outcome ≠ .halted (.notEnabled .unmatched) := fun h => by rw [h] at hnf; cases hnf
  have hw' : ({ w with names := (w.inLine chk hsim.inv x hm).names, requests := (w.inLine chk hsim.inv x hm).requests } :
      Run v).finish' v x (w.inLine chk hsim.inv x hm).line (w.inLine chk hsim.inv x hm).answerTo
      (step_writes chk hsim.inv x _ fun _ => hnf) = w' := hw
  clear hw
  generalize hil : w.inLine chk hsim.inv x hm = i at hw'
  obtain ⟨inLine, ns1, req1, answerTo⟩ := i
  obtain ⟨x', hna0, hin, hread, hsame, hans, -⟩ := inLine_reads chk hsim.good hsim.same hsim.inv hsim.pend x hk hm hil
  let run1 : Run v := { w with names := ns1, requests := req1 }
  obtain ⟨_, hfin⟩ : ∃ hwr, run1.finish' v x inLine answerTo hwr = w' := ⟨_, hw'⟩
  clear hw'
  have hst : run1.state = w.state := rfl
  have hli : run1.lines = w.lines := rfl
  have hna : run1.names = w.names.bind (x.ids) := hna0
  have hrs := step_same ho hsim.same hsame
  obtain ⟨g1, s1, ww1⟩ := Bind.bind_good (x.ids) hsim.good
  rw [← hna] at g1 s1 ww1
  obtain ⟨outs, hlines, hstate, -, on, lw, hout, hshown, hwires⟩ :=
    finish'_reads g1 hfin (Input.Renaming.wraps hsame) (hst ▸ hrs) (hst ▸ hans)
  have hnf' : (step v s x').outcome.taken = true := by
    have h := hrs.2.1
    revert h hnf
    rcases (step v w.state x).outcome with _ | (_ | _ | _ | _ | _) <;>
      rcases (step v s x').outcome with _ | (_ | _ | _ | _ | _) <;> intro hn h <;>
      first | rfl | exact h.elim | cases hn
  have hstep : ∀ n, stepIn v s w.names n inLine = .ok (step v s x', expects v x' answerTo (step v s x')) :=
    fun n => by
      unfold stepIn
      rw [hread]
      dsimp only
      split
      · rename_i f hf; rw [hf] at hnf'; cases hnf'
      · rename_i w hw; rw [hw] at hnf'; cases hnf'
      · rfl
  have hst' : (step v run1.state x) = step v w.state x := by rw [hst]
  refine ⟨inLine, outs, step v s x', expects v x' answerTo (step v s x'), by simp [hlines, hli], hin, hout,
    hstep, ⟨⟨?_, ?_, fun x hx => on.covers _ (Key.mem_ids.1 hx), on.good.one.ids⟩,
      ⟨?_, ?_, fun n hn => on.covers _ (Key.mem_wires.1 hn), on.good.one.wires⟩⟩, fun β => lw _ (on.good.fits β), by rw [hstate, hst'],
    ⟨on.good, ?_, ?_, ?_, ?_, step_inv chk.sites chk.reach s hsim.vinv x'⟩⟩
  · intro p hp
    exact on.sub.ids _ (s1.ids _ hp)
  · intro p hp
    rcases on.newIds p hp with hp | hp
    · rw [hna] at hp
      rcases Bind.bind_mem _ _ p hp with hp | ⟨hx, hb, a, b, he⟩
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

section Origin
variable {T : List TypeDecl} {v : ServiceV}

theorem timely_init (now t : Int) : timely ({ State.init v with now := now } : State v) t = true := by
  simp only [timely, State.init]
  generalize v.machines = ms
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [PerMachine.ofFn, PerMachine.toSigma_cons, List.all_cons, ih, Bool.and_true]
    split <;> rfl

theorem step_init_clock [Runnable v] {t : Int} {k : Option (TimerRef v)}
    (h : (step v (State.init v) (.clock t k)).outcome.taken = true) :
    step v { State.init v with now := t } (.clock t k) = step v (State.init v) (.clock t k) := by
  have hs : clockRefusal (State.init v) t = none := by
    cases hc : clockRefusal (State.init v) t with
    | none => rfl
    | some w => simp [step, begin, hc, Outcome.taken] at h
  have hs' : clockRefusal ({ State.init v with now := t } : State v) t = none := by
    simp [clockRefusal, timely_init]
  have hb : begin ({ State.init v with now := t } : State v) (.clock t k) = begin (State.init v) (.clock t k) := by
    simp only [begin, hs, hs']
  simp only [step, hb, haltState] at h ⊢
  cases hbg : begin (State.init v) (.clock t k) with
  | done hh =>
    rcases done_inv hbg with ⟨why, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [hbg, Outcome.taken] at h
  | cascade a =>
    rw [hbg] at h
    simp only [Begun.finish_cascade, finish] at h ⊢
    cases ha : settle v.cascadeNat a with
    | error f => simp [ha, ended, Outcome.taken] at h
    | ok a' =>
      rw [ha] at h
      cases hi : invariants a'.state with
      | nil => simp [ended, hi]
      | cons b bs => simp [ended, hi, Outcome.taken] at h

theorem readIn_clock {s : State v} {b : Bind} {t : Int} {k : Option (String × Wire)} {x : Input v}
    {a : Option String} (h : readIn v s b (.clock t k) = .ok (x, a)) : ∃ k', x = .clock t k' := by
  cases k with
  | none => cases h; exact ⟨_, rfl⟩
  | some p =>
    obtain ⟨name, w⟩ := p
    simp only [readIn] at h
    split at h
    · split at h
      · simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨_, h.1.symm⟩
      · cases h
    · cases h

theorem init_now_zero : ({ State.init v with now := 0 } : State v) = State.init v := rfl

theorem stepIn_init [Runnable v] {b : Bind} {n : Nat} {l : Line} {re : Result v × List (Expect v)}
    (h : stepIn v (State.init v) b n l = .ok re) : stepIn v { State.init v with now := l.time } b n l = .ok re := by
  by_cases h0 : l.time = 0
  · rw [h0, init_now_zero]; exact h
  cases l
  case clock t k =>
    have hr : ∀ s : State v, readIn v s b (.clock t k) = readIn v (State.init v) b (.clock t k) := fun s => by
      cases k <;> rfl
    simp only [stepIn, Line.time, hr] at h ⊢
    split at h
    · cases h
    · cases h
    · rename_i x a hx
      have hc : ∃ k', x = .clock t k' := readIn_clock hx
      obtain ⟨k', rfl⟩ := hc
      have ht : (step v (State.init v) (.clock t k')).outcome.taken = true := by
        revert h
        rcases ho : (step v (State.init v) (.clock t k')).outcome with _ | (_ | _ | _ | _ | _) <;>
          simp [Outcome.taken]
      rw [step_init_clock ht]
      exact h
  all_goals
    simp only [Line.time] at h0
    simp [stepIn, readIn, State.init, h0, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

theorem reads_origin [Runnable v] {b : Bind} {lines : List (Nat × Line)} (h : Reads v (State.init v) b lines) :
    Reads v { State.init v with now := origin lines } b lines := by
  cases h with
  | nil => exact .nil _ _
  | cons hs hg hm hr => exact .cons (stepIn_init hs) hg hm hr

theorem Begun.finish_outcome [Runnable v] (s0 s1 : State v) (b : Begun v) : (b.finish s0).outcome = (b.finish s1).outcome := by
  cases b with
  | done => rfl
  | cascade a =>
    simp only [Begun.finish_cascade, finish]
    cases settle v.cascadeNat a with
    | error => rfl
    | ok a => simp only [ended]; split <;> rfl

theorem step_init_clock_outcome [Runnable v] {t : Int} {k : Option (TimerRef v)} (hc : clockRefusal (State.init v) t = none) :
    (step v { State.init v with now := t } (.clock t k)).outcome = (step v (State.init v) (.clock t k)).outcome := by
  have hc' : clockRefusal ({ State.init v with now := t } : State v) t = none := by simp [clockRefusal, timely_init]
  have hb : begin ({ State.init v with now := t } : State v) (.clock t k) = begin (State.init v) (.clock t k) := by
    simp only [begin, hc, hc']
  simp only [step, hb]
  exact Begun.finish_outcome _ _ _

theorem stepIn_init_fault [Runnable v] {b : Bind} {n : Nat} {l : Line} {f : Fault}
    (h : stepIn v (State.init v) b n l = .error (.fault n f)) :
    stepIn v { State.init v with now := l.time } b n l = .error (.fault n f) := by
  by_cases h0 : l.time = 0
  · rw [h0, init_now_zero]; exact h
  cases l
  case clock t k =>
    have hr : ∀ s : State v, readIn v s b (.clock t k) = readIn v (State.init v) b (.clock t k) := fun s => by
      cases k <;> rfl
    simp only [stepIn, Line.time, hr] at h ⊢
    split at h
    · cases h
    · cases h
    · rename_i x a hx
      obtain ⟨k', rfl⟩ := readIn_clock hx
      have hc : clockRefusal (State.init v) t = none := by
        cases hc : clockRefusal (State.init v) t with
        | none => rfl
        | some w => simp [step, begin, hc] at h
      rw [step_init_clock_outcome hc]
      split <;> rename_i ho <;> simp only [ho] at h <;> first | exact h | cases h
  all_goals
    simp only [Line.time] at h0
    simp [stepIn, readIn, State.init, h0, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

theorem faultReads_origin [Runnable v] {f : Fault} {b : Bind} {lines : List (Nat × Line)}
    (h : FaultReads v f (State.init v) b lines) : FaultReads v f { State.init v with now := origin lines } b lines := by
  cases h with
  | last hs => exact .last (stepIn_init_fault hs)
  | cons hs hg hm hr => exact .cons (stepIn_init hs) hg hm hr

end Origin

section Run
variable {T : List TypeDecl} {v : ServiceV} {P : List AnySite}

variable (T) in
def knownRun [Runnable v] : List IdV → State v → List (Input v) → Bool
  | _, _, [] => true
  | seen, s, x :: xs => (x.ids).all (fun
      | .named _ => true
      | i => seen.contains i) && knownRun (seen ++ (step v s x).writtenIds x) (step v s x).state xs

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
    (∀ i ∈ x.ids, i.Known seen) ∧ knownRun (seen ++ (step v s x).writtenIds x) (step v s x).state xs = true := by
  simp only [knownRun, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun i hi => ?_, h.2⟩
  have := h.1 i hi
  cases i with
  | named _ => trivial
  | fresh a b => simpa [IdV.Known] using this

theorem run_reads [Runnable v] (chk : Ir.Checked P v) (ho : Ordered v) :
    (xs : List (Input v)) → (w : Run v) → (s : State v) → (seen : List IdV) → (hsim : Sim P w s seen) →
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
    (xs : List (Input v)) → (w : Run v) → (s : State v) → (seen : List IdV) → (hsim : Sim P w s seen) →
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
    obtain ⟨inLine, ns, req, answerTo⟩ := i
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
    let ll := (Run.inLine chk (runOf chk (w.input chk hsim.inv x0 hnf) (step_inv chk.sites chk.reach w.state hsim.inv x0)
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

theorem init_same (hc : v.records.comparable = true) : StateSame (State.init v) (State.init v) := by
  refine ⟨Ty.rel0_refl _ hc _, ?_, trivial, rfl, rfl, rfl⟩
  show Machines.Same (PerMachine.ofFn (fun _ => ⟨[], .nil⟩) v.machines) (PerMachine.ofFn (fun _ => ⟨[], .nil⟩) v.machines)
  generalize v.machines = ms
  induction ms with
  | nil => trivial
  | cons m ms ih => exact ⟨trivial, ih⟩

theorem traceOf_reads [Runnable v] (chk : Ir.Checked P v) (ho : Ordered v) {xs : List (Input v)}
    (hnf : TakenRun (State.init v) xs) (hkn : knownRun [] (State.init v) xs = true) :
    Reads v { State.init v with now := origin (traceOf chk xs hnf).numbered } {} (traceOf chk xs hnf).numbered := by
  have hsim : Sim P ({ state := State.init v } : Run v) (State.init v) [] :=
    ⟨⟨Bind.ok_empty, .nil, .nil, rfl⟩, init_same chk.recordsComparable, init_inv, by simp [State.init], nofun, init_inv⟩
  obtain ⟨L, hL, -, hreads⟩ := run_reads chk ho xs _ _ [] hsim hkn hnf
  simp only [List.nil_append] at hL
  have := hreads 0
  rw [← hL] at this
  exact reads_origin this

end Run

theorem replayAt_iff {P : List AnySite} {v : ServiceV} [Runnable v]
    (chk : Ir.Checked P v) (tries : Nat) (lines : List (Nat × Line)) (h : ∀ k, replayAt v tries lines ≠ .tryLimit k) :
    replayAt v tries lines = .passed ↔ Reads v { State.init v with now := origin lines } {} lines :=
  readFrom_iff_of v (I := PendingInv P) (fun _ x hs => inv_out chk hs x)
    ⟨by simp [State.init], by simp [State.init]⟩ tries lines (Reads.answered v) h

/-- verify's fault: under a binding of the trace's names, its lines up to the faulting one read, and that one faults
by the fault verify gives. -/
theorem replayAt_fault {P : List AnySite} {v : ServiceV} [Runnable v] (chk : Ir.Checked P v) {tries m : Nat} {f : Fault}
    {lines : List (Nat × Line)} (h : replayAt v tries lines = .fault m f) :
    ∃ pre post, lines = pre ++ post ∧ FaultReads v f { State.init v with now := origin lines } {} pre :=
  readFrom_fault_of v (I := PendingInv P) (fun _ x hs => inv_out chk hs x)
    ⟨by simp [State.init], by simp [State.init]⟩ h

/-- A trace that faults under a binding of its names at its last line, a request, as explore and search write: verify
gives a fault at that line unless it runs out of tries. -/
theorem replayAt_of_faultReads {P : List AnySite} {v : ServiceV} [Runnable v] (chk : Ir.Checked P v) {f : Fault}
    {lines : List (Nat × Line)} {n : Nat} (h : FaultReads v f { State.init v with now := origin lines } {} lines)
    (hn : unanswered lines = some n) (tries : Nat) (ht : ∀ k, replayAt v tries lines ≠ .tryLimit k) :
    ∃ f', replayAt v tries lines = .fault n f' :=
  readFrom_of_faultReads v (I := PendingInv P) (fun _ x hs => inv_out chk hs x)
    ⟨by simp [State.init], by simp [State.init]⟩ h hn tries ht

end Tazuna.Trace
