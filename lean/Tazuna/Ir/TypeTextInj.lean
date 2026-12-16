import Tazuna.Ir.ShowInj
import Tazuna.Ir.Canonical

/-! Type text names a type: on a checked table, two types whose text is the same are the same type. A declared type's
words are its qualified name, which the table holds once (`TableOk.names`), and its fingerprint, so equal text also
means equal declarations across tables but for a hash collision. -/

namespace Tazuna.Ir.TypeText

open Ty (declOk declOks_iff declOk_adt)

section
variable {ks : Array DeclKey}

theorem flatMap_attach_words (t : Ty) (a : List Ty) (h : ∀ u ∈ a, sizeOf u < sizeOf t) :
    a.attach.flatMap (fun x => words ks x.1) = a.flatMap (words ks) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    congr 1
    exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) ▸ by simp

theorem words_eq (t : Ty) : words ks t = match t.head with
    | .named n a => "named" :: n :: (a.flatMap (words ks) ++ ["."])
    | .decl i a => "adt" :: keyWords ks i ++ (a.flatMap (words ks) ++ ["."])
    | .tuple a => "tuple" :: (a.flatMap (words ks) ++ ["."])
    | .fn ps r => "fn" :: (ps.flatMap (words ks) ++ ["."]) ++ words ks r
    | .param k => ["param", toString k] := by
  rw [words]
  split <;> rename_i hh <;> simp only [hh] <;>
    rw [flatMap_attach_words t _ (fun u hu => Ty.sizeOf_head t u (by rw [hh]; first | exact hu | exact List.mem_cons_of_mem _ hu))]

end

/-! Words as text: each word followed by a space, so text holds its words back where none holds a space. -/

theorem render_eq (ws : List String) (out : String) : render ws out = out ++ String.join (ws.map (· ++ " ")) := by
  induction ws generalizing out with
  | nil => simp [render]
  | cons w ws ih => simp [render, List.foldl_cons] at ih ⊢; rw [ih]; simp [String.append_assoc]

theorem space_split : {a b r r' : List Char} → ' ' ∉ a → ' ' ∉ b → a ++ ' ' :: r = b ++ ' ' :: r' → a = b ∧ r = r'
  | [], [], _, _, _, _, h => by simpa using h
  | [], c :: b, _, _, _, hb, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) hb
  | c :: a, [], _, _, ha, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) ha
  | c :: a, d :: b, _, _, ha, hb, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl⟩ := space_split (fun hm => ha (List.mem_cons_of_mem _ hm)) (fun hm => hb (List.mem_cons_of_mem _ hm)) h
    exact ⟨rfl, rfl⟩

theorem spaced_inj : {xs ys : List String} → (∀ w ∈ xs, ' ' ∉ w.toList) → (∀ w ∈ ys, ' ' ∉ w.toList) →
    xs.flatMap (fun w => w.toList ++ [' ']) = ys.flatMap (fun w => w.toList ++ [' ']) → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, _, h => by simp at h
  | x :: xs, [], _, _, h => by simp at h
  | x :: xs, y :: ys, hx, hy, h => by
    simp only [List.flatMap_cons, List.append_assoc, List.singleton_append] at h
    obtain ⟨hxy, h⟩ := space_split (hx x List.mem_cons_self) (hy y List.mem_cons_self) h
    rw [String.toList_injective hxy,
      spaced_inj (fun w hw => hx w (List.mem_cons_of_mem _ hw)) (fun w hw => hy w (List.mem_cons_of_mem _ hw)) h]

theorem render_inj {xs ys : List String} (hx : ∀ w ∈ xs, ' ' ∉ w.toList) (hy : ∀ w ∈ ys, ' ' ∉ w.toList)
    (h : render xs "" = render ys "") : xs = ys := by
  have hc := congrArg String.toList h
  simp only [render_eq, String.empty_append, String.toList_join] at hc
  refine spaced_inj hx hy ?_
  simpa [List.flatMap, Function.comp_def] using hc

/-! The table's keys: one per declaration, under the declaration's name, with a fingerprint that is a digest's text. -/

theorem foldl_keys (T : List TypeDecl) : (acc : Array DeclKey) →
    (T.foldl (fun ks d => ks.push (keyOf ks d)) acc).toList.map (·.name) = acc.toList.map (·.name) ++ T.map (·.name) ∧
      ∀ k ∈ (T.foldl (fun ks d => ks.push (keyOf ks d)) acc).toList, k ∈ acc.toList ∨ ∃ b, k.fingerprint = Sha256.hex b := by
  induction T with
  | nil => intro acc; exact ⟨by simp, fun k hk => .inl (by simpa using hk)⟩
  | cons d T ih =>
    intro acc
    obtain ⟨h1, h2⟩ := ih (acc.push (keyOf acc d))
    refine ⟨by simpa [keyOf] using h1, fun k hk => ?_⟩
    rcases h2 k hk with hk | hk
    · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hk
      rcases hk with hk | rfl
      · exact .inl hk
      · exact .inr ⟨_, rfl⟩
    · exact .inr hk

theorem declKeys_name (T : TypeTable) (i : Nat) : (declKeys T.toList)[i]?.map (·.name) = T.decls[i]?.map (·.name) := by
  have h := congrArg (·[i]?) (foldl_keys T.toList #[]).1
  simpa [declKeys] using h

theorem declKeys_fingerprint {T : TypeTable} {k : DeclKey} (hk : k ∈ (declKeys T.toList).toList) :
    ' ' ∉ k.fingerprint.toList := by
  rcases (foldl_keys T.toList #[]).2 k hk with hk | ⟨b, hb⟩
  · simp at hk
  · rw [hb]; exact Sha256.space_not_mem_hex b

theorem keyWords_of {T : TypeTable} {i : Nat} (hi : i < T.size) :
    ∃ k, (declKeys T.toList)[i]? = some k ∧ k.name = T.decls[i].name ∧ keyWords (declKeys T.toList) i = [k.name, k.fingerprint] ∧
      k ∈ (declKeys T.toList).toList := by
  have h := declKeys_name T i
  rw [Array.getElem?_eq_getElem hi] at h
  cases hk : (declKeys T.toList)[i]? with
  | none => rw [hk] at h; cases h
  | some k =>
    rw [hk] at h
    exact ⟨k, rfl, Option.some.inj h, by simp [keyWords, hk], Array.mem_toList_iff.2 (Array.mem_of_getElem? hk)⟩

/-! Words name a type: on a checked table, a type's words are a prefix of another's only where the types are the same. -/

section
variable {T : TypeTable} (hT : TableOk T.toList)

theorem declOk_parts {t : Ty} (h : declOk T.toList t = true) : ∀ u ∈ t.head.parts, declOk T.toList u = true := by
  intro u hu
  match t with
  | .point .day | .point .ms | .int | .str | .bool | .span | .id | .param _ => simp [Ty.head, TyHead.parts] at hu
  | .list a | .bag a => simp [Ty.head, TyHead.parts] at hu; subst hu; simpa [declOk] using h
  | .table k v =>
    simp [Ty.head, TyHead.parts] at hu
    simp [declOk] at h
    rcases hu with rfl | rfl
    · exact h.1
    · exact h.2
  | .tuple ts | .dsl _ ts => simp only [Ty.head, TyHead.parts] at hu; simp only [declOk, declOks_iff] at h; exact h u hu
  | .adt i a => simp only [Ty.head, TyHead.parts] at hu; exact (declOk_adt.1 h).2 u hu
  | .fn ps r =>
    simp only [Ty.head, TyHead.parts, List.mem_cons] at hu
    simp only [declOk, Bool.and_eq_true, declOks_iff] at h
    rcases hu with rfl | hu
    · exact h.2
    · exact h.1 u hu

theorem words_first (ks : Array DeclKey) (t : Ty) : ∃ w rest, words ks t = w :: rest ∧ w ≠ "." := by
  rw [words_eq]
  split <;> exact ⟨_, _, rfl, by decide⟩

theorem toString_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have h := congrArg String.toList h
  simp only [Nat.toString_eq_repr, Nat.toList_repr] at h
  rw [← Nat.ofDigitChars_ten_toDigits (n := a), h, Nat.ofDigitChars_ten_toDigits]

theorem words_list (P : List Ty)
    (ih : ∀ x ∈ P, ∀ y r r', declOk T.toList x = true → declOk T.toList y = true →
      words (declKeys T.toList) x ++ r = words (declKeys T.toList) y ++ r' → x = y ∧ r = r') :
    ∀ (a b : List Ty) (r r' : List String), (∀ x ∈ a, x ∈ P) → (∀ x ∈ a, declOk T.toList x = true) →
      (∀ y ∈ b, declOk T.toList y = true) →
      a.flatMap (words (declKeys T.toList)) ++ "." :: r = b.flatMap (words (declKeys T.toList)) ++ "." :: r' → a = b ∧ r = r'
  | [], [], _, _, _, _, _, h => by simpa using h
  | [], y :: b, _, _, _, _, _, h => by
    obtain ⟨w, rest, hw, hne⟩ := words_first (declKeys T.toList) y
    simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, hw, List.cons_append, List.append_assoc,
      List.cons.injEq] at h
    exact absurd h.1.symm hne
  | x :: a, [], _, _, _, _, _, h => by
    obtain ⟨w, rest, hw, hne⟩ := words_first (declKeys T.toList) x
    simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, hw, List.cons_append, List.append_assoc,
      List.cons.injEq] at h
    exact absurd h.1 hne
  | x :: a, y :: b, r, r', hP, hx, hy, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨rfl, h'⟩ := ih x (hP x List.mem_cons_self) y _ _ (hx x List.mem_cons_self) (hy y List.mem_cons_self) h
    obtain ⟨rfl, rfl⟩ := words_list P ih a b r r' (fun z hz => hP z (List.mem_cons_of_mem _ hz))
      (fun z hz => hx z (List.mem_cons_of_mem _ hz)) (fun z hz => hy z (List.mem_cons_of_mem _ hz)) h'
    exact ⟨rfl, rfl⟩

theorem adt_of_head {t : Ty} {i : Nat} {a : List Ty} (h : t.head = .decl i a) : t = .adt i a := by
  match t with
  | .adt _ _ => simp only [Ty.head, TyHead.decl.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | .int | .str | .bool | .list _ | .bag _ | .table _ _ | .point .day | .point .ms | .span | .id | .dsl .. | .tuple _
  | .fn .. | .param _ => simp [Ty.head] at h

theorem tuple_of_head {t : Ty} {a : List Ty} (h : t.head = .tuple a) : t = .tuple a := by
  match t with
  | .tuple _ => simp only [Ty.head, TyHead.tuple.injEq] at h; rw [h]
  | .int | .str | .bool | .list _ | .bag _ | .table _ _ | .point .day | .point .ms | .span | .id | .dsl .. | .adt ..
  | .fn .. | .param _ => simp [Ty.head] at h

theorem fn_of_head {t : Ty} {ps : List Ty} {r : Ty} (h : t.head = .fn ps r) : t = .fn ps r := by
  match t with
  | .fn _ _ => simp only [Ty.head, TyHead.fn.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | .int | .str | .bool | .list _ | .bag _ | .table _ _ | .point .day | .point .ms | .span | .id | .dsl .. | .adt ..
  | .tuple _ | .param _ => simp [Ty.head] at h

theorem param_of_head {t : Ty} {k : Nat} (h : t.head = .param k) : t = .param k := by
  match t with
  | .param _ => simp only [Ty.head, TyHead.param.injEq] at h; rw [h]
  | .int | .str | .bool | .list _ | .bag _ | .table _ _ | .point .day | .point .ms | .span | .id | .dsl .. | .adt ..
  | .tuple _ | .fn .. => simp [Ty.head] at h

include hT in
/-- A type's words followed by more words fix the type and the rest. -/
theorem words_inj : ∀ (N : Nat) (t u : Ty) (r r' : List String), sizeOf t < N → declOk T.toList t = true →
    declOk T.toList u = true → words (declKeys T.toList) t ++ r = words (declKeys T.toList) u ++ r' → t = u ∧ r = r'
  | 0, _, _, _, _, hN, _, _, _ => absurd hN (Nat.not_lt_zero _)
  | N + 1, t, u, r, r', hN, ht, hu, h => by
    have ih : ∀ x ∈ t.head.parts, ∀ y r r', declOk T.toList x = true → declOk T.toList y = true →
        words (declKeys T.toList) x ++ r = words (declKeys T.toList) y ++ r' → x = y ∧ r = r' :=
      fun x hx y r r' hx' hy' h => words_inj N x y r r' (by have := Ty.sizeOf_head t x hx; omega) hx' hy' h
    have hpt := declOk_parts ht
    have hpu := declOk_parts hu
    rw [words_eq t, words_eq u] at h
    split at h <;> rename_i ht' <;> split at h <;> rename_i hu' <;>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at h <;>
      (try exact absurd h.1 (by decide))
    · -- named, named
      obtain ⟨-, rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := words_list _ ih _ _ r r' (fun x hx => by rw [ht']; exact hx)
        (fun x hx => hpt x (by rw [ht']; exact hx)) (fun x hx => hpu x (by rw [hu']; exact hx)) h
      exact ⟨by rw [← fromNamed_head ht', ← fromNamed_head hu'], rfl⟩
    · -- decl, decl
      have e1 := adt_of_head ht'
      have e2 := adt_of_head hu'
      subst e1 e2
      obtain ⟨⟨d, hd, -⟩, -⟩ := declOk_adt.1 ht
      obtain ⟨⟨e, he, -⟩, -⟩ := declOk_adt.1 hu
      have hi := (List.getElem?_eq_some_iff.1 hd).1
      have hj := (List.getElem?_eq_some_iff.1 he).1
      obtain ⟨k, -, hkn, hkw, -⟩ := keyWords_of hi
      obtain ⟨k', -, hkn', hkw', -⟩ := keyWords_of hj
      rw [hkw, hkw'] at h
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨-, hn, -, h⟩ := h
      have hij := hT.name_inj hi hj (by rw [← hkn, ← hkn', hn])
      subst hij
      obtain ⟨rfl, rfl⟩ := words_list _ ih _ _ r r' (fun x hx => by rw [ht']; exact hx)
        (fun x hx => hpt x (by rw [ht']; exact hx)) (fun x hx => hpu x (by rw [hu']; exact hx)) h
      exact ⟨rfl, rfl⟩
    · -- tuple, tuple
      obtain ⟨-, h⟩ := h
      obtain ⟨rfl, rfl⟩ := words_list _ ih _ _ r r' (fun x hx => by rw [ht']; exact hx)
        (fun x hx => hpt x (by rw [ht']; exact hx)) (fun x hx => hpu x (by rw [hu']; exact hx)) h
      exact ⟨by rw [tuple_of_head ht', tuple_of_head hu'], rfl⟩
    · -- fn, fn
      obtain ⟨-, h⟩ := h
      have e1 := fn_of_head ht'
      have e2 := fn_of_head hu'
      subst e1 e2
      obtain ⟨rfl, h2⟩ := words_list _ ih _ _ _ _ (fun x hx => by rw [ht']; exact List.mem_cons_of_mem _ hx)
        (fun x hx => hpt x (by rw [ht']; exact List.mem_cons_of_mem _ hx))
        (fun x hx => hpu x (by rw [hu']; exact List.mem_cons_of_mem _ hx)) h
      obtain ⟨rfl, rfl⟩ := ih _ (by rw [ht']; exact List.mem_cons_self) _ r r' (hpt _ (by rw [ht']; exact List.mem_cons_self))
        (hpu _ (by rw [hu']; exact List.mem_cons_self)) (by simpa using h2)
      exact ⟨rfl, rfl⟩
    · -- param, param
      obtain ⟨-, hk, rfl⟩ := h
      exact ⟨by rw [param_of_head ht', param_of_head hu', toString_inj hk], rfl⟩

include hT in
theorem words_space : ∀ (N : Nat) (t : Ty), sizeOf t < N → declOk T.toList t = true →
    ∀ w ∈ words (declKeys T.toList) t, ' ' ∉ w.toList
  | 0, _, hN, _ => absurd hN (Nat.not_lt_zero _)
  | N + 1, t, hN, ht => by
    have ih : ∀ x ∈ t.head.parts, ∀ w ∈ words (declKeys T.toList) x, ' ' ∉ w.toList :=
      fun x hx => words_space N x (by have := Ty.sizeOf_head t x hx; omega) (declOk_parts ht x hx)
    have hs : ∀ (a : List Ty), (∀ x ∈ a, x ∈ t.head.parts) → ∀ w,
        (w ∈ a.flatMap (words (declKeys T.toList)) ∨ w = ".") → ' ' ∉ w.toList := fun a ha w hw => by
      rcases hw with hw | rfl
      · obtain ⟨x, hx, hw⟩ := List.mem_flatMap.1 hw
        exact ih x (ha x hx) w hw
      · decide
    rw [words_eq]
    split <;> rename_i hh <;> intro w hw <;>
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, or_assoc] at hw
    · rcases hw with rfl | rfl | hw
      · decide
      · have : ∀ n ∈ namedNames, ' ' ∉ n.toList := by decide
        exact this _ (named_mem hh)
      · exact hs _ (fun x hx => by rw [hh]; exact hx) w hw
    · rename_i i a
      have e1 := adt_of_head hh
      subst e1
      obtain ⟨⟨d, hd, -⟩, -⟩ := declOk_adt.1 ht
      have hi : i < T.size := (List.getElem?_eq_some_iff.1 hd).1
      obtain ⟨k, -, hkn, hkw, hkm⟩ := keyWords_of hi
      rw [hkw] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hw
      rcases hw with rfl | rfl | rfl | hw
      · decide
      · rw [hkn]
        rcases hT.named _ (List.getElem_mem hi) with hp | ⟨hq, -, -⟩
        · have : ∀ d ∈ prelude, ' ' ∉ d.name.toList := by
            intro d hd
            simp only [prelude, List.mem_map] at hd
            obtain ⟨p, -, rfl⟩ := hd
            cases p <;> decide
          exact this _ hp
        · simp only [Elab.qualifiedName, Bool.and_eq_true, List.all_eq_true] at hq
          intro hm
          have := hq.2 _ hm
          simp at this
      · exact declKeys_fingerprint hkm
      · exact hs _ (fun x hx => by rw [hh]; exact hx) w hw
    · rcases hw with rfl | hw
      · decide
      · exact hs _ (fun x hx => by rw [hh]; exact hx) w hw
    · rename_i ps rt
      rcases hw with rfl | hw | rfl | hw
      · decide
      · exact hs _ (fun x hx => by rw [hh]; exact List.mem_cons_of_mem _ hx) w (.inl hw)
      · decide
      · exact ih rt (by rw [hh]; exact List.mem_cons_self) w hw
    · rename_i k
      rcases hw with rfl | rfl
      · decide
      · intro hm
        simp only [Nat.toString_eq_repr, Nat.toList_repr] at hm
        have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm
        simp at this

include hT in
/-- Type text names a type: on a checked table, two types whose text is the same are the same type. -/
theorem ty_inj {t u : Ty} (ht : declOk T.toList t = true) (hu : declOk T.toList u = true)
    (h : Canonical.ty (declKeys T.toList) t "" = Canonical.ty (declKeys T.toList) u "") : t = u := by
  have hw := render_inj (words_space hT _ t (Nat.lt_succ_self _) ht) (words_space hT _ u (Nat.lt_succ_self _) hu) h
  exact (words_inj hT _ t u [] [] (Nat.lt_succ_self _) ht hu (by simpa using hw)).1

end

end Tazuna.Ir.TypeText
