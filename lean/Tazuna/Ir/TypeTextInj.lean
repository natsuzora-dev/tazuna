import Tazuna.Ir.Canonical
import Tazuna.Ir.Table

/-! Type text names a type: two types whose text is the same are the same type. A declared type's
words are its name, which tells it, and its fingerprint, so equal text also means equal declarations across tables but
for a hash collision. -/

namespace Tazuna.Ir.TypeText

section
variable {F : Fingerprints}

theorem flatMap_attach_words (t : Ty) (a : List Ty) (h : ∀ u ∈ a, sizeOf u < sizeOf t) :
    a.attach.flatMap (fun x => words F x.1) = a.flatMap (words F) := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    congr 1
    exact ih (fun u hu => h u (List.mem_cons_of_mem _ hu)) ▸ by simp

theorem words_eq (t : Ty) : words F t = match t.head with
    | .named n a => "named" :: n :: (a.flatMap (words F) ++ ["."])
    | .decl i a => "adt" :: nameWords F i ++ (a.flatMap (words F) ++ ["."])
    | .tuple a => "tuple" :: (a.flatMap (words F) ++ ["."])
    | .fn ps r => "fn" :: (ps.flatMap (words F) ++ ["."]) ++ words F r
    | .param k => ["param", toString k] := by
  rw [words]
  split <;> rename_i hh <;> simp only [hh] <;>
    rw [flatMap_attach_words t _ (fun u hu => Ty.sizeOf_head t u (by rw [hh]; first | exact hu | exact List.mem_cons_of_mem _ hu))]

end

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

section
variable {F : Fingerprints}

theorem nameWords_eq (F : Fingerprints) : (n : TypeName) → ∃ w, nameWords F n = [n.text, w]
  | .prelude _ => ⟨_, rfl⟩
  | .declared _ => ⟨_, rfl⟩

theorem words_first (F : Fingerprints) (t : Ty) : ∃ w rest, words F t = w :: rest ∧ w ≠ "." := by
  rw [words_eq]
  split <;> exact ⟨_, _, rfl, by decide⟩

theorem words_list (P : List Ty) (ih : ∀ x ∈ P, ∀ y r r', words F x ++ r = words F y ++ r' → x = y ∧ r = r') :
    ∀ (a b : List Ty) (r r' : List String), (∀ x ∈ a, x ∈ P) →
      a.flatMap (words F) ++ "." :: r = b.flatMap (words F) ++ "." :: r' → a = b ∧ r = r'
  | [], [], _, _, _, h => by simpa using h
  | [], y :: b, _, _, _, h => by
    obtain ⟨w, rest, hw, hne⟩ := words_first F y
    simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, hw, List.cons_append, List.append_assoc,
      List.cons.injEq] at h
    exact absurd h.1.symm hne
  | x :: a, [], _, _, _, h => by
    obtain ⟨w, rest, hw, hne⟩ := words_first F x
    simp only [List.flatMap_nil, List.nil_append, List.flatMap_cons, hw, List.cons_append, List.append_assoc,
      List.cons.injEq] at h
    exact absurd h.1 hne
  | x :: a, y :: b, r, r', hP, h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨rfl, h'⟩ := ih x (hP x List.mem_cons_self) y _ _ h
    obtain ⟨rfl, rfl⟩ := words_list P ih a b r r' (fun z hz => hP z (List.mem_cons_of_mem _ hz)) h'
    exact ⟨rfl, rfl⟩

def namedNames : List String :=
  ["Int", "String", "Bool", "List"] ++ [Opaque.bag, .table, .date, .duration, .instant, .id].map (·.type.qualified) ++
    Dsl.all.map (DslModule.tazuna.name ++ "." ++ ·.name)

theorem named_mem : {t : Ty} → {n : String} → {args : List Ty} → t.head = .named n args → n ∈ namedNames
  | .int, _, _, h | .str, _, _, h | .bool, _, _, h | .list _, _, _, h | .bag _, _, _, h | .table _ _, _, _, h
  | .point .day, _, _, h | .point .ms, _, _, h | .span, _, _, h | .id, _, _, h => by cases h; decide
  | .dsl k _, _, _, h => by cases h; simp [namedNames, Dsl.mem_all]
  | .adt .., _, _, h | .tuple _, _, _, h | .fn .., _, _, h | .param _, _, _, h => by cases h

/-- The type a built-in type's name and arguments give. -/
def fromNamed (n : String) (a : List Ty) : Ty :=
  if n = "Int" then .int else if n = "String" then .str else if n = "Bool" then .bool
  else if n = Opaque.date.type.qualified then .point .day else if n = Opaque.instant.type.qualified then .point .ms
  else if n = Opaque.duration.type.qualified then .span else if n = Opaque.id.type.qualified then .id
  else match a with
    | [t] => if n = "List" then .list t else if n = Opaque.bag.type.qualified then .bag t
      else match Dsl.all.find? (DslModule.tazuna.name ++ "." ++ ·.name == n) with
        | some k => .dsl k a
        | none => .int
    | [k, v] => if n = Opaque.table.type.qualified then .table k v
      else match Dsl.all.find? (DslModule.tazuna.name ++ "." ++ ·.name == n) with
        | some k => .dsl k a
        | none => .int
    | _ => match Dsl.all.find? (DslModule.tazuna.name ++ "." ++ ·.name == n) with
        | some k => .dsl k a
        | none => .int

theorem fromNamed_head : {t : Ty} → {n : String} → {a : List Ty} → t.head = .named n a → fromNamed n a = t
  | .int, _, _, h | .str, _, _, h | .bool, _, _, h | .list _, _, _, h | .bag _, _, _, h | .table _ _, _, _, h
  | .point .day, _, _, h | .point .ms, _, _, h | .span, _, _, h | .id, _, _, h => by cases h; rfl
  | .dsl k a, _, _, h => by
    cases h
    have hf : ∀ k : Dsl, Dsl.all.find? (DslModule.tazuna.name ++ "." ++ ·.name == DslModule.tazuna.name ++ "." ++ k.name)
        = some k := by intro k; cases k <;> rfl
    have hne : ∀ k : Dsl, DslModule.tazuna.name ++ "." ++ k.name ∉ ["Int", "String", "Bool", "List",
        Opaque.date.type.qualified, Opaque.instant.type.qualified, Opaque.duration.type.qualified,
        Opaque.id.type.qualified, Opaque.bag.type.qualified, Opaque.table.type.qualified] := by
      intro k; cases k <;> decide
    have := hne k
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := this
    unfold fromNamed
    rcases a with _ | ⟨x, _ | ⟨y, _ | ⟨z, a⟩⟩⟩ <;> simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hf k]
  | .adt .., _, _, h | .tuple _, _, _, h | .fn .., _, _, h | .param _, _, _, h => by cases h

theorem adt_of_head {t : Ty} {n : TypeName} {a : List Ty} (h : t.head = .decl n a) : t = .adt n a := by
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

/-- A type's words followed by more words fix the type and the rest. -/
theorem words_inj : ∀ (N : Nat) (t u : Ty) (r r' : List String), sizeOf t < N →
    words F t ++ r = words F u ++ r' → t = u ∧ r = r'
  | 0, _, _, _, _, hN, _ => absurd hN (Nat.not_lt_zero _)
  | N + 1, t, u, r, r', hN, h => by
    have ih : ∀ x ∈ t.head.parts, ∀ y r r', words F x ++ r = words F y ++ r' → x = y ∧ r = r' :=
      fun x hx y r r' h => words_inj N x y r r' (by have := Ty.sizeOf_head t x hx; omega) h
    rw [words_eq t, words_eq u] at h
    split at h <;> rename_i ht' <;> split at h <;> rename_i hu' <;>
      simp only [List.cons_append, List.append_assoc, List.cons.injEq] at h <;>
      (try exact absurd h.1 (by decide))
    · obtain ⟨-, rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := words_list _ ih _ _ r r' (fun x hx => by rw [ht']; exact hx) h
      exact ⟨by rw [← fromNamed_head ht', ← fromNamed_head hu'], rfl⟩
    · rename_i m _ _ n _
      have e1 := adt_of_head ht'
      have e2 := adt_of_head hu'
      subst e1 e2
      obtain ⟨w, hw⟩ := nameWords_eq F m
      obtain ⟨w', hw'⟩ := nameWords_eq F n
      rw [hw, hw'] at h
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨-, hn, -, h⟩ := h
      obtain rfl := TypeName.text_inj hn
      obtain ⟨rfl, rfl⟩ := words_list _ ih _ _ r r' (fun x hx => by rw [ht']; exact hx) h
      exact ⟨rfl, rfl⟩
    · obtain ⟨-, h⟩ := h
      obtain ⟨rfl, rfl⟩ := words_list _ ih _ _ r r' (fun x hx => by rw [ht']; exact hx) h
      exact ⟨by rw [tuple_of_head ht', tuple_of_head hu'], rfl⟩
    · obtain ⟨-, h⟩ := h
      have e1 := fn_of_head ht'
      have e2 := fn_of_head hu'
      subst e1 e2
      obtain ⟨rfl, h2⟩ := words_list _ ih _ _ _ _ (fun x hx => by rw [ht']; exact List.mem_cons_of_mem _ hx) h
      obtain ⟨rfl, rfl⟩ := ih _ (by rw [ht']; exact List.mem_cons_self) _ r r' (by simpa using h2)
      exact ⟨rfl, rfl⟩
    · obtain ⟨-, hk, rfl⟩ := h
      exact ⟨by rw [param_of_head ht', param_of_head hu', toString_inj hk], rfl⟩

theorem TypeName.space_not_mem (n : TypeName) : ' ' ∉ n.text.toList := by
  match n with
  | .prelude p => cases p <;> decide
  | .declared .pending => decide
  | .declared (.spec n) =>
    have hq := n.qualified
    simp only [qualifiedName, Bool.and_eq_true, List.all_eq_true] at hq
    intro hm
    have := hq.2 _ hm
    simp at this

theorem words_space (hF : ∀ n, ' ' ∉ (F n).toList) : ∀ (N : Nat) (t : Ty), sizeOf t < N →
    ∀ w ∈ words F t, ' ' ∉ w.toList
  | 0, _, hN => absurd hN (Nat.not_lt_zero _)
  | N + 1, t, hN => by
    have ih : ∀ x ∈ t.head.parts, ∀ w ∈ words F x, ' ' ∉ w.toList :=
      fun x hx => words_space hF N x (by have := Ty.sizeOf_head t x hx; omega)
    have hs : ∀ (a : List Ty), (∀ x ∈ a, x ∈ t.head.parts) → ∀ w,
        (w ∈ a.flatMap (words F) ∨ w = ".") → ' ' ∉ w.toList := fun a ha w hw => by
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
    · rename_i n a
      rcases hw with rfl | hw | hw
      · decide
      · cases n with
        | prelude p =>
          simp only [nameWords, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact TypeName.space_not_mem (.prelude p)
          · decide
        | declared n =>
          simp only [nameWords, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact TypeName.space_not_mem (.declared n)
          · exact hF n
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

theorem fingerprintsFrom_space : (ds : List Declaration) → {F : Fingerprints} → (∀ n, ' ' ∉ (F n).toList) →
    ∀ n, ' ' ∉ (fingerprintsFrom F ds n).toList
  | [], _, h => h
  | _ :: ds, _, h => fingerprintsFrom_space ds fun n => by
    split
    · exact Sha256.space_not_mem_hex _
    · exact h n

theorem fingerprint_space (T : TypeTable) (n : DeclaredName) : ' ' ∉ (T.fingerprint n).toList := by
  rw [T.fingerprint_eq]; exact fingerprintsFrom_space _ (fun _ => by decide) n

/-- Type text names a type: two types whose text is the same are the same type. -/
theorem ty_inj {T : TypeTable} {t u : Ty} (h : Canonical.ty T t "" = Canonical.ty T u "") :
    t = u := by
  have hF := fingerprint_space T
  have hw := render_inj (words_space hF _ t (Nat.lt_succ_self _)) (words_space hF _ u (Nat.lt_succ_self _)) h
  exact (words_inj _ t u [] [] (Nat.lt_succ_self _) (by simpa using hw)).1

end

end Tazuna.Ir.TypeText
