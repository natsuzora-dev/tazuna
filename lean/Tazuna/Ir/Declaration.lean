import Tazuna.Ir.TyWithin

/-! A declaration of a type, and lists of them in which each names only types before it. -/

namespace Tazuna.Ir

structure Declaration where
  name : DeclaredName
  decl : TypeDecl

namespace Declaration

/-- `N` with the name of `d`. -/
def adding (N : DeclaredName → Bool) (d : Declaration) : DeclaredName → Bool := fun n => N n || d.name == n

/-- After declarations with the names `N`, each of the list has a new name and its fields name only types before it, so no
type contains itself and the declarations' meanings build one after another. -/
def Ordered (N : DeclaredName → Bool) : List Declaration → Prop
  | [] => True
  | d :: ds => N d.name = false ∧ d.decl.within N = true ∧ Ordered (d.adding N) ds

/-- Whether a declaration of the list has the name. -/
def names (l : List Declaration) (n : DeclaredName) : Bool := l.any (·.name == n)

theorem names_append {l : List Declaration} {d : Declaration} : names (l ++ [d]) = d.adding (names l) := by
  funext n; simp [names, adding]

theorem adding_names {N : DeclaredName → Bool} {d : Declaration} {ds : List Declaration} (n : DeclaredName) :
    (N n || names (d :: ds) n) = (d.adding N n || names ds n) := by
  simp [names, adding, Bool.or_assoc]

theorem within_of_ordered' {N : DeclaredName → Bool} : {l : List Declaration} → Ordered N l →
    ∀ d ∈ l, d.decl.within (fun n => N n || names l n) = true
  | e :: l, h, d, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact TypeDecl.within_mono (fun n hn => by simp [hn]) h.2.1
    · exact TypeDecl.within_mono (fun n hn => by rw [adding_names]; exact hn) (within_of_ordered' h.2.2 d hd)

/-- Each declaration's fields name only types of the list. -/
theorem within_of_ordered {l : List Declaration} (h : Ordered (fun _ => false) l) :
    ∀ d ∈ l, d.decl.within (names l) = true := fun d hd => by simpa using within_of_ordered' h d hd

theorem ordered_append' {d : Declaration} : {N : DeclaredName → Bool} → {l : List Declaration} → Ordered N l →
    (N d.name || names l d.name) = false → d.decl.within (fun n => N n || names l n) = true → Ordered N (l ++ [d])
  | N, [], _, hf, hd => by simpa [Ordered, names] using And.intro hf hd
  | N, e :: l, h, hf, hd => ⟨h.1, h.2.1, ordered_append' h.2.2 (by rwa [adding_names] at hf)
      (TypeDecl.within_mono (fun n hn => by rwa [adding_names] at hn) hd)⟩

theorem ordered_append {l : List Declaration} (h : Ordered (fun _ => false) l) {d : Declaration}
    (hf : names l d.name = false) (hd : d.decl.within (names l) = true) : Ordered (fun _ => false) (l ++ [d]) :=
  ordered_append' h (by simpa using hf) (by simpa using hd)

/-- The declaration of the name `n` among `l`. -/
def find (l : List Declaration) (n : DeclaredName) : Option TypeDecl := (l.find? (·.name == n)).map (·.decl)

theorem find_append {l : List Declaration} {d : Declaration} (hf : names l d.name = false) (n : DeclaredName) :
    find (l ++ [d]) n = if d.name == n then some d.decl else find l n := by
  simp only [find, List.find?_append]
  by_cases h : d.name = n
  · subst h
    have : l.find? (·.name == d.name) = none := by simpa [names] using hf
    simp [this]
  · simp [h]

theorem find_of_mem' {N : DeclaredName → Bool} : {l : List Declaration} → Ordered N l → ∀ d ∈ l, N d.name = false ∧
    find l d.name = some d.decl
  | e :: l, h, d, hd => by
    rcases List.mem_cons.1 hd with rfl | hd
    · exact ⟨h.1, by simp [find]⟩
    · obtain ⟨hn, hd⟩ := find_of_mem' h.2.2 d hd
      simp only [adding, Bool.or_eq_false_iff] at hn
      refine ⟨hn.1, ?_⟩
      simp only [find, List.find?_cons, hn.2] at hd ⊢; exact hd

theorem find_of_mem {l : List Declaration} (h : Ordered (fun _ => false) l) {d : Declaration} (hd : d ∈ l) :
    find l d.name = some d.decl := (find_of_mem' h d hd).2

end Declaration

/-- The wire keys of a variant's fields: a labelled field's label, a positional field's place. -/
def labelKeys (ls : List (Option String)) : List String :=
  ls.zipIdx.map fun
    | (some l, _) => l
    | (none, k) => toString k

/-- A declaration's variants have distinct names and distinct atoms, and each variant's fields distinct labels: a
value's wire form and the canonical order of its values rest on it. A table holds it of each declaration
(`TypeTable.distinct`), checked once when the declaration is added. -/
def TypeDecl.Distinct (d : TypeDecl) : Prop :=
  (d.variants.map (·.name)).Nodup ∧ (d.variants.map (atomName ·.name)).Nodup ∧
    ∀ v ∈ d.variants, (labelKeys v.labels).Nodup

instance (d : TypeDecl) : Decidable d.Distinct := by unfold TypeDecl.Distinct; infer_instance

/-- A declaration a table with the names `N` can be extended by, with what the table holds of each, checked once when it
is made (`TypeTable.push`): its name is new, and its fields name only types the table has. -/
structure CheckedDecl (N : DeclaredName → Bool) extends Declaration where
  fresh : N name = false
  distinct : decl.Distinct
  params : decl.paramsBelow = true
  within : decl.within N = true

theorem Char.isUpper_of_isDigit {c : Char} (h : c.isDigit = true) : c.isUpper = false := by
  simp only [Char.isDigit, Char.isUpper, Bool.and_eq_true, decide_eq_true_eq] at *
  rw [Bool.eq_false_iff]; intro h2; simp only [decide_eq_true_eq] at h2
  rcases h with ⟨h1, h3⟩; rcases h2 with ⟨h4, h5⟩
  revert h1 h3 h4 h5; simp only [UInt32.le_iff_toNat_le]; simp; omega

theorem toString_inj {a b : Nat} (h : toString a = toString b) : a = b := by
  have h := congrArg String.toList h
  simp only [Nat.toString_eq_repr, Nat.toList_repr] at h
  rw [← Nat.ofDigitChars_ten_toDigits (n := a), h, Nat.ofDigitChars_ten_toDigits]

theorem digits_isDigit (k : Nat) : ∀ c ∈ (toString k).toList, c.isDigit = true := by
  intro c hc
  simp only [Nat.toString_eq_repr, Nat.toList_repr] at hc
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

theorem atomName_go_lower : (b : Bool) → (l r : List Char) → (∀ c ∈ l, c.isUpper = false) →
    atomName.go b (l ++ r) = l ++ atomName.go (b && l.isEmpty) r
  | b, [], r, _ => by simp
  | b, c :: l, r, h => by
    simp only [List.cons_append, atomName.go, h c List.mem_cons_self, Bool.false_eq_true, ↓reduceIte,
      List.isEmpty_cons, Bool.and_false]
    rw [atomName_go_lower false l r (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

/-- Two lists that agree from a character on agree before it, where neither holds it before. -/
theorem append_sep {c : Char} : (l l' r r' : List Char) → c ∉ l → c ∉ l' → l ++ c :: r = l' ++ c :: r' → l = l'
  | [], [], _, _, _, _, _ => rfl
  | [], x :: l', _, _, _, h', h => by simp at h; exact absurd (h.1 ▸ List.mem_cons_self) h'
  | x :: l, [], _, _, h, _, e => by simp at e; exact absurd (e.1 ▸ List.mem_cons_self) h
  | x :: l, y :: l', r, r', h, h', e => by
    simp only [List.cons_append, List.cons.injEq] at e
    rw [e.1, append_sep l l' r r' (fun hm => h (List.mem_cons_of_mem _ hm)) (fun hm => h' (List.mem_cons_of_mem _ hm)) e.2]

theorem under_not_digit (k : Nat) : '_' ∉ (toString k).toList := fun h => by
  have := digits_isDigit k _ h; revert this; decide

/-- The name `P<k>_<n>`: distinct for distinct `k` (`indexedName_inj`), and so is its atom (`atomName_indexedName_inj`),
whatever `n` is. -/
def indexedName (k : Nat) (n : String) : String := "P" ++ toString k ++ "_" ++ n

theorem indexedName_toList (k : Nat) (n : String) : (indexedName k n).toList = 'P' :: (toString k).toList ++ '_' :: n.toList := by
  simp [indexedName, String.toList_append]

theorem indexedName_inj {k k' : Nat} {n n' : String} (h : indexedName k n = indexedName k' n') : k = k' := by
  have h := congrArg String.toList h
  rw [indexedName_toList, indexedName_toList, List.cons_append, List.cons_append, List.cons.injEq] at h
  exact toString_inj (String.toList_inj.1 (append_sep _ _ _ _ (under_not_digit k) (under_not_digit k') h.2))

theorem atom_indexedName (k : Nat) (n : String) :
    atomName (indexedName k n) = String.ofList ('p' :: (toString k).toList ++ '_' :: atomName.go false n.toList) := by
  rw [atomName, indexedName_toList, List.cons_append]
  congr 1
  simp only [atomName.go, show 'P'.isUpper = true by decide, ↓reduceIte]
  rw [atomName_go_lower false _ _ (fun c hc => Char.isUpper_of_isDigit (digits_isDigit k c hc))]
  simp [atomName.go, show '_'.isUpper = false by decide, show 'P'.toLower = 'p' by decide]

theorem atom_indexedName_inj {k k' : Nat} {n n' : String} (h : atomName (indexedName k n) = atomName (indexedName k' n')) : k = k' := by
  rw [atom_indexedName, atom_indexedName] at h
  have h := congrArg String.toList h
  simp only [String.toList_ofList, List.cons_append, List.cons.injEq, true_and] at h
  exact toString_inj (String.toList_inj.1 (append_sep _ _ _ _ (under_not_digit k) (under_not_digit k') h))

theorem mem_mapIdx' {α β : Type} {g : Nat → α → β} {l : List α} {b : β} (h : b ∈ l.mapIdx g) :
    ∃ i a, a ∈ l ∧ b = g i a := by
  rw [List.mem_mapIdx] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, l[i], List.getElem_mem hi, rfl⟩

theorem nodup_mapIdx {α β : Type} : {g : Nat → α → β} → (∀ i j a b, g i a = g j b → i = j) → (l : List α) →
    (l.mapIdx g).Nodup
  | _, _, [] => List.nodup_nil
  | g, hg, a :: l => by
    rw [List.mapIdx_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_mapIdx (fun i j a b h => by have := hg _ _ _ _ h; omega) l⟩
    obtain ⟨i, b, -, e⟩ := mem_mapIdx' hm
    have := hg _ _ _ _ e; omega

theorem map_mapIdx' {α β γ : Type} (g : Nat → α → β) (f : β → γ) : (l : List α) →
    (l.mapIdx g).map f = l.mapIdx fun i a => f (g i a)
  | [] => rfl
  | a :: l => by simp [List.mapIdx_cons, map_mapIdx' _ f l]

theorem labelKeys_none (n : Nat) : labelKeys (List.replicate n none) = (List.range n).map toString := by
  apply List.ext_getElem <;> simp [labelKeys]

end Tazuna.Ir
