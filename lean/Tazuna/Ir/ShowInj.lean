import Tazuna.Ir.Table

/-! A ground type's text (`showTy`) names it: types that read alike are one type. A site names its global by the
global's name and, for an instance, its type arguments' texts, so two instances never share a name. The texts are
built from qualified names, parentheses, `, ` and ` -> `, and parentheses balance in each, so the text of a type
splits back into its head and the texts of its parts. -/

namespace Tazuna.Ir

namespace Bracket

/-- The parentheses a text opens and does not close. -/
def depth : List Char → Int
  | [] => 0
  | c :: s => (if c = '(' then 1 else if c = ')' then -1 else 0) + depth s

theorem depth_append : (a b : List Char) → depth (a ++ b) = depth a + depth b
  | [], _ => by simp [depth]
  | c :: a, b => by simp only [List.cons_append, depth, depth_append a b]; omega

/-- Every parenthesis the text closes it opened before, and it closes each it opens. -/
def Bal (s : List Char) : Prop := depth s = 0 ∧ ∀ p q, s = p ++ q → 0 ≤ depth p

/-- A text that splits back out of a list joined by `, `: balanced, nonempty, and every comma inside parentheses. -/
def Item (s : List Char) : Prop := Bal s ∧ s ≠ [] ∧ ∀ p q, s = p ++ ',' :: q → 0 < depth p

/-- A text without parentheses or commas. -/
abbrev Unpunctuated (s : List Char) : Prop := '(' ∉ s ∧ ')' ∉ s ∧ ',' ∉ s

theorem depth_noParen : {s : List Char} → '(' ∉ s → ')' ∉ s → depth s = 0
  | [], _, _ => rfl
  | c :: s, h1, h2 => by
    simp only [List.mem_cons, not_or] at h1 h2
    simp [depth, Ne.symm h1.1, Ne.symm h2.1, depth_noParen h1.2 h2.2]

theorem prefix_cases {α : Type} {a b p q : List α} (h : a ++ b = p ++ q) :
    (∃ r, p = a ++ r ∧ b = r ++ q) ∨ (∃ r, a = p ++ r ∧ q = r ++ b) := by
  rcases List.append_eq_append_iff.1 h with ⟨r, h1, h2⟩ | ⟨r, h1, h2⟩
  · exact .inl ⟨r, h1, h2⟩
  · exact .inr ⟨r, h1, h2⟩

theorem bal_noParen {s : List Char} (h1 : '(' ∉ s) (h2 : ')' ∉ s) : Bal s := by
  refine ⟨depth_noParen h1 h2, fun p q hs => ?_⟩
  subst hs
  rw [depth_noParen (fun hp => h1 (List.mem_append_left _ hp)) (fun hp => h2 (List.mem_append_left _ hp))]
  exact Int.le_refl 0

theorem bal_unpunctuated {s : List Char} (h : Unpunctuated s) : Bal s := bal_noParen h.1 h.2.1

theorem bal_append {a b : List Char} (ha : Bal a) (hb : Bal b) : Bal (a ++ b) := by
  refine ⟨by rw [depth_append, ha.1, hb.1]; rfl, fun p q h => ?_⟩
  rcases prefix_cases h with ⟨r, rfl, hr⟩ | ⟨r, rfl, -⟩
  · rw [depth_append, ha.1]; simpa using hb.2 r q hr
  · exact ha.2 p r rfl

theorem depth_prefix_close {r q : List Char} (h : r ++ q = [')']) : -1 ≤ depth r := by
  cases r with
  | nil => simp [depth]
  | cons c r =>
    simp only [List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at h
    obtain ⟨rfl, rfl, -⟩ := h
    simp [depth]

theorem bal_wrap {a : List Char} (ha : Bal a) : Bal ('(' :: (a ++ [')'])) := by
  refine ⟨by simp [depth, depth_append, ha.1], fun p q h => ?_⟩
  cases p with
  | nil => simp [depth]
  | cons c p =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rcases prefix_cases h with ⟨r, rfl, hr⟩ | ⟨r, rfl, -⟩
    · have := depth_prefix_close hr.symm
      simp only [depth, ite_true, depth_append, ha.1]; omega
    · have := ha.2 p r rfl
      simp only [depth, ite_true]; omega

/-- A balanced text followed by `)` splits there: the `)` closes nothing the text opened. -/
theorem close_inj {a b x y : List Char} (ha : Bal a) (hb : Bal b) (h : a ++ ')' :: x = b ++ ')' :: y) :
    a = b ∧ x = y := by
  rcases prefix_cases h with ⟨r, rfl, hr⟩ | ⟨r, rfl, hr⟩
  · cases r with
    | nil => simp at hr ⊢; exact hr
    | cons c r =>
      simp only [List.cons_append, List.cons.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      have := hb.2 (a ++ [')']) (r) (by simp)
      rw [depth_append, ha.1] at this
      simp [depth] at this
  · cases r with
    | nil => simp at hr ⊢; exact hr.symm
    | cons c r =>
      simp only [List.cons_append, List.cons.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      have := ha.2 (b ++ [')']) (r) (by simp)
      rw [depth_append, hb.1] at this
      simp [depth] at this

theorem intercalate_cons_eq (x : List Char) (xs : List (List Char)) :
    [',', ' '].intercalate (x :: xs) = x ++ (if xs = [] then [] else ',' :: ' ' :: [',', ' '].intercalate xs) := by
  cases xs with
  | nil => simp
  | cons y ys => simp [List.intercalate_cons_cons]

theorem bal_intercalate : (xs : List (List Char)) → (∀ x ∈ xs, Bal x) → Bal ([',', ' '].intercalate xs)
  | [], _ => bal_unpunctuated (by simp [Unpunctuated])
  | x :: xs, h => by
    rw [intercalate_cons_eq]
    refine bal_append (h x (by simp)) ?_
    split
    · exact bal_unpunctuated (by simp [Unpunctuated])
    · exact bal_append (bal_noParen (by decide) (by decide) : Bal [',', ' '])
        (bal_intercalate xs fun z hz => h z (List.mem_cons_of_mem _ hz))

/-- Two items followed by nothing or a comma are one item. -/
theorem first_item {a b s t : List Char} (ha : Item a) (hb : Item b) (h : a ++ s = b ++ t)
    (hs : s = [] ∨ s.head? = some ',') (ht : t = [] ∨ t.head? = some ',') : a = b := by
  have side : ∀ {a b s t : List Char}, Item a → Item b → a ++ s = b ++ t → (s = [] ∨ s.head? = some ',') →
      ∀ r, b = a ++ r → r = [] := by
    intro a b s t ha hb h hs r hr
    subst hr
    cases r with
    | nil => rfl
    | cons c r =>
      simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq] at h
      subst h
      rcases hs with hs | hs
      · simp at hs
      · simp only [List.head?_cons, Option.some.injEq] at hs
        subst hs
        have := hb.2.2 a r rfl
        rw [ha.1.1] at this; exact absurd this (by decide)
  rcases prefix_cases h with ⟨r, hr, -⟩ | ⟨r, hr, -⟩
  · have := side ha hb h hs r hr; subst this; simpa using hr.symm
  · have := side hb ha h.symm ht r hr; subst this; simpa using hr

/-- Texts that each split back out of `, ` are the ones joined. -/
theorem intercalate_inj : (xs ys : List (List Char)) → (∀ x ∈ xs, Item x) → (∀ y ∈ ys, Item y) →
    [',', ' '].intercalate xs = [',', ' '].intercalate ys → xs = ys
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, hy, h => by
    rw [intercalate_cons_eq] at h
    exact absurd (List.append_eq_nil_iff.1 h.symm).1 (hy y (by simp)).2.1
  | x :: xs, [], hx, _, h => by
    rw [intercalate_cons_eq] at h
    exact absurd (List.append_eq_nil_iff.1 h).1 (hx x (by simp)).2.1
  | x :: xs, y :: ys, hx, hy, h => by
    rw [intercalate_cons_eq, intercalate_cons_eq] at h
    have hxy : x = y := first_item (hx x (by simp)) (hy y (by simp)) h
      (by split <;> simp) (by split <;> simp)
    subst hxy
    rw [List.append_cancel_left_eq] at h
    have hrest : xs = ys := by
      by_cases hxs : xs = [] <;> by_cases hys : ys = [] <;> simp only [hxs, hys, ite_true, ite_false] at h
      · rw [hxs, hys]
      · cases h
      · cases h
      · simp only [List.cons.injEq, true_and] at h
        exact intercalate_inj xs ys (fun z hz => hx z (List.mem_cons_of_mem _ hz))
          (fun z hz => hy z (List.mem_cons_of_mem _ hz)) h
    rw [hrest]

end Bracket

open Bracket

theorem item_wrap {n L : List Char} (hn : Unpunctuated n) (hL : Bal L) : Item (n ++ '(' :: (L ++ [')'])) := by
  refine ⟨bal_append (bal_unpunctuated hn) (bal_wrap hL), by simp, fun p q h => ?_⟩
  rcases prefix_cases h with ⟨r, rfl, hr⟩ | ⟨r, rfl, hr⟩
  · rw [depth_append, depth_noParen hn.1 hn.2.1]
    cases r with
    | nil => simp at hr
    | cons c r =>
      simp only [List.cons_append, List.cons.injEq] at hr
      obtain ⟨rfl, hr⟩ := hr
      rcases prefix_cases hr with ⟨r', rfl, hr'⟩ | ⟨r', rfl, -⟩
      · cases r' with
        | nil => simp at hr'
        | cons d r' => simp at hr'
      · have := hL.2 r r' rfl
        simp only [depth, ite_true]; omega
  · cases r with
    | nil => simp at hr
    | cons c r =>
      simp only [List.cons_append, List.cons.injEq] at hr
      obtain ⟨rfl, -⟩ := hr
      exact absurd (List.mem_append_right p List.mem_cons_self) hn.2.2

/-- The text of `applied`, as characters. -/
theorem toList_applied (n : String) (strs : List String) :
    (applied n strs).toList = n.toList ++
      (if strs = [] then [] else '(' :: ([',', ' '].intercalate (strs.map String.toList) ++ [')'])) := by
  unfold applied
  cases strs with
  | nil => simp
  | cons s ss => simp

/-- `s` is the text of `u`, whatever proof that `u` is within the table gives it. -/
def Shows (T : List TypeDecl) (u : Ty) (s : String) : Prop := ∃ hu : u.within T.length = true, s = Elab.showTy T u hu

/-- `strs` are the texts of `args`, one for one. -/
def ShowsAll (T : List TypeDecl) : List Ty → List String → Prop
  | [], [] => True
  | u :: us, s :: ss => Shows T u s ∧ ShowsAll T us ss
  | _, _ => False

theorem shows_attach {T : List TypeDecl} (args : List Ty) (f : ∀ u ∈ args, u.within T.length = true) :
    ShowsAll T args (args.attach.map fun ⟨u, hu⟩ => Elab.showTy T u (f u hu)) := by
  induction args with
  | nil => trivial
  | cons a as ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map]
    exact ⟨⟨f a (by simp), rfl⟩, by simpa [Function.comp_def] using ih fun u hu => f u (List.mem_cons_of_mem _ hu)⟩

/-- What a type's text is, by its head, for a type that is no kept function. -/
theorem showTy_shape {T : List TypeDecl} {t : Ty} (h : t.within T.length = true)
    (hk : ∀ u, t ≠ .dsl .closure [u] ∧ t ≠ .dsl .requestClosure [u]) :
    (∃ n args strs, t.head = .named n args ∧ ShowsAll T args strs ∧ Elab.showTy T t h = applied n strs) ∨
    (∃ i args strs, ∃ hi : i < T.length, t.head = .decl i args ∧ ShowsAll T args strs ∧
      Elab.showTy T t h = applied T[i].name strs) ∨
    (∃ ts strs, t.head = .tuple ts ∧ ShowsAll T ts strs ∧
      Elab.showTy T t h = "#(" ++ ", ".intercalate strs ++ ")") ∨
    (∃ ps r strs sr, t.head = .fn ps r ∧ ShowsAll T ps strs ∧ Shows T r sr ∧
      Elab.showTy T t h = "fn(" ++ ", ".intercalate strs ++ ") -> " ++ sr) ∨
    (∃ k, t.head = .param k) := by
  rw [Elab.showTy.eq_3 T t h (fun u _ he _ => (hk u).1 he) (fun u _ he _ => (hk u).2 he)]
  split
  · rename_i n args hh
    exact .inl ⟨n, args, _, hh, shows_attach args _, rfl⟩
  · rename_i i args hh
    exact .inr (.inl ⟨i, args, _, decl_lt hh h, hh, shows_attach args _, rfl⟩)
  · rename_i ts hh
    exact .inr (.inr (.inl ⟨ts, _, hh, shows_attach ts _, rfl⟩))
  · rename_i ps r hh
    exact .inr (.inr (.inr (.inl ⟨ps, r, _, _, hh, shows_attach ps _, ⟨_, rfl⟩, rfl⟩)))
  · rename_i k hh
    exact .inr (.inr (.inr (.inr ⟨k, hh⟩)))

mutual
/-- A type as `toTy` builds it from ground types: no type parameter and no kept function, and each declared type has
the variants its declaration gives its arguments, so its index and arguments, which its text names, fix it. -/
def Ty.Built (T : List TypeDecl) : Ty → Prop
  | .adt i a vs => (∃ d, T[i]? = some d ∧ vs = d.alts a) ∧ Ty.Builts T a
  | .list t | .bag t => Ty.Built T t
  | .table k v => Ty.Built T k ∧ Ty.Built T v
  | .tuple ts => Ty.Builts T ts
  | .fn ps r => Ty.Builts T ps ∧ Ty.Built T r
  | .dsl k ts => k.kept = false ∧ Ty.Builts T ts
  | .param _ => False
  | .int | .str | .bool | .point _ | .span | .id => True
def Ty.Builts (T : List TypeDecl) : List Ty → Prop
  | [] => True
  | t :: ts => Ty.Built T t ∧ Ty.Builts T ts
end

theorem Ty.builts_iff {T : List TypeDecl} : {ts : List Ty} → Ty.Builts T ts ↔ ∀ t ∈ ts, Ty.Built T t
  | [] => by simp [Ty.Builts]
  | t :: ts => by simp [Ty.Builts, Ty.builts_iff]

theorem Ty.built_parts {T : List TypeDecl} : {t : Ty} → t.Built T → ∀ u ∈ t.head.parts, u.Built T
  | .point .day, _, _, hu | .point .ms, _, _, hu | .int, _, _, hu | .str, _, _, hu | .bool, _, _, hu | .span, _, _, hu
  | .id, _, _, hu | .param _, _, _, hu => by simp [Ty.head, TyHead.parts] at hu
  | .list _, h, _, hu | .bag _, h, _, hu => by simp only [Ty.head, TyHead.parts, List.mem_singleton] at hu; subst hu; exact h
  | .table _ _, h, _, hu => by
    simp only [Ty.head, TyHead.parts, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact h.1
    · exact h.2
  | .tuple _, h, u, hu => by simp only [Ty.head, TyHead.parts] at hu; exact Ty.builts_iff.1 h u hu
  | .adt _ _ _, h, u, hu => by simp only [Ty.head, TyHead.parts] at hu; exact Ty.builts_iff.1 h.2 u hu
  | .dsl _ _, h, u, hu => by simp only [Ty.head, TyHead.parts] at hu; exact Ty.builts_iff.1 h.2 u hu
  | .fn _ _, h, u, hu => by
    simp only [Ty.head, TyHead.parts, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact h.2
    · exact Ty.builts_iff.1 h.1 u hu

theorem Ty.built_notKept {T : List TypeDecl} {t : Ty} (h : t.Built T) :
    ∀ u, t ≠ .dsl .closure [u] ∧ t ≠ .dsl .requestClosure [u] := by
  intro u
  constructor <;> rintro rfl <;> simp [Ty.Built, Dsl.kept] at h

theorem Ty.built_param {T : List TypeDecl} : {t : Ty} → t.Built T → {k : Nat} → t.head ≠ .param k
  | .param _, h, _ => absurd h (by simp [Ty.Built])
  | .int, _, _ | .str, _, _ | .bool, _, _ | .list _, _, _ | .bag _, _, _ | .table _ _, _, _ | .point .day, _, _
  | .point .ms, _, _ | .span, _, _ | .id, _, _ | .dsl .., _, _ | .adt .., _, _ | .tuple _, _, _ | .fn .., _, _ => by
    simp [Ty.head]

/-- Every name a type's head shows is a nonempty text without parentheses or commas, and neither `#` nor `fn`. -/
abbrev NameOk (n : String) : Prop := Unpunctuated n.toList ∧ n.toList ≠ [] ∧ n.toList ≠ ['#'] ∧ n.toList ≠ ['f', 'n']

/-- The names a named head shows. -/
def namedNames : List String :=
  ["Int", "String", "Bool", "List"] ++ [Opaque.bag, .table, .date, .duration, .instant, .id].map (·.type.qualified) ++
    Dsl.all.map (DslModule.tazuna.name ++ "." ++ ·.name)

theorem named_mem : {t : Ty} → {n : String} → {args : List Ty} → t.head = .named n args → n ∈ namedNames
  | .int, _, _, h | .str, _, _, h | .bool, _, _, h | .list _, _, _, h | .bag _, _, _, h | .table _ _, _, _, h
  | .point .day, _, _, h | .point .ms, _, _, h | .span, _, _, h | .id, _, _, h => by cases h; decide
  | .dsl k _, _, _, h => by cases h; simp [namedNames, Dsl.mem_all]
  | .adt .., _, _, h | .tuple _, _, _, h | .fn .., _, _, h | .param _, _, _, h => by cases h

theorem nameOk_named {t : Ty} {n : String} {args : List Ty} (h : t.head = .named n args) : NameOk n := by
  have : ∀ n ∈ namedNames, NameOk n := by decide
  exact this n (named_mem h)

theorem qualified_nameOk {n : String} (h : Elab.qualifiedName n = true) : NameOk n := by
  simp only [Elab.qualifiedName, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  obtain ⟨hd, hc⟩ := h
  refine ⟨⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩, fun he => by simp [he] at hd, fun he => by simp [he] at hd,
    fun he => by simp [he] at hd⟩
  all_goals have := hc _ hp; simp at this

theorem TableOk.nameOk {T : List TypeDecl} (hT : TableOk T) {i : Nat} (hi : i < T.length) : NameOk T[i].name := by
  rcases hT.named _ (List.getElem_mem hi) with hd | ⟨hq, -, -⟩
  · have : ∀ d ∈ prelude, NameOk d.name := by
      intro d hd
      simp only [prelude, List.mem_map] at hd
      obtain ⟨p, -, rfl⟩ := hd
      cases p <;> decide
    exact this _ hd
  · exact qualified_nameOk hq

/-- A named head's name is no declaration's of a well-formed table. -/
theorem TableOk.named_ne {T : List TypeDecl} (hT : TableOk T) {t : Ty} {n : String} {args : List Ty}
    (h : t.head = .named n args) {i : Nat} (hi : i < T.length) : T[i].name ≠ n := by
  intro he
  have hn := named_mem h
  rw [← he] at hn
  rcases hT.named _ (List.getElem_mem hi) with hd | ⟨-, ho, hb⟩
  · have : ∀ d ∈ prelude, d.name ∉ namedNames := by decide
    exact this _ hd hn
  · have : ∀ n ∈ namedNames, Elab.builtinName n = true ∨ Elab.ownedByTazuna n = true := by decide
    rcases this _ hn with h' | h' <;> simp_all

theorem showsAll_mem {T : List TypeDecl} : {args : List Ty} → {strs : List String} → ShowsAll T args strs →
    ∀ s ∈ strs, ∃ u ∈ args, Shows T u s
  | [], [], _, _, hs => by cases hs
  | u :: us, s :: ss, h, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨u, List.mem_cons_self, h.1⟩
    · obtain ⟨v, hv, hs⟩ := showsAll_mem h.2 x hx
      exact ⟨v, List.mem_cons_of_mem _ hv, hs⟩
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => absurd h (by simp [ShowsAll])

theorem comma_append {a b : List Char} (ha : ∀ p q, a = p ++ ',' :: q → 0 < depth p)
    (hb : ∀ p q, b = p ++ ',' :: q → 0 < depth p) (hd : 0 ≤ depth a) :
    ∀ p q, a ++ b = p ++ ',' :: q → 0 < depth p := by
  intro p q h
  rcases prefix_cases h with ⟨x, rfl, hx⟩ | ⟨y, rfl, hy⟩
  · have := hb x q hx; rw [depth_append]; omega
  · cases y with
    | nil => have := hb [] q (by simpa using hy.symm); simp [depth] at this
    | cons c y =>
      simp only [List.cons_append, List.cons.injEq] at hy
      obtain ⟨rfl, -⟩ := hy
      exact ha p y rfl

theorem item_arrow {a r : List Char} (ha : Item a) (hr : Item r) : Item (a ++ [' ', '-', '>', ' '] ++ r) := by
  have hm : Bal (a ++ [' ', '-', '>', ' ']) := bal_append ha.1 (bal_noParen (by decide) (by decide))
  have hmc : ∀ p q, a ++ [' ', '-', '>', ' '] = p ++ ',' :: q → 0 < depth p :=
    comma_append ha.2.2 (fun p q h => by
      have : ',' ∈ [' ', '-', '>', ' '] := by rw [h]; simp
      simp at this) (by rw [ha.1.1]; exact Int.le_refl 0)
  exact ⟨bal_append hm hr.1, by simp [ha.2.1], comma_append hmc hr.2.2 (by rw [hm.1]; exact Int.le_refl 0)⟩

theorem showTy_item {T : List TypeDecl} (hT : TableOk T) : ∀ (N : Nat) (t : Ty) (h : t.within T.length = true),
    sizeOf t < N → t.Built T → Item (Elab.showTy T t h).toList
  | 0, _, _, hN, _ => absurd hN (Nat.not_lt_zero _)
  | N + 1, t, h, hN, hc => by
    have ih : ∀ u ∈ t.head.parts, ∀ s, Shows T u s → Item s.toList := fun u hu s ⟨hu', hs⟩ => by
      subst hs
      exact showTy_item hT N u hu' (by have := Ty.sizeOf_head t u hu; omega) (Ty.built_parts hc u hu)
    have hitems : ∀ (args : List Ty) (strs : List String), (∀ u ∈ args, u ∈ t.head.parts) → ShowsAll T args strs →
        ∀ x ∈ strs.map String.toList, Item x := fun args strs hsub hs x hx => by
      obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hx
      obtain ⟨u, hu, hsh⟩ := showsAll_mem hs s hs'
      exact ih u (hsub u hu) s hsh
    have happ : ∀ (n : String) (args : List Ty) (strs : List String), NameOk n → (∀ u ∈ args, u ∈ t.head.parts) →
        ShowsAll T args strs → Item (applied n strs).toList := fun n args strs hn hsub hs => by
      rw [toList_applied]
      split
      · simp only [List.append_nil]; exact ⟨bal_unpunctuated hn.1, hn.2.1, fun p q hpq => absurd (hpq ▸ by simp) hn.1.2.2⟩
      · exact item_wrap hn.1 (bal_intercalate _ fun x hx => (hitems args strs hsub hs x hx).1)
    rcases showTy_shape h (Ty.built_notKept hc) with ⟨n, args, strs, hh, hs, he⟩ | ⟨i, args, strs, hi, hh, hs, he⟩ |
      ⟨ts, strs, hh, hs, he⟩ | ⟨ps, r, strs, sr, hh, hs, hsr, he⟩ | ⟨k, hh⟩
    · rw [he]; exact happ n args strs (nameOk_named hh) (fun u hu => by rw [hh]; exact hu) hs
    · rw [he]; exact happ _ args strs (hT.nameOk hi) (fun u hu => by rw [hh]; exact hu) hs
    · rw [he]
      have := item_wrap (n := ['#']) (by decide)
        (bal_intercalate _ fun x hx => (hitems ts strs (fun u hu => by rw [hh]; exact hu) hs x hx).1)
      simpa using this
    · rw [he]
      have hpre := item_wrap (n := ['f', 'n']) (by decide)
        (bal_intercalate _ fun x hx => (hitems ps strs (fun u hu => by rw [hh]; exact List.mem_cons_of_mem _ hu) hs x hx).1)
      have := item_arrow hpre (ih r (by rw [hh]; exact List.mem_cons_self) sr hsr)
      simpa using this
    · exact absurd hh (Ty.built_param hc)

/-- The text before the first opening parenthesis: the name a type's text starts with. -/
def key (x : List Char) : List Char := x.takeWhile (· != '(')

theorem key_noParen : {n X : List Char} → '(' ∉ n → (X = [] ∨ X.head? = some '(') → key (n ++ X) = n
  | [], X, _, hX => by
    rcases hX with rfl | hX
    · rfl
    · cases X with
      | nil => rfl
      | cons c X => simp at hX; subst hX; simp [key]
  | c :: n, X, hn, hX => by
    simp only [List.mem_cons, not_or] at hn
    have := key_noParen hn.2 hX
    simp only [key] at this ⊢
    simp [Ne.symm hn.1, this]

/-- The characters of a list joined by `, ` inside parentheses after a name. -/
abbrev wrapped (strs : List String) : List Char := '(' :: ([',', ' '].intercalate (strs.map String.toList) ++ [')'])

theorem applied_eq (n : String) (strs : List String) :
    (applied n strs).toList = n.toList ++ (if strs = [] then [] else wrapped strs) := toList_applied n strs

theorem key_applied {n : String} (hn : NameOk n) (strs : List String) : key (applied n strs).toList = n.toList := by
  rw [applied_eq]; exact key_noParen hn.1.1 (by split <;> simp)

theorem tuple_eq (strs : List String) : ("#(" ++ ", ".intercalate strs ++ ")").toList = ['#'] ++ wrapped strs := by
  simp [String.toList_append]

theorem fn_eq (strs : List String) (sr : String) :
    ("fn(" ++ ", ".intercalate strs ++ ") -> " ++ sr).toList =
      ['f', 'n'] ++ '(' :: ([',', ' '].intercalate (strs.map String.toList) ++ ')' :: ([' ', '-', '>', ' '] ++ sr.toList)) := by
  simp [String.toList_append]

theorem strs_inj {strs1 strs2 : List String} (h1 : ∀ x ∈ strs1.map String.toList, Item x)
    (h2 : ∀ x ∈ strs2.map String.toList, Item x)
    (h : [',', ' '].intercalate (strs1.map String.toList) = [',', ' '].intercalate (strs2.map String.toList)) :
    strs1 = strs2 := by
  have := intercalate_inj _ _ h1 h2 h
  exact (List.map_inj_right (fun _ _ e => String.toList_injective e)).1 this

theorem wrapped_inj {strs1 strs2 : List String} (h1 : ∀ x ∈ strs1.map String.toList, Item x)
    (h2 : ∀ x ∈ strs2.map String.toList, Item x) (h : wrapped strs1 = wrapped strs2) : strs1 = strs2 := by
  simp only [wrapped, List.cons.injEq, true_and, List.append_cancel_right_eq] at h
  exact strs_inj h1 h2 h

theorem applied_inj {n : String} {strs1 strs2 : List String} (h1 : ∀ x ∈ strs1.map String.toList, Item x)
    (h2 : ∀ x ∈ strs2.map String.toList, Item x) (h : (applied n strs1).toList = (applied n strs2).toList) :
    strs1 = strs2 := by
  rw [applied_eq, applied_eq, List.append_cancel_left_eq] at h
  by_cases e1 : strs1 = [] <;> by_cases e2 : strs2 = [] <;> simp only [e1, e2, ite_true, ite_false] at h
  · rw [e1, e2]
  · cases h
  · cases h
  · exact wrapped_inj h1 h2 h

/-- A type whose head is named by `n` with arguments `a`, as `Ty.head` writes it. -/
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

theorem showsAll_inj {T : List TypeDecl} (P : List Ty)
    (ih : ∀ x ∈ P, ∀ y s, x.Built T → y.Built T → Shows T x s → Shows T y s → x = y) :
    {a b : List Ty} → {strs : List String} → (∀ x ∈ a, x ∈ P) → Ty.Builts T a → Ty.Builts T b →
    ShowsAll T a strs → ShowsAll T b strs → a = b
  | [], [], [], _, _, _, _, _ => rfl
  | x :: a, y :: b, s :: strs, hP, ha, hb, h1, h2 => by
    rw [ih x (hP x List.mem_cons_self) y s ha.1 hb.1 h1.1 h2.1,
      showsAll_inj P ih (fun z hz => hP z (List.mem_cons_of_mem _ hz)) ha.2 hb.2 h1.2 h2.2]
  | [], _ :: _, [], _, _, _, _, h | _ :: _, [], [], _, _, _, h, _ | [], _, _ :: _, _, _, _, h, _
  | _ :: _, _, [], _, _, _, h, _ | _, [], _ :: _, _, _, _, _, h => absurd h (by simp [ShowsAll])

theorem TableOk.name_inj {T : List TypeDecl} (hT : TableOk T) {i j : Nat} (hi : i < T.length) (hj : j < T.length)
    (h : T[i].name = T[j].name) : i = j := by
  have := (List.Nodup.getElem_inj hT.names (i := i) (j := j) (hi := by simpa using hi) (hj := by simpa using hj)).1
  exact this (by simpa using h)

set_option linter.unusedSimpArgs false in
/-- Ground types as loading builds them that read alike are one type. -/
theorem showTy_inj {T : List TypeDecl} (hT : TableOk T) : ∀ (N : Nat) (t u : Ty) (ht : t.within T.length = true)
    (hu : u.within T.length = true), sizeOf t < N → t.Built T → u.Built T →
    Elab.showTy T t ht = Elab.showTy T u hu → t = u
  | 0, _, _, _, _, hN, _, _, _ => absurd hN (Nat.not_lt_zero _)
  | N + 1, t, u, ht, hu, hN, hct, hcu, h => by
    have ih : ∀ x ∈ t.head.parts, ∀ y s, x.Built T → y.Built T → Shows T x s → Shows T y s → x = y :=
      fun x hx y s hx' hy' ⟨hxw, hxs⟩ ⟨hyw, hys⟩ =>
        showTy_inj hT N x y hxw hyw (by have := Ty.sizeOf_head t x hx; omega) hx' hy' (hxs.symm.trans hys)
    have item : ∀ (v : Ty), v.Built T → ∀ s, Shows T v s → Item s.toList := fun v hv s ⟨hw, hs⟩ => by
      subst hs; exact showTy_item hT (sizeOf v + 1) v hw (by omega) hv
    have items : ∀ (args : List Ty) (strs : List String), Ty.Builts T args → ShowsAll T args strs →
        ∀ x ∈ strs.map String.toList, Item x := fun args strs hc hs x hx => by
      obtain ⟨s, hs', rfl⟩ := List.mem_map.1 hx
      obtain ⟨v, hv, hsh⟩ := showsAll_mem hs s hs'
      exact item v (Ty.builts_iff.1 hc v hv) s hsh
    have hcp : ∀ (v : Ty), v.Built T → Ty.Builts T v.head.parts := fun v hv =>
      Ty.builts_iff.2 (Ty.built_parts hv)
    have hS := congrArg String.toList h
    have hK := congrArg key hS
    rcases showTy_shape ht (Ty.built_notKept hct) with ⟨n, a, sa, hh, hs, he⟩ | ⟨i, a, sa, hi, hh, hs, he⟩ |
      ⟨a, sa, hh, hs, he⟩ | ⟨a, r, sa, sr, hh, hs, hsr, he⟩ | ⟨k, hh⟩ <;>
    rcases showTy_shape hu (Ty.built_notKept hcu) with ⟨n', b, sb, hh', hs', he'⟩ | ⟨j, b, sb, hj, hh', hs', he'⟩ |
      ⟨b, sb, hh', hs', he'⟩ | ⟨b, r', sb, sr', hh', hs', hsr', he'⟩ | ⟨k', hh'⟩
    · rw [he, he'] at hS hK
      rw [key_applied (nameOk_named hh), key_applied (nameOk_named hh')] at hK
      have hn : n = n' := String.toList_injective hK
      subst hn
      have hca : Ty.Builts T a := by simpa [hh, TyHead.parts] using hcp t hct
      have hcb : Ty.Builts T b := by simpa [hh', TyHead.parts] using hcp u hcu
      have hsab := applied_inj (items a sa hca hs) (items b sb hcb hs') hS
      subst hsab
      have hab := showsAll_inj t.head.parts ih (fun x hx => by rw [hh]; exact hx) hca hcb hs hs'
      subst hab
      rw [← fromNamed_head hh, ← fromNamed_head hh']
    · rw [he, he'] at hS hK
      rw [key_applied (nameOk_named hh), key_applied (hT.nameOk hj)] at hK
      exact absurd (String.toList_injective hK).symm (hT.named_ne hh hj)
    · rw [he, he'] at hS hK
      rw [key_applied (nameOk_named hh), tuple_eq, key_noParen (by decide) (by simp)] at hK
      exact absurd hK (nameOk_named hh).2.2.1
    · rw [he, he'] at hS hK
      rw [key_applied (nameOk_named hh), fn_eq, key_noParen (by decide) (by simp)] at hK
      exact absurd hK (nameOk_named hh).2.2.2
    · exact absurd hh' (Ty.built_param hcu)
    · rw [he, he'] at hS hK
      rw [key_applied (hT.nameOk hi), key_applied (nameOk_named hh')] at hK
      exact absurd (String.toList_injective hK) (hT.named_ne hh' hi)
    · rw [he, he'] at hS hK
      rw [key_applied (hT.nameOk hi), key_applied (hT.nameOk hj)] at hK
      have hij := hT.name_inj hi hj (String.toList_injective hK)
      subst hij
      have hca : Ty.Builts T a := by simpa [hh, TyHead.parts] using hcp t hct
      have hcb : Ty.Builts T b := by simpa [hh', TyHead.parts] using hcp u hcu
      have hsab := applied_inj (items a sa hca hs) (items b sb hcb hs') hS
      subst hsab
      have hab := showsAll_inj t.head.parts ih (fun x hx => by rw [hh]; exact hx) hca hcb hs hs'
      subst hab
      cases t <;> simp only [Ty.head, TyHead.decl.injEq, reduceCtorEq] at hh
      · obtain ⟨rfl, rfl⟩ := hh
        cases u <;> simp only [Ty.head, TyHead.decl.injEq, reduceCtorEq] at hh'
        · obtain ⟨rfl, rfl⟩ := hh'
          obtain ⟨⟨d, hd, rfl⟩, -⟩ := hct
          obtain ⟨⟨d', hd', rfl⟩, -⟩ := hcu
          rw [hd] at hd'; cases hd'; rfl
        all_goals (rename_i x; cases x <;> simp [Ty.head] at hh')
      all_goals (rename_i x; cases x <;> simp [Ty.head] at hh)
    · rw [he, he'] at hS hK
      rw [key_applied (hT.nameOk hi), tuple_eq, key_noParen (by decide) (by simp)] at hK
      exact absurd hK (hT.nameOk hi).2.2.1
    · rw [he, he'] at hS hK
      rw [key_applied (hT.nameOk hi), fn_eq, key_noParen (by decide) (by simp)] at hK
      exact absurd hK (hT.nameOk hi).2.2.2
    · exact absurd hh' (Ty.built_param hcu)
    · rw [he, he'] at hS hK
      rw [tuple_eq, key_noParen (by decide) (by simp), key_applied (nameOk_named hh')] at hK
      exact absurd hK.symm (nameOk_named hh').2.2.1
    · rw [he, he'] at hS hK
      rw [tuple_eq, key_noParen (by decide) (by simp), key_applied (hT.nameOk hj)] at hK
      exact absurd hK.symm (hT.nameOk hj).2.2.1
    · rw [he, he'] at hS hK
      rw [tuple_eq, tuple_eq, List.append_cancel_left_eq] at hS
      have hca : Ty.Builts T a := by simpa [hh, TyHead.parts] using hcp t hct
      have hcb : Ty.Builts T b := by simpa [hh', TyHead.parts] using hcp u hcu
      have hsab := wrapped_inj (items a sa hca hs) (items b sb hcb hs') hS
      subst hsab
      have hab := showsAll_inj t.head.parts ih (fun x hx => by rw [hh]; exact hx) hca hcb hs hs'
      subst hab
      cases t <;> simp only [Ty.head, TyHead.tuple.injEq, reduceCtorEq] at hh
      all_goals first | (rename_i x; cases x <;> simp [Ty.head] at hh) | skip
      subst hh
      cases u <;> simp only [Ty.head, TyHead.tuple.injEq, reduceCtorEq] at hh'
      all_goals first | (rename_i x; cases x <;> simp [Ty.head] at hh') | skip
      subst hh'; rfl
    · rw [he, he'] at hS hK
      rw [tuple_eq, fn_eq, key_noParen (by decide) (by simp), key_noParen (by decide) (by simp)] at hK
      simp at hK
    · exact absurd hh' (Ty.built_param hcu)
    · rw [he, he'] at hS hK
      rw [fn_eq, key_noParen (by decide) (by simp), key_applied (nameOk_named hh')] at hK
      exact absurd hK.symm (nameOk_named hh').2.2.2
    · rw [he, he'] at hS hK
      rw [fn_eq, key_noParen (by decide) (by simp), key_applied (hT.nameOk hj)] at hK
      exact absurd hK.symm (hT.nameOk hj).2.2.2
    · rw [he, he'] at hS hK
      rw [fn_eq, tuple_eq, key_noParen (by decide) (by simp), key_noParen (by decide) (by simp)] at hK
      simp at hK
    · rw [he, he'] at hS hK
      rw [fn_eq, fn_eq, List.append_cancel_left_eq, List.cons.injEq] at hS
      obtain ⟨-, hS⟩ := hS
      have hca : Ty.Builts T a := by
        have := hcp t hct; rw [hh] at this; exact this.2
      have hcb : Ty.Builts T b := by
        have := hcp u hcu; rw [hh'] at this; exact this.2
      have hbal : ∀ (args : List Ty) (strs : List String), Ty.Builts T args → ShowsAll T args strs →
          Bal ([',', ' '].intercalate (strs.map String.toList)) := fun args strs hc hs =>
        bal_intercalate _ fun x hx => (items args strs hc hs x hx).1
      obtain ⟨hL, hR⟩ := close_inj (hbal a sa hca hs) (hbal b sb hcb hs') hS
      simp only [List.append_cancel_left_eq] at hR
      have hsab := strs_inj (items a sa hca hs) (items b sb hcb hs') hL
      subst hsab
      have hab := showsAll_inj t.head.parts ih (fun x hx => by rw [hh]; exact List.mem_cons_of_mem _ hx) hca hcb hs hs'
      subst hab
      have hcr : r.Built T := by have := hcp t hct; rw [hh] at this; exact this.1
      have hcr' : r'.Built T := by have := hcp u hcu; rw [hh'] at this; exact this.1
      have hrr := ih r (by rw [hh]; exact List.mem_cons_self) r' sr hcr hcr' hsr
        (String.toList_injective hR ▸ hsr')
      subst hrr
      cases t <;> simp only [Ty.head, TyHead.fn.injEq, reduceCtorEq] at hh
      all_goals first | (rename_i x; cases x <;> simp [Ty.head] at hh) | skip
      obtain ⟨rfl, rfl⟩ := hh
      cases u <;> simp only [Ty.head, TyHead.fn.injEq, reduceCtorEq] at hh'
      all_goals first | (rename_i x; cases x <;> simp [Ty.head] at hh') | skip
      obtain ⟨rfl, rfl⟩ := hh'; rfl
    · exact absurd hh' (Ty.built_param hcu)
    · exact absurd hh (Ty.built_param hct)
    · exact absurd hh (Ty.built_param hct)
    · exact absurd hh (Ty.built_param hct)
    · exact absurd hh (Ty.built_param hct)
    · exact absurd hh (Ty.built_param hct)
theorem opaqueTy_built {T : List TypeDecl} {name : String} {args : List Ty} {t : Ty}
    (h : opaqueTy? name args = some t) (ha : ∀ a ∈ args, a.Built T) : t.Built T := by
  unfold opaqueTy? at h
  obtain ⟨o, ho, hm⟩ := Option.bind_eq_some_iff.1 h
  have hmem := List.mem_of_find?_eq_some ho
  simp only [opaqueTypes, List.mem_append, List.mem_map, List.mem_filter] at hmem
  rcases hmem with ⟨x, -, rfl⟩ | ⟨k, ⟨-, hk⟩, rfl⟩
  · cases x <;> simp only [Opaque.type] at hm <;> (try split at hm) <;> simp only [Option.some.injEq, reduceCtorEq] at hm <;> (try subst hm) <;> simp_all [Ty.Built]
  · simp only at hm
    split at hm
    · cases hm
      exact ⟨by simpa using hk, Ty.builts_iff.2 ha⟩
    · cases hm

/-- `Ty.Built` is closed under `toTy`: a declared type it builds has its declaration's variants. -/
theorem built_closed (T : List TypeDecl) : ToTyClosed T (Ty.Built T) where
  int := trivial
  str := trivial
  bool := trivial
  list _ h := h
  opaqueTy _ _ _ hu hw := opaqueTy_built hu hw
  adt _ _ d _ _ hd _ hw := ⟨⟨d, hd, rfl⟩, Ty.builts_iff.2 hw⟩
  fn _ _ hp hr := ⟨Ty.builts_iff.2 hp, hr⟩
  tuple _ h := Ty.builts_iff.2 h

end Tazuna.Ir
