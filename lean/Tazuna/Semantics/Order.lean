import Tazuna.Semantics.Value

/-! The canonical order on data values: Erlang term order, the order Gleam's Erlang target compares values in. A value
is read as the Erlang term Gleam represents it by (`Ty.erl`), and terms compare as Erlang compares them: numbers before
atoms before tuples before maps before lists before binaries; tuples by size, then item by item; maps by size, then
keys in ascending order, then values in key order; lists item by item, a list before its extensions; atoms and
binaries by code points. A bag has no Erlang form of its own, so it compares as the list of its items in ascending
order. Wherever the semantics must put values in an order the spec does not write (instances that start in one step,
items of a bag on the wire), it uses this one, so the order is a function of the values and never of how a bag or table
happens to be stored. -/

namespace Tazuna.Ir

/-- An Erlang term, as far as Gleam values need. A map holds its keys in ascending order and its values in key order. -/
inductive ErlangTerm where
  | int (n : Int)
  | atom (name : String)
  | tuple (items : List ErlangTerm)
  | map (keys values : List ErlangTerm)
  | list (items : List ErlangTerm)
  | bin (text : String)
deriving Inhabited, Repr

namespace ErlangTerm

/-- One symbol of a term's serialization. -/
inductive Tok where
  | num (n : Int)
  | text (s : String)
deriving DecidableEq

def Tok.cmp : Tok → Tok → Ordering
  | .num a, .num b => compare a b
  | .text a, .text b => compare a b
  | .num _, .text _ => .lt
  | .text _, .num _ => .gt

instance : Std.TransCmp Tok.cmp where
  eq_swap {a b} := by
    cases a <;> cases b <;> simp only [Tok.cmp, Ordering.swap] <;> exact Std.OrientedCmp.eq_swap
  isLE_trans {a b c} := by
    cases a <;> cases b <;> cases c <;> simp [Tok.cmp] <;> exact Std.TransCmp.isLE_trans

instance : Std.LawfulEqCmp Tok.cmp where
  eq_of_compare {a b} h := by
    cases a <;> cases b <;> simp only [Tok.cmp, reduceCtorEq] at h <;> rw [Std.LawfulEqCmp.eq_of_compare h]

/- The serialization reads a term left to right in the order Erlang compares it: a kind tag (its rank in Erlang term
order), then sizes before items. Each list item is preceded by a marker that sorts above the end marker, so a list
sorts before its extensions. The code is uniquely decodable (`ser_inj`), so comparing serializations
lexicographically is a total order on terms. -/
mutual
def ser : ErlangTerm → List Tok
  | .int n => [.num 0, .num n]
  | .atom s => [.num 1, .text s]
  | .tuple xs => .num 2 :: .num xs.length :: sers xs
  | .map ks vs => .num 3 :: .num ks.length :: (sers ks ++ .num vs.length :: sers vs)
  | .list xs => .num 4 :: serl xs
  | .bin s => [.num 5, .text s]
def sers : List ErlangTerm → List Tok
  | [] => []
  | x :: xs => ser x ++ sers xs
def serl : List ErlangTerm → List Tok
  | [] => [.num 0]
  | x :: xs => .num 1 :: (ser x ++ serl xs)
end

mutual
theorem ser_inj : (a b : ErlangTerm) → (r r' : List Tok) → ser a ++ r = ser b ++ r' → a = b ∧ r = r'
  | .int n, b, r, r', h => by cases b <;> simp_all [ser]
  | .atom s, b, r, r', h => by cases b <;> simp_all [ser]
  | .bin s, b, r, r', h => by cases b <;> simp_all [ser]
  | .tuple xs, b, r, r', h => by
    cases b with
    | tuple ys =>
      simp only [ser, List.cons_append, List.cons.injEq, Tok.num.injEq, true_and] at h
      have hl : xs.length = ys.length := by omega
      obtain ⟨rfl, rfl⟩ := sers_inj xs ys r r' hl h.2
      exact ⟨rfl, rfl⟩
    | _ => simp [ser] at h
  | .map ks vs, b, r, r', h => by
    cases b with
    | map ks' vs' =>
      simp only [ser, List.cons_append, List.append_assoc, List.cons.injEq, Tok.num.injEq, true_and] at h
      have hl : ks.length = ks'.length := by omega
      obtain ⟨rfl, h2⟩ := sers_inj ks ks' _ _ hl h.2
      simp only [List.cons.injEq, Tok.num.injEq] at h2
      have hl' : vs.length = vs'.length := by omega
      obtain ⟨rfl, rfl⟩ := sers_inj vs vs' r r' hl' h2.2
      exact ⟨rfl, rfl⟩
    | _ => simp [ser] at h
  | .list xs, b, r, r', h => by
    cases b with
    | list ys =>
      simp only [ser, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rfl⟩ := serl_inj xs ys r r' h
      exact ⟨rfl, rfl⟩
    | _ => simp [ser] at h
theorem sers_inj : (xs ys : List ErlangTerm) → (r r' : List Tok) → xs.length = ys.length →
    sers xs ++ r = sers ys ++ r' → xs = ys ∧ r = r'
  | [], [], r, r', _, h => by simpa [sers] using h
  | x :: xs, y :: ys, r, r', hl, h => by
    simp only [sers, List.append_assoc] at h
    obtain ⟨rfl, h2⟩ := ser_inj x y _ _ h
    obtain ⟨rfl, rfl⟩ := sers_inj xs ys r r' (by simpa using hl) h2
    exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, hl, _ | _ :: _, [], _, _, hl, _ => by simp at hl
theorem serl_inj : (xs ys : List ErlangTerm) → (r r' : List Tok) → serl xs ++ r = serl ys ++ r' → xs = ys ∧ r = r'
  | [], [], r, r', h => by simpa [serl] using h
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [serl] at h
  | x :: xs, y :: ys, r, r', h => by
    simp only [serl, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    obtain ⟨rfl, h2⟩ := ser_inj x y _ _ h
    obtain ⟨rfl, rfl⟩ := serl_inj xs ys r r' h2
    exact ⟨rfl, rfl⟩
end

/-- Erlang term order. -/
def cmp (a b : ErlangTerm) : Ordering := List.compareLex Tok.cmp (ser a) (ser b)

/-! Erlang term order read off the terms: comparing two serializations with tails compares the terms first, since no
term's serialization extends another's (`ser_inj`). The order encoding reads it this way. -/

theorem lex_append : (u w r r' : List Tok) → (∀ t, u = w ++ t ∨ w = u ++ t → t = []) →
    List.compareLex Tok.cmp (u ++ r) (w ++ r') = (List.compareLex Tok.cmp u w).then (List.compareLex Tok.cmp r r')
  | [], [], _, _, _ => by simp [List.compareLex_nil_nil, Ordering.then]
  | [], y :: w, _, _, h => by simpa using h (y :: w) (.inr rfl)
  | x :: u, [], _, _, h => by simpa using h (x :: u) (.inl rfl)
  | x :: u, y :: w, r, r', h => by
    simp only [List.cons_append, List.compareLex_cons_cons]
    cases hxy : Tok.cmp x y with
    | lt => rfl
    | gt => rfl
    | eq =>
      have := Std.LawfulEqCmp.eq_of_compare hxy; subst this
      simp only [Ordering.then]
      exact lex_append u w r r' fun t ht => h t (by simpa using ht)

theorem ser_then (a b : ErlangTerm) (r r' : List Tok) :
    List.compareLex Tok.cmp (ser a ++ r) (ser b ++ r') = (cmp a b).then (List.compareLex Tok.cmp r r') := by
  refine lex_append _ _ r r' fun t ht => ?_
  rcases ht with ht | ht
  · exact (ser_inj b a t [] (by simp [← ht])).2
  · exact (ser_inj a b t [] (by simp [← ht])).2

/-- Lists of terms compared item by item, for lists of one length. Proofs only: compiled code compares with
`cmpsFast`. -/
noncomputable def cmps : List ErlangTerm → List ErlangTerm → Ordering
  | x :: xs, y :: ys => (cmp x y).then (cmps xs ys)
  | _, _ => .eq

theorem sers_then : (xs ys : List ErlangTerm) → xs.length = ys.length → (r r' : List Tok) →
    List.compareLex Tok.cmp (sers xs ++ r) (sers ys ++ r') = (cmps xs ys).then (List.compareLex Tok.cmp r r')
  | [], [], _, _, _ => by simp [sers, cmps, Ordering.then]
  | x :: xs, y :: ys, h, r, r' => by
    simp only [sers, List.append_assoc, ser_then, cmps]
    rw [sers_then xs ys (by simpa using h)]
    cases cmp x y <;> rfl
  | [], _ :: _, h, _, _ | _ :: _, [], h, _, _ => by simp at h

/-- The kind tag a term's serialization starts with: its rank in Erlang term order. -/
def rank : ErlangTerm → Nat
  | .int _ => 0
  | .atom _ => 1
  | .tuple _ => 2
  | .map .. => 3
  | .list _ => 4
  | .bin _ => 5

mutual
/-- `cmp` read off the terms, without building their serializations. -/
def cmpFast : ErlangTerm → ErlangTerm → Ordering
  | .int a, .int b => compare a b
  | .atom a, .atom b => compare a b
  | .bin a, .bin b => compare a b
  | .tuple xs, .tuple ys => if xs.length = ys.length then cmpsFast xs ys else compare xs.length ys.length
  | .map ks vs, .map ks' vs' =>
    if ks.length = ks'.length then
      match cmpsFast ks ks' with
      | .eq => if vs.length = vs'.length then cmpsFast vs vs' else compare vs.length vs'.length
      | o => o
    else compare ks.length ks'.length
  | .list xs, .list ys => cmplFast xs ys
  | a, b => compare a.rank b.rank
def cmpsFast : List ErlangTerm → List ErlangTerm → Ordering
  | x :: xs, y :: ys => match cmpFast x y with
    | .eq => cmpsFast xs ys
    | o => o
  | _, _ => .eq
def cmplFast : List ErlangTerm → List ErlangTerm → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => match cmpFast x y with
    | .eq => cmplFast xs ys
    | o => o
end

theorem lex_same (t : Tok) (r r' : List Tok) :
    List.compareLex Tok.cmp (t :: r) (t :: r') = List.compareLex Tok.cmp r r' := by
  simp only [List.compareLex_cons_cons, Std.ReflCmp.compare_self (cmp := Tok.cmp), Ordering.then]

theorem then_eq_match (o o' : Ordering) : o.then o' = match o with | .eq => o' | o => o := by
  cases o <;> rfl

theorem compare_int_nat (a b : Nat) : compare (a : Int) b = compare a b := by
  simp only [compare, compareOfLessAndEq]
  split <;> split <;> (try split) <;> (try split) <;> first | rfl | omega

theorem lex_num_ne {a b : Nat} (h : a ≠ b) (r r' : List Tok) :
    List.compareLex Tok.cmp (.num a :: r) (.num b :: r') = compare a b := by
  simp only [List.compareLex_cons_cons, Tok.cmp, compare_int_nat]
  have : compare a b ≠ .eq := fun e => h (Std.LawfulEqCmp.eq_of_compare e)
  cases hc : compare a b <;> simp_all [Ordering.then]

theorem lex_leaf {α : Type} [Ord α] (k : Int) (f : α → Tok) (hf : ∀ a b, Tok.cmp (f a) (f b) = compare a b) (a b : α) :
    List.compareLex Tok.cmp [.num k, f a] [.num k, f b] = compare a b := by
  rw [lex_same]
  simp only [List.compareLex_cons_cons, hf, List.compareLex_nil_nil, Ordering.then]
  cases compare a b <;> rfl

mutual
theorem cmp_eq_fast : (a b : ErlangTerm) → cmp a b = cmpFast a b
  | .int a, .int b => lex_leaf 0 Tok.num (fun _ _ => rfl) a b
  | .atom a, .atom b => lex_leaf 1 Tok.text (fun _ _ => rfl) a b
  | .bin a, .bin b => lex_leaf 5 Tok.text (fun _ _ => rfl) a b
  | .tuple xs, .tuple ys => by
    simp only [cmp, ser, cmpFast]
    rw [lex_same]
    split
    · rename_i h
      have := sers_then xs ys h [] []
      simp only [List.append_nil, List.compareLex_nil_nil] at this
      rw [h, lex_same, this, cmps_eq_fast xs ys]
      cases cmpsFast xs ys <;> rfl
    · rename_i h
      exact lex_num_ne h _ _
  | .map ks vs, .map ks' vs' => by
    simp only [cmp, ser, cmpFast]
    rw [lex_same]
    split
    · rename_i h
      rw [h, lex_same, sers_then ks ks' h, cmps_eq_fast ks ks', then_eq_match]
      cases cmpsFast ks ks' with
      | eq =>
        simp only
        split
        · rename_i h'
          have := sers_then vs vs' h' [] []
          simp only [List.append_nil, List.compareLex_nil_nil] at this
          rw [h', lex_same, this, cmps_eq_fast vs vs']
          cases cmpsFast vs vs' <;> rfl
        · rename_i h'
          exact lex_num_ne h' _ _
      | lt => rfl
      | gt => rfl
    · rename_i h
      exact lex_num_ne h _ _
  | .list xs, .list ys => by
    simp only [cmp, ser, cmpFast]
    rw [lex_same]
    exact cmpl_eq_fast xs ys
  | .int _, .atom _ | .int _, .tuple _ | .int _, .map .. | .int _, .list _ | .int _, .bin _
  | .atom _, .int _ | .atom _, .tuple _ | .atom _, .map .. | .atom _, .list _ | .atom _, .bin _
  | .tuple _, .int _ | .tuple _, .atom _ | .tuple _, .map .. | .tuple _, .list _ | .tuple _, .bin _
  | .map .., .int _ | .map .., .atom _ | .map .., .tuple _ | .map .., .list _ | .map .., .bin _
  | .list _, .int _ | .list _, .atom _ | .list _, .tuple _ | .list _, .map .. | .list _, .bin _
  | .bin _, .int _ | .bin _, .atom _ | .bin _, .tuple _ | .bin _, .map .. | .bin _, .list _ => by
    simp only [cmp, ser, cmpFast, rank]
    exact lex_num_ne (by decide) _ _
theorem cmps_eq_fast : (xs ys : List ErlangTerm) → cmps xs ys = cmpsFast xs ys
  | x :: xs, y :: ys => by
    simp only [cmps, cmpsFast, cmp_eq_fast x y, cmps_eq_fast xs ys, then_eq_match]
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
theorem cmpl_eq_fast : (xs ys : List ErlangTerm) → List.compareLex Tok.cmp (serl xs) (serl ys) = cmplFast xs ys
  | [], [] => by rw [serl, lex_same]; rfl
  | [], _ :: _ => lex_num_ne (by decide) _ _
  | _ :: _, [] => lex_num_ne (by decide) _ _
  | x :: xs, y :: ys => by
    simp only [serl]
    rw [lex_same, ser_then, cmp_eq_fast x y, cmpl_eq_fast xs ys, then_eq_match]
    rfl
end

/-- Compiled code compares terms with `cmpFast` (`csimp`, as the printer's `print_eq_printFast`), so every sort of a bag,
a table or a machine's instances reads the terms once instead of serializing them. -/
@[csimp] theorem cmp_eq_cmpFast : @cmp = @cmpFast := by
  funext a b
  exact cmp_eq_fast a b

instance : Ord ErlangTerm := ⟨cmp⟩

instance : Std.TransOrd ErlangTerm where
  eq_swap := Std.OrientedCmp.eq_swap (cmp := List.compareLex Tok.cmp)
  isLE_trans := Std.TransCmp.isLE_trans (cmp := List.compareLex Tok.cmp)

instance : Std.LawfulEqOrd ErlangTerm where
  eq_of_compare {a b} h := by
    have h' : ser a = ser b := Std.LawfulEqCmp.eq_of_compare (cmp := List.compareLex Tok.cmp) h
    exact (ser_inj a b [] [] (by simpa using h')).1

instance : DecidableEq ErlangTerm := fun a b =>
  decidable_of_iff (compare a b = .eq) Std.LawfulEqCmp.compare_eq_iff_eq

theorem cmp_int (a b : Int) : cmp (.int a) (.int b) = compare a b := by
  simp only [cmp, ser, List.compareLex_cons_cons, Tok.cmp, List.compareLex_nil_nil]
  cases compare a b <;> rfl

theorem cmp_bin (a b : String) : cmp (.bin a) (.bin b) = compare a b := by
  simp only [cmp, ser, List.compareLex_cons_cons, Tok.cmp, List.compareLex_nil_nil]
  cases compare a b <;> rfl

theorem cmp_atom (a b : String) : cmp (.atom a) (.atom b) = compare a b := by
  simp only [cmp, ser, List.compareLex_cons_cons, Tok.cmp, List.compareLex_nil_nil]
  cases compare a b <;> rfl

/-- Tuples compare by size, then item by item. -/
theorem cmp_tuple (xs ys : List ErlangTerm) :
    cmp (.tuple xs) (.tuple ys) = if xs.length = ys.length then cmps xs ys else compare xs.length ys.length := by
  simp only [cmp, ser, List.compareLex_cons_cons, Tok.cmp]
  split
  · rename_i h
    have := sers_then xs ys h [] []
    simp only [List.append_nil, List.compareLex_nil_nil] at this
    rw [this, h]
    simp [Ordering.then]; cases cmps xs ys <;> rfl
  · rename_i h
    have h' : compare (xs.length : Int) ys.length ≠ .eq := by
      intro e; exact h (by have := Std.LawfulEqCmp.eq_of_compare e; omega)
    have hc : compare (xs.length : Int) ys.length = compare xs.length ys.length := by
      simp only [compare, compareOfLessAndEq]
      split <;> split <;> (try split) <;> (try split) <;> first | rfl | omega
    simp only [Ordering.then]
    rw [← hc]
    cases compare (xs.length : Int) ys.length <;> simp_all

/-- Pairs compare by their first item, then their second. -/
theorem cmp_pair (a b c d : ErlangTerm) : cmp (.tuple [a, b]) (.tuple [c, d]) = (cmp a c).then (cmp b d) := by
  rw [cmp_tuple]
  simp only [List.length_cons, List.length_nil, ite_true, cmps]
  cases cmp a c <;> cases cmp b d <;> rfl

theorem cmp_tuple_bin (xs : List ErlangTerm) (s : String) : cmp (.tuple xs) (.bin s) = .lt := by
  simp [cmp, ser, List.compareLex_cons_cons, Tok.cmp]; rfl

theorem cmp_bin_tuple (s : String) (xs : List ErlangTerm) : cmp (.bin s) (.tuple xs) = .gt := by
  simp [cmp, ser, List.compareLex_cons_cons, Tok.cmp]; rfl

def sort {α : Type} [Ord α] (xs : List α) : List α := xs.mergeSort fun a b => (compare a b).isLE

/-- Two lists sort to the same list exactly when they hold the same items as often. -/
theorem sort_eq_iff {α : Type} [Ord α] [Std.TransOrd α] [Std.LawfulEqOrd α] (xs ys : List α) :
    sort xs = sort ys ↔ xs.Perm ys := by
  constructor
  · intro h
    unfold sort at h
    exact (List.mergeSort_perm xs _).symm.trans (h ▸ List.mergeSort_perm ys _ :)
  · intro h
    have trans : ∀ a b c : α, (compare a b).isLE → (compare b c).isLE → (compare a c).isLE :=
      fun _ _ _ => Std.TransCmp.isLE_trans
    have total : ∀ a b : α, ((compare a b).isLE || (compare b a).isLE) = true := by
      intro a b
      rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := a) (b := b)]
      cases compare b a <;> rfl
    refine List.Perm.eq_of_pairwise (le := fun a b => (compare a b).isLE = true) ?_
      (List.pairwise_mergeSort trans total xs) (List.pairwise_mergeSort trans total ys)
      ((List.mergeSort_perm xs _).trans (h.trans (List.mergeSort_perm ys _).symm))
    intro a b _ _ hab hba
    exact Std.LawfulEqCmp.eq_of_compare (Std.OrientedCmp.isLE_antisymm hab hba)

end ErlangTerm

-- A display name: an index past the variants prints empty.
set_option linter.tazuna.silentDefault false in
/-- The atom of variant `k` of a declaration's variants. -/
def atomAt (decl : List Variant) (k : Nat) : String := ((decl[k]?).map (atomName ·.name)).getD ""

-- A display name: an index past the type table has no variants to print.
set_option linter.tazuna.silentDefault false in
/-- The variants of the declaration a `Ty.adt` names by its index. -/
def variantsAt (T : List TypeDecl) (i : Nat) : List Variant := (T[i]?.map (·.variants)).getD []

/-- The tag of a term Gleam makes for a variant: the atom, alone or at the head of a tuple. -/
def ErlangTerm.tag : ErlangTerm → Option String
  | .atom a => some a
  | .tuple (.atom a :: _) => some a
  | _ => none

attribute [local instance] lexOrd

section
variable (T : List TypeDecl)

mutual
/-- The Erlang term Gleam's Erlang target represents a value by. A bag, which has no Erlang form of its own, is the
list of its items in ascending order. -/
def Ty.erl : (t : Ty) → t.den0 → ErlangTerm
  | .int, n | .span, n => .int n
  | .str, s => .bin s.1
  | .bool, true => .atom "true"
  | .bool, false => .atom "false"
  | .list t, xs => .list (xs.map (Ty.erl t))
  | .bag t, xs => .list (ErlangTerm.sort (xs.map (Ty.erl t)))
  | .tuple ts, x => .tuple (Ty.erls ts x)
  | .adt i _ vs, x => Ty.erlAlts (variantsAt T i) 0 vs x
  | .table k v, x =>
    let ps := ErlangTerm.sort (x.1.map fun e => (Ty.erl k e.1, Ty.erl v e.2))
    .map (ps.map (·.1)) (ps.map (·.2))
  | .point _, d => .int d
  -- An id made fresh compares by when it was made (its step, then its label), before every id from outside, which
  -- compares by its name.
  | .id, .fresh s i => .tuple [.int s, .bin i.1]
  | .id, .named s => .bin s.1
  -- A fresh-id source is a counter.
  | .dsl .fresh _, n => .int (show Nat from n)
  | .param _, _ | .fn .., _ | .dsl .., _ => .atom "nil"
def Ty.erls : (ts : List Ty) → (Ty.semsWith Dsl.base ts).1 → List ErlangTerm
  | [], () => []
  | t :: ts, (x, xs) => Ty.erl t x :: Ty.erls ts xs
/-- A value of the variants `vs`, which are the declaration's variants from index `k` on: an atom for a variant
without fields, else a tuple of the atom and the fields. -/
def Ty.erlAlts (decl : List Variant) (k : Nat) : (vs : List (List Ty)) → (Ty.semAltsWith Dsl.base vs).1 → ErlangTerm
  | [], x => nomatch x
  | [] :: _, .inl () => .atom (atomAt decl k)
  | (f :: fs) :: _, .inl x => .tuple (.atom (atomAt decl k) :: Ty.erls (f :: fs) x)
  | _ :: vs, .inr y => Ty.erlAlts decl (k + 1) vs y
end

mutual
/-- Whether the canonical order on the type is total with `==` as its equality: the type is `comparable`, and the
variants of each custom type have distinct atoms, which Gleam's naming rules give and loading checks. -/
def Ty.ordered : Ty → Bool
  | .int | .str | .bool | .point _ | .id | .param _ | .span => true
  | .dsl k _ => k == .fresh
  | .list t | .bag t => Ty.ordered t
  | .tuple ts => Ty.ordereds ts
  | .adt i _ vs => decide (((List.range vs.length).map (atomAt (variantsAt T i))).Nodup) && Ty.orderedss vs
  | .table k v => Ty.ordered k && Ty.ordered v
  | .fn .. => false
def Ty.ordereds : List Ty → Bool
  | [] => true
  | t :: ts => Ty.ordered t && Ty.ordereds ts
def Ty.orderedss : List (List Ty) → Bool
  | [] => true
  | ts :: vs => Ty.ordereds ts && Ty.orderedss vs
end

/-- The canonical order: values compare as their Erlang terms do. -/
def Ty.cmp (t : Ty) (x y : t.den0) : Ordering := compare (Ty.erl T t x) (Ty.erl T t y)

end

section Lemmas

theorem listBeq_iff {α β : Type} {f : α → α → Bool} {g : α → β} (h : ∀ x y, f x y = true ↔ g x = g y) :
    ∀ xs ys : List α, listBeq f xs ys = true ↔ xs.map g = ys.map g
  | [], [] => by simp [listBeq]
  | [], _ :: _ | _ :: _, [] => by simp [listBeq]
  | x :: xs, y :: ys => by simp [listBeq, h, listBeq_iff h xs ys]

/-- Two lists are permutations of each other when they are as long and each item of one occurs as often in both. -/
theorem perm_iff_counts {α : Type} [DecidableEq α] :
    ∀ l₁ l₂ : List α, l₁.Perm l₂ ↔ l₁.length = l₂.length ∧ ∀ a ∈ l₁, l₁.count a = l₂.count a
  | l₁, l₂ => by
    refine ⟨fun h => ⟨h.length_eq, fun a _ => h.count_eq a⟩, ?_⟩
    induction l₁ generalizing l₂ with
    | nil =>
      rintro ⟨hl, -⟩
      cases l₂ with
      | nil => exact .nil
      | cons => simp at hl
    | cons a l₁ ih =>
      rintro ⟨hl, hc⟩
      have ha : a ∈ l₂ := by
        have := hc a List.mem_cons_self
        rw [List.count_cons] at this
        exact List.count_pos_iff.1 (by simp at this; omega)
      refine (List.Perm.cons a (ih (l₂.erase a) ⟨?_, ?_⟩)).trans (List.perm_cons_erase ha).symm
      · rw [List.length_erase_of_mem ha]; simp at hl; omega
      · intro b hb
        have := hc b (List.mem_cons_of_mem a hb)
        rw [List.count_cons] at this
        rw [List.count_erase]
        cases hab : (a == b) <;> simp only [hab, Bool.false_eq_true, ite_false, ite_true] at this ⊢ <;> omega

theorem bagBeq_iff {α β : Type} {f : α → α → Bool} {g : α → β} (h : ∀ x y, f x y = true ↔ g x = g y)
    (xs ys : List α) : bagBeq f xs ys = true ↔ (xs.map g).Perm (ys.map g) := by
  classical
  have hc : ∀ x l, countBy f x l = (l.map g).count (g x) := by
    intro x l
    rw [countBy, List.count, List.countP_map, List.countP_eq_length_filter]
    congr 1
    apply List.filter_congr
    intro y _
    show f x y = (g y == g x)
    rw [Bool.eq_iff_iff, h x y, beq_iff_eq, eq_comm]
  rw [perm_iff_counts]
  simp [bagBeq, hc, List.all_eq_true]

theorem lookupBy_some {κ ν : Type} {f : κ → κ → Bool} {k : κ} :
    ∀ {l : List (κ × ν)} {w : ν}, lookupBy f k l = some w → ∃ k', (k', w) ∈ l ∧ f k k' = true
  | [], _, h => by simp [lookupBy] at h
  | (k', v) :: l, w, h => by
    simp only [lookupBy] at h
    split at h
    · cases h; exact ⟨k', List.mem_cons_self, by assumption⟩
    · obtain ⟨k'', hm, hf⟩ := lookupBy_some h
      exact ⟨k'', List.mem_cons_of_mem _ hm, hf⟩

theorem lookupBy_of_mem {κ ν : Type} {f : κ → κ → Bool} {k : κ} :
    ∀ {l : List (κ × ν)} {e : κ × ν}, e ∈ l → f k e.1 = true → ∃ w, lookupBy f k l = some w
  | [], _, h, _ => by simp at h
  | (k', v) :: l, e, h, hf => by
    simp only [lookupBy]
    split
    · exact ⟨v, rfl⟩
    · rcases List.mem_cons.1 h with rfl | h
      · simp_all
      · exact lookupBy_of_mem h hf

theorem eq_of_nodup_fst {α β : Type} :
    ∀ {l : List (α × β)}, (l.map (·.1)).Nodup → ∀ {p q : α × β}, p ∈ l → q ∈ l → p.1 = q.1 → p = q
  | [], _, _, _, hp, _, _ => by simp at hp
  | r :: l, hn, p, q, hp, hq, he => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 hp with h1 | hp <;> rcases List.mem_cons.1 hq with h2 | hq
    · rw [h1, h2]
    · exact absurd ⟨q, hq, by rw [← he, h1]⟩ hn.1
    · exact absurd ⟨p, hp, by rw [he, h2]⟩ hn.1
    · exact eq_of_nodup_fst hn.2 hp hq he

theorem tableBeq_iff {κ ν : Type} {fk : κ → κ → Bool} {fv : ν → ν → Bool} {gk : κ → ErlangTerm} {gv : ν → ErlangTerm}
    (hk : ∀ a b, fk a b = true ↔ gk a = gk b) (hv : ∀ a b, fv a b = true ↔ gv a = gv b) {xs ys : List (κ × ν)}
    (hx : KeysUnique fk xs) (hy : KeysUnique fk ys) :
    tableBeq fk fv xs ys = true ↔
      (xs.map fun e => (gk e.1, gv e.2)).Perm (ys.map fun e => (gk e.1, gv e.2)) := by
  let P : κ × ν → ErlangTerm × ErlangTerm := fun e => (gk e.1, gv e.2)
  have nd : ∀ l, KeysUnique fk l → ((l.map P).map (·.1)).Nodup := by
    intro l hl
    simp only [List.map_map]
    unfold List.Nodup
    rw [List.pairwise_map]
    exact hl.imp fun h e => by have := (hk _ _).2 e; simp_all
  have ndP : ∀ l, KeysUnique fk l → (l.map P).Nodup := fun l hl => (nd l hl).of_map (·.1) fun _ _ h e => h (e ▸ rfl)
  show tableBeq fk fv xs ys = true ↔ (xs.map P).Perm (ys.map P)
  rw [perm_iff_counts]
  constructor
  · intro h
    simp only [tableBeq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    refine ⟨by simpa using h.1, ?_⟩
    intro a ha
    obtain ⟨⟨k, v⟩, he, rfl⟩ := List.mem_map.1 ha
    rw [(ndP xs hx).count_of_mem ha, (ndP ys hy).count_of_mem ?_]
    have := h.2 (k, v) he
    split at this
    · next w hw =>
      obtain ⟨k', hm, hkk⟩ := lookupBy_some hw
      exact List.mem_map.2 ⟨(k', w), hm, by simp [P, (hk _ _).1 hkk, (hv _ _).1 this]⟩
    · simp at this
  · rintro ⟨hlen, hc⟩
    simp only [tableBeq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨by simpa using hlen, ?_⟩
    intro ⟨k, v⟩ he
    have hpx := List.mem_map_of_mem (f := P) he
    have hm : P (k, v) ∈ ys.map P := by
      have := hc _ hpx
      rw [(ndP xs hx).count_of_mem hpx] at this
      exact List.count_pos_iff.1 (by omega)
    obtain ⟨⟨k', w⟩, hm', he'⟩ := List.mem_map.1 hm
    simp only [P, Prod.mk.injEq] at he'
    obtain ⟨w'', hw''⟩ := lookupBy_of_mem (f := fk) (k := k) hm' ((hk k k').2 he'.1.symm)
    obtain ⟨k'', hm'', hkk''⟩ := lookupBy_some hw''
    have heq : P (k'', w'') = P (k', w) :=
      eq_of_nodup_fst (nd ys hy) (List.mem_map_of_mem hm'') (List.mem_map_of_mem hm')
        (by simp [P, ← (hk _ _).1 hkk'', he'.1])
    simp only [P, Prod.mk.injEq] at heq
    rw [hw'']
    exact (hv v w'').2 (by rw [heq.2, he'.2])

theorem map_fst_snd_iff {α β : Type} :
    ∀ xs ys : List (α × β), (xs.map (·.1) = ys.map (·.1) ∧ xs.map (·.2) = ys.map (·.2)) ↔ xs = ys
  | [], [] => by simp
  | [], _ :: _ | _ :: _, [] => by simp
  | (a, b) :: xs, (c, d) :: ys => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq, ← map_fst_snd_iff xs ys]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨h1, h3⟩, h2, h4⟩
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩; exact ⟨⟨h1, h2⟩, h3, h4⟩

theorem find?_perm_unique {α : Type} {p : α → Bool} {l₁ l₂ : List α} (h : l₁.Perm l₂)
    (hu : ∀ a ∈ l₁, ∀ b ∈ l₁, p a = true → p b = true → a = b) : l₁.find? p = l₂.find? p := by
  cases h1 : l₁.find? p with
  | some a =>
    have ha := List.mem_of_find?_eq_some h1
    have hpa := List.find?_some h1
    cases h2 : l₂.find? p with
    | some b => exact congrArg some (hu a ha b (h.mem_iff.2 (List.mem_of_find?_eq_some h2)) hpa (List.find?_some h2))
    | none => exact absurd hpa (by simpa using List.find?_eq_none.1 h2 a (h.mem_iff.1 ha))
  | none =>
    cases h2 : l₂.find? p with
    | some b =>
      have hb := List.mem_of_find?_eq_some h2
      exact absurd (List.find?_some h2) (by simpa using List.find?_eq_none.1 h1 b (h.mem_iff.2 hb))
    | none => rfl

end Lemmas

section
variable (T : List TypeDecl)

theorem Ty.erlAlts_tag (decl : List Variant) :
    ∀ (j : Nat) (vs : List (List Ty)) (y : (Ty.semAltsWith Dsl.base vs).1),
      ∃ m < vs.length, (Ty.erlAlts T decl j vs y).tag = some (atomAt decl (j + m))
  | _, [], y => nomatch y
  | j, [] :: _, .inl () => ⟨0, by simp, by simp [Ty.erlAlts, ErlangTerm.tag]⟩
  | j, (_ :: _) :: _, .inl _ => ⟨0, by simp, by simp [Ty.erlAlts, ErlangTerm.tag]⟩
  | j, _ :: vs, .inr y => by
    obtain ⟨m, hm, h⟩ := Ty.erlAlts_tag decl (j + 1) vs y
    exact ⟨m + 1, by simp; omega, by simp only [Ty.erlAlts]; rw [h]; congr 2; omega⟩

theorem Ty.erlAlts_tag_inl (decl : List Variant) (j : Nat) (fs : List Ty) (vs : List (List Ty))
    (x : (Ty.semsWith Dsl.base fs).1) :
    (Ty.erlAlts T decl j (fs :: vs) (.inl x)).tag = some (atomAt decl j) := by
  cases fs with
  | nil => cases x; rfl
  | cons => rfl

theorem atoms_head {decl : List Variant} {j n : Nat} (hd : ((List.range (n + 1)).map fun m => atomAt decl (j + m)).Nodup) :
    (∀ m < n, atomAt decl j ≠ atomAt decl (j + 1 + m)) ∧ ((List.range n).map fun m => atomAt decl (j + 1 + m)).Nodup := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.nodup_cons] at hd
  have e : ((fun m => atomAt decl (j + m)) ∘ Nat.succ) = fun m => atomAt decl (j + 1 + m) := by
    funext m; show atomAt decl (j + (m + 1)) = _; congr 1; omega
  rw [e] at hd
  refine ⟨fun m hm h => hd.1 (List.mem_map.2 ⟨m, List.mem_range.2 hm, ?_⟩), hd.2⟩
  simp only [Nat.add_zero]; exact h.symm

mutual
/-- `==` is equality of Erlang terms on every ordered type. -/
theorem Ty.erl_iff : (t : Ty) → t.ordered T = true → (x y : t.den0) →
    ((Ty.semWith Dsl.base t).2 x y = true ↔ t.erl T x = t.erl T y)
  | .int, _, x, y | .span, _, x, y => (beq_iff_eq (α := Int) (a := x) (b := y)).trans ⟨congrArg ErlangTerm.int, ErlangTerm.int.inj⟩
  | .str, _, x, y => (beq_iff_eq (α := Str) (a := x) (b := y)).trans ⟨fun h => h ▸ rfl, fun h => Subtype.ext (ErlangTerm.bin.inj h)⟩
  | .point _, _, x, y => (beq_iff_eq (α := Int) (a := x) (b := y)).trans ⟨congrArg ErlangTerm.int, ErlangTerm.int.inj⟩
  | .param _, _, x, y => by simp [Ty.semWith, Ty.erl]
  | .bool, _, x, y => by cases x <;> cases y <;> simp [Ty.semWith, Ty.erl]
  | .id, _, x, y => by cases x <;> cases y <;> simp [Ty.semWith, Ty.erl, Subtype.ext_iff]; omega
  | .list t, h, xs, ys => by
    show listBeq _ xs ys = true ↔ ErlangTerm.list _ = ErlangTerm.list _
    rw [ErlangTerm.list.injEq]
    exact listBeq_iff (Ty.erl_iff t h) xs ys
  | .bag t, h, xs, ys => by
    show bagBeq _ xs ys = true ↔ ErlangTerm.list _ = ErlangTerm.list _
    rw [ErlangTerm.list.injEq, ErlangTerm.sort_eq_iff]
    exact bagBeq_iff (Ty.erl_iff t h) xs ys
  | .tuple ts, h, x, y => by
    show _ ↔ ErlangTerm.tuple _ = ErlangTerm.tuple _
    rw [ErlangTerm.tuple.injEq]
    exact Ty.erls_iff ts h x y
  | .adt i _ vs, h, x, y => by
    simp only [Ty.ordered, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Ty.erlAlts_iff (variantsAt T i) 0 vs h.2 (by simpa using h.1) x y
  | .table k v, h, x, y => by
    simp only [Ty.ordered, Bool.and_eq_true] at h
    show tableBeq _ _ x.1 y.1 = true ↔ ErlangTerm.map _ _ = ErlangTerm.map _ _
    rw [ErlangTerm.map.injEq, map_fst_snd_iff, ErlangTerm.sort_eq_iff]
    exact tableBeq_iff (Ty.erl_iff k h.1) (Ty.erl_iff v h.2) x.2 y.2
  | .dsl k _, h, x, y => by
    cases k <;> simp [Ty.ordered] at h
    exact (beq_iff_eq (α := Nat) (a := x) (b := y)).trans
      ⟨fun e => congrArg (fun n : Nat => ErlangTerm.int n) e, fun e => Int.ofNat_inj.1 (ErlangTerm.int.inj e)⟩
  | .fn .., h, _, _ => by simp [Ty.ordered] at h
theorem Ty.erls_iff : (ts : List Ty) → Ty.ordereds T ts = true → (x y : (Ty.semsWith Dsl.base ts).1) →
    ((Ty.semsWith Dsl.base ts).2 x y = true ↔ Ty.erls T ts x = Ty.erls T ts y)
  | [], _, (), () => by simp [Ty.semsWith, Ty.erls]
  | t :: ts, h, (x, xs), (y, ys) => by
    simp only [Ty.ordereds, Bool.and_eq_true] at h
    show ((Ty.semWith Dsl.base t).2 x y && (Ty.semsWith Dsl.base ts).2 xs ys) = true ↔ _
    simp only [Bool.and_eq_true, Ty.erls, List.cons.injEq, Ty.erl_iff t h.1 x y, Ty.erls_iff ts h.2 xs ys]
theorem Ty.erlAlts_iff (decl : List Variant) : (j : Nat) → (vs : List (List Ty)) → Ty.orderedss T vs = true →
    ((List.range vs.length).map fun m => atomAt decl (j + m)).Nodup →
    (x y : (Ty.semAltsWith Dsl.base vs).1) →
    ((Ty.semAltsWith Dsl.base vs).2 x y = true ↔ Ty.erlAlts T decl j vs x = Ty.erlAlts T decl j vs y)
  | _, [], _, _, x, _ => nomatch x
  | j, [] :: vs, _, _, .inl (), .inl () => by simp [Ty.semAltsWith, Carrier.sum, Ty.semsWith, Ty.erlAlts]
  | j, (f :: fs) :: vs, h, _, .inl x, .inl y => by
    simp only [Ty.orderedss, Bool.and_eq_true] at h
    show (Ty.semsWith Dsl.base (f :: fs)).2 x y = true ↔ _
    simp only [Ty.erlAlts, ErlangTerm.tuple.injEq, List.cons.injEq, true_and]
    exact Ty.erls_iff (f :: fs) h.1 x y
  | j, fs :: vs, h, hd, .inr x, .inr y => by
    simp only [Ty.orderedss, Bool.and_eq_true] at h
    simp only [Ty.semAltsWith, Carrier.sum, Ty.erlAlts]
    exact Ty.erlAlts_iff decl (j + 1) vs h.2 (atoms_head hd).2 x y
  | j, fs :: vs, _, hd, .inl x, .inr y => by
    simp only [Ty.semAltsWith, Carrier.sum, Bool.false_eq_true, false_iff]
    intro heq
    obtain ⟨m, hm, ht⟩ := Ty.erlAlts_tag T decl (j + 1) vs y
    have := Ty.erlAlts_tag_inl T decl j fs vs x
    rw [heq] at this
    simp only [Ty.erlAlts] at this
    rw [ht, Option.some.injEq] at this
    exact (atoms_head hd).1 m hm this.symm
  | j, fs :: vs, _, hd, .inr x, .inl y => by
    simp only [Ty.semAltsWith, Carrier.sum, Bool.false_eq_true, false_iff]
    intro heq
    obtain ⟨m, hm, ht⟩ := Ty.erlAlts_tag T decl (j + 1) vs x
    have := Ty.erlAlts_tag_inl T decl j fs vs y
    rw [← heq] at this
    simp only [Ty.erlAlts] at this
    rw [ht, Option.some.injEq] at this
    exact (atoms_head hd).1 m hm this.symm
end

/-- The canonical order is a total order on the values of an ordered type, with `==` as its equality. -/
instance Ty.cmp_trans (t : Ty) : Std.TransCmp (Ty.cmp T t) where
  eq_swap := Std.OrientedCmp.eq_swap (cmp := (compare : ErlangTerm → ErlangTerm → Ordering))
  isLE_trans := Std.TransCmp.isLE_trans (cmp := (compare : ErlangTerm → ErlangTerm → Ordering))

theorem Ty.cmp_eq_iff {t : Ty} (h : t.ordered T = true) (x y : t.den0) :
    Ty.cmp T t x y = .eq ↔ (Ty.semWith Dsl.base t).2 x y = true := by
  rw [Ty.erl_iff T t h, Ty.cmp]
  exact Std.LawfulEqCmp.compare_eq_iff_eq

end

section
variable (T : List TypeDecl)

/-- The values in the canonical order. -/
def Ty.sortBy (t : Ty) (xs : List t.den0) : List t.den0 := xs.mergeSort fun a b => (Ty.cmp T t a b).isLE

/-- A table's entries in the canonical order of their keys. -/
def Ty.sortKeys (k v : Ty) (xs : List (k.den0 × v.den0)) : List (k.den0 × v.den0) :=
  xs.mergeSort fun a b => (Ty.cmp T k a.1 b.1).isLE

theorem keysUnique_iff {κ ν : Type} {fk : κ → κ → Bool} {gk : κ → ErlangTerm} (hk : ∀ a b, fk a b = true ↔ gk a = gk b)
    (l : List (κ × ν)) : KeysUnique fk l ↔ (l.map fun e => gk e.1).Nodup := by
  unfold KeysUnique List.Nodup
  rw [List.pairwise_map]
  constructor
  · exact fun h => h.imp fun h e => by have := (hk _ _).2 e; simp_all
  · refine fun h => h.imp fun h => ⟨?_, ?_⟩
    · cases e : fk _ _
      · rfl
      · exact absurd ((hk _ _).1 e) h
    · cases e : fk _ _
      · rfl
      · exact absurd ((hk _ _).1 e).symm h

end

section
variable {α : Type}

/-- `ks` with `k` added at the end, unless `eq` finds `k` equal to one of them either way round. -/
def dedupStep (eq : α → α → Bool) (ks : List α) (k : α) : List α :=
  if ks.any (fun k' => eq k k' || eq k' k) then ks else ks ++ [k]

/-- A list with each value's later repeats under `eq`, either way round, dropped: no two values left are equal under
`eq` in either order, whether or not `eq` is symmetric. -/
def dedupBy (eq : α → α → Bool) (xs : List α) : List α := xs.foldl (dedupStep eq) []

/-- No two values deduplicating leaves are equal under `eq`, in either order. -/
theorem dedupBy_unique (eq : α → α → Bool) (xs : List α) :
    (dedupBy eq xs).Pairwise fun a b => eq a b = false ∧ eq b a = false := by
  suffices ∀ acc : List α, acc.Pairwise (fun a b => eq a b = false ∧ eq b a = false) →
      (xs.foldl (dedupStep eq) acc).Pairwise fun a b => eq a b = false ∧ eq b a = false from
    this [] List.Pairwise.nil
  induction xs with
  | nil => exact fun _ h => h
  | cons k xs ih =>
    intro acc h
    simp only [List.foldl_cons, dedupStep]
    split
    · exact ih acc h
    · rename_i hany
      refine ih _ (List.pairwise_append.2 ⟨h, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩)
      rw [List.mem_singleton] at hb; subst hb
      simp only [List.any_eq_true, Bool.or_eq_true, not_exists, not_and, not_or, Bool.not_eq_true] at hany
      exact ⟨(hany a ha).2, (hany a ha).1⟩

theorem dedupBy_pairwise (eq : α → α → Bool) (xs : List α) : (dedupBy eq xs).Pairwise fun a b => eq b a = false :=
  (dedupBy_unique eq xs).imp (·.2)

theorem mem_foldl_dedup {α : Type} (eq : α → α → Bool) (x : α) : (xs acc : List α) →
    x ∈ xs.foldl (dedupStep eq) acc → x ∈ acc ∨ x ∈ xs
  | [], _, h => .inl h
  | k :: xs, acc, h => by
    simp only [List.foldl_cons] at h
    rcases mem_foldl_dedup eq x xs _ h with h | h
    · unfold dedupStep at h
      split at h
      · exact .inl h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · rw [List.mem_singleton] at h; exact .inr (h ▸ List.mem_cons_self)
    · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_of_mem_dedupBy {α : Type} (eq : α → α → Bool) (xs : List α) {x : α} (h : x ∈ dedupBy eq xs) : x ∈ xs := by
  simpa using mem_foldl_dedup eq x xs [] h

/-- Deduplicating keeps, for each value, one that `eq` finds equal to it, where `eq` finds each value equal to itself
and is symmetric. -/
theorem exists_mem_dedupBy {eq : α → α → Bool} (hrefl : ∀ a, eq a a = true) (hsymm : ∀ a b, eq a b = true → eq b a = true)
    {xs : List α} {x : α} (h : x ∈ xs) : ∃ y ∈ dedupBy eq xs, eq x y = true := by
  suffices ∀ acc : List α, (x ∈ xs ∨ ∃ y ∈ acc, eq x y = true) →
      ∃ y ∈ xs.foldl (dedupStep eq) acc, eq x y = true from this [] (.inl h)
  clear h
  induction xs with
  | nil =>
    rintro acc (h | h)
    · cases h
    · exact h
  | cons k xs ih =>
    intro acc h
    simp only [List.foldl_cons]
    refine ih _ ?_
    unfold dedupStep
    rcases h with h | ⟨y, hy, hxy⟩
    · rcases List.mem_cons.1 h with rfl | h
      · split
        · rename_i hany
          obtain ⟨y, hy, hxy⟩ := List.any_eq_true.1 hany
          rw [Bool.or_eq_true] at hxy
          exact .inr ⟨y, hy, hxy.elim id (hsymm _ _)⟩
        · exact .inr ⟨x, List.mem_append_right _ (List.mem_singleton_self _), hrefl x⟩
      · exact .inl h
    · split
      · exact .inr ⟨y, hy, hxy⟩
      · exact .inr ⟨y, List.mem_append_left _ hy, hxy⟩

section
variable {eq : α → α → Bool} (heq : ∀ a b, eq a b = true ↔ a = b)
include heq

theorem mem_dedupBy (xs : List α) (x : α) : x ∈ dedupBy eq xs ↔ x ∈ xs := by
  suffices ∀ acc : List α, x ∈ xs.foldl (dedupStep eq) acc ↔ x ∈ acc ∨ x ∈ xs by
    have := this []; simp only [List.not_mem_nil, false_or] at this; exact this
  induction xs with
  | nil => simp
  | cons k xs ih =>
    intro acc
    simp only [List.foldl_cons, dedupStep]
    split
    · rename_i hany
      rw [ih]
      obtain ⟨a, ha, hka⟩ := List.any_eq_true.1 hany
      have hka : k = a := by rw [Bool.or_eq_true, heq, heq] at hka; exact hka.elim id Eq.symm
      rw [hka] at *
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · rintro (h | h)
        · exact .inl h
        · rcases List.mem_cons.1 h with rfl | h
          · exact .inl ha
          · exact .inr h
    · rw [ih]; simp [or_assoc]

/-- Under an equality that is equality of values, deduplicating reordered lists gives reordered lists. -/
theorem dedupBy_perm {xs ys : List α} (h : xs.Perm ys) : (dedupBy eq xs).Perm (dedupBy eq ys) := by
  have nd : ∀ zs : List α, (dedupBy eq zs).Nodup := fun zs =>
    (dedupBy_pairwise eq zs).imp fun {a _} hab e => by subst e; rw [(heq a a).2 rfl] at hab; cases hab
  exact (List.perm_ext_iff_of_nodup (nd xs) (nd ys)).2 fun x => by
    rw [mem_dedupBy heq, mem_dedupBy heq]; exact h.mem_iff

end

end

section
variable (T : List TypeDecl)

/-- The keys of a bag of an ordered type, each once, in the canonical order, strictly increase. -/
theorem sortBy_dedup_lt {t : Ty} (ht : t.ordered T = true) (xs : List t.den0) :
    (Ty.sortBy T t (dedupBy (Ty.semWith Dsl.base t).2 xs)).Pairwise fun a b => Ty.cmp T t a b = .lt := by
  have hnd : (dedupBy (Ty.semWith Dsl.base t).2 xs).Pairwise fun a b => Ty.cmp T t a b ≠ .eq :=
    (dedupBy_pairwise _ xs).imp fun h e => by
      rw [(Ty.cmp_eq_iff T ht _ _).1 (Std.OrientedCmp.eq_symm e)] at h; cases h
  have hp := List.mergeSort_perm (dedupBy (Ty.semWith Dsl.base t).2 xs) (fun a b => (Ty.cmp T t a b).isLE)
  have hle := List.pairwise_mergeSort (le := fun a b => (Ty.cmp T t a b).isLE)
    (fun _ _ _ h1 h2 => Std.TransCmp.isLE_trans h1 h2)
    (fun a b => by
      cases h : Ty.cmp T t a b with
      | gt => have := Std.OrientedCmp.gt_iff_lt.1 h; simp [this]
      | _ => simp) (dedupBy (Ty.semWith Dsl.base t).2 xs)
  have hne := hnd.perm hp.symm (fun h e => h (Std.OrientedCmp.eq_symm e))
  unfold Ty.sortBy
  exact (hle.and hne).imp fun ⟨h1, h2⟩ => by cases e : Ty.cmp T t _ _ <;> simp_all

end

-- Constructor atoms as gleam 1.19 compiles them, and terms in the order Erlang's `lists:sort` gives (checked with erl).
#guard ["HTTPError", "Ab", "AB", "A1b", "A1B", "ABC", "Abc2Def", "True", "None"].map atomName ==
  ["h_t_t_p_error", "ab", "a_b", "a1b", "a1_b", "a_b_c", "abc2_def", "true", "none"]
#guard ErlangTerm.sort ([.atom "h_t_t_p_error", .atom "ab", .atom "a_b", .atom "a1b", .atom "a1_b", .atom "a_b_c",
    .atom "abc2_def", .tuple [.atom "some", .int 1], .tuple [.atom "error", .int 2], .tuple [.atom "ok", .int 1],
    .atom "none", .tuple [.atom "a", .int 1, .int 2], .list [], .list [.int 1], .bin "a", .map [.int 1] [.int 2],
    .int 3, .bin "\u00e9", .bin "z"] : List ErlangTerm) ==
  [.int 3, .atom "a1_b", .atom "a1b", .atom "a_b", .atom "a_b_c", .atom "ab", .atom "abc2_def", .atom "h_t_t_p_error",
    .atom "none", .tuple [.atom "error", .int 2], .tuple [.atom "ok", .int 1], .tuple [.atom "some", .int 1],
    .tuple [.atom "a", .int 1, .int 2], .map [.int 1] [.int 2], .list [], .list [.int 1], .bin "a", .bin "z",
    .bin "\u00e9"]
-- None is an atom and Some(1) a tuple, so None comes first; reordering a bag leaves it equal.
#guard Ty.cmp prelude (Ty.option .int) (.inr (.inl ())) (.inl ((1 : Int), ())) == .lt
#guard Ty.cmp prelude (.bag .int) ([2, 1] : List Int) ([1, 2] : List Int) == .eq

section
variable (T : List TypeDecl)

mutual
/-- The ids a value holds, in the order its wire form writes them. -/
def idsOf : (t : Ty) → t.den0 → List IdV
  | .list t, xs => xs.flatMap (idsOf t)
  | .bag t, xs => (Ty.sortBy T t xs).flatMap (idsOf t)
  | .tuple ts, x => idsOfs ts x
  | .adt _ _ vs, x => idsOfAlts vs x
  | .table k v, x => (Ty.sortKeys T k v x.1).flatMap fun (a, b) => idsOf k a ++ idsOf v b
  | .id, n => [n]
  | .int, _ | .str, _ | .point _, _ | .fn .., _ | .param _, _ | .dsl .., _ | .span, _ | .bool, _ => []
def idsOfs : (ts : List Ty) → (Ty.semsWith Dsl.base ts).1 → List IdV
  | [], () => []
  | t :: ts, (x, xs) => idsOf t x ++ idsOfs ts xs
def idsOfAlts : (vs : List (List Ty)) → (Ty.semAltsWith Dsl.base vs).1 → List IdV
  | [], x => nomatch x
  | fs :: _, .inl x => idsOfs fs x
  | _ :: vs, .inr y => idsOfAlts vs y
end

end

end Tazuna.Ir
