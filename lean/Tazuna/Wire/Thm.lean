import Tazuna.Wire

namespace Tazuna.Trace

/-- Input a printed value may be followed by inside a printed text. -/
def Stop (rest : List Char) : Prop := ∀ c ∈ rest.head?, c = ',' ∨ c = ']' ∨ c = '}'

theorem skipWs_stop {rest : List Char} (h : Stop rest) : skipWs rest = rest := by
  match rest, h with
  | [], _ => rfl
  | c :: cs, h =>
    have := h c rfl
    simp only [skipWs, isWs]
    rcases this with rfl | rfl | rfl <;> simp

theorem stop_nil : Stop [] := by simp [Stop]
theorem stop_comma (r : List Char) : Stop (',' :: r) := by simp [Stop]
theorem stop_close (r : List Char) : Stop (']' :: r) := by simp [Stop]
theorem stop_brace (r : List Char) : Stop ('}' :: r) := by simp [Stop]

/-! ### Strings -/

theorem hexVal_hexDigit : ∀ d < 16, hexVal (hexDigit d) = some d := by decide

theorem strBody_esc (acc : List Char) (c : Char) (cs : List Char) :
    strBody acc (escChar c ++ cs) = strBody (c :: acc) cs := by
  unfold escChar
  split
  · subst_vars; simp only [List.cons_append, List.nil_append]; rw [strBody]
  split
  · subst_vars; simp only [List.cons_append, List.nil_append]; rw [strBody]
  split
  · subst_vars; simp only [List.cons_append, List.nil_append]; rw [strBody]
  split
  · subst_vars; simp only [List.cons_append, List.nil_append]; rw [strBody]
  split
  · rename_i h5
    have hn : c.toNat < 32 := h5
    simp only [List.cons_append, List.nil_append]
    rw [strBody]
    simp only
    rw [show hex4 '0' '0' (hexDigit (c.toNat / 16)) (hexDigit (c.toNat % 16)) = some c.toNat by
      simp only [hex4, hexVal_hexDigit _ (by omega : c.toNat / 16 < 16), hexVal_hexDigit _ (by omega : c.toNat % 16 < 16)]
      simp [hexVal]; omega]
    simp only [show c.toNat < 55296 ∨ 57344 ≤ c.toNat from Or.inl (by omega), ite_true, Char.ofNat_toNat]
  · rename_i h1 h2 h3 h4 h5
    simp only [List.cons_append, List.nil_append]
    rw [strBody] <;> simp_all
    intro h; exact absurd h (by simpa using h5)

theorem strBody_escChar (acc cs rest : List Char) :
    strBody acc (cs.flatMap escChar ++ '"' :: rest) = .ok (String.ofList (acc.reverse ++ cs), rest) := by
  induction cs generalizing acc with
  | nil => simp [strBody]
  | cons c cs ih => simp [List.append_assoc, strBody_esc, ih]

theorem strBody_strChars (s : String) (rest : List Char) :
    strBody [] (s.toList.flatMap escChar ++ '"' :: rest) = .ok (s, rest) := by
  simp [strBody_escChar]

/-! ### Numbers -/

theorem digit_facts : ∀ d < 10, isDigit (Nat.digitChar d) = true ∧ (Nat.digitChar d).toNat - '0'.toNat = d ∧
    (Nat.digitChar d ≠ '-') ∧ (d ≠ 0 → '1' ≤ Nat.digitChar d ∧ Nat.digitChar d ≤ '9') := by decide

theorem digitsFrom_natChars (acc n : Nat) (rest : List Char) :
    digitsFrom acc (natChars n ++ rest) = digitsFrom (acc * 10 ^ (natChars n).length + n) rest := by
  induction n using Nat.strongRecOn generalizing acc rest with
  | _ n ih =>
    rw [natChars]
    split
    · rename_i h
      obtain ⟨h1, h2, -⟩ := digit_facts n h
      rw [List.singleton_append, digitsFrom]; simp only [h1, ↓reduceIte]; rw [h2]
      simp only [List.length_singleton, Nat.pow_one]
      rw [Nat.mul_comm 10 acc]
    · rename_i h
      have h10 : n / 10 < n := by omega
      obtain ⟨h1, h2, -⟩ := digit_facts (n % 10) (by omega)
      rw [List.append_assoc, ih _ h10, List.singleton_append, digitsFrom]; simp only [h1, ↓reduceIte]; rw [h2]
      simp only [List.length_append, List.length_singleton, Nat.pow_succ]
      congr 1
      have := Nat.div_add_mod n 10
      rw [Nat.mul_add, Nat.add_assoc, this]
      congr 1
      rw [Nat.mul_comm (10 ^ _) 10, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm acc 10]

theorem digitsFrom_stop (acc : Nat) {rest : List Char} (h : Stop rest) : digitsFrom acc rest = (acc, rest) := by
  match rest, h with
  | [], _ => rfl
  | c :: cs, h => rcases h c rfl with rfl | rfl | rfl <;> simp [digitsFrom, isDigit]

/-- The first character of a number's digits: `0` alone, otherwise 1 to 9. -/
theorem natChars_head (n : Nat) : (n = 0 ∧ natChars n = ['0']) ∨
    ∃ c cs, natChars n = c :: cs ∧ '1' ≤ c ∧ c ≤ '9' ∧ c.toNat - '0'.toNat ≠ 0 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · left; exact ⟨rfl, by rw [natChars]; rfl⟩
    right
    rw [natChars]
    split
    · rename_i h
      obtain ⟨-, h2, -, h3⟩ := digit_facts n h
      exact ⟨_, [], rfl, (h3 (by omega)).1, (h3 (by omega)).2, by omega⟩
    · rename_i h
      rcases ih (n / 10) (by omega) with ⟨h0, -⟩ | ⟨c, cs, hc, h1, h2, h3⟩
      · omega
      · exact ⟨c, cs ++ _, by rw [hc]; rfl, h1, h2, h3⟩

theorem natPart_natChars (n : Nat) {rest : List Char} (h : Stop rest) :
    natPart (natChars n ++ rest) = .ok (n, rest) := by
  have done : ∀ m, (match (generalizing := false) rest with
      | c :: _ => if c = '.' ∨ c = 'e' ∨ c = 'E' then Except.error (rest, "a number has a fraction or an exponent")
        else Except.ok (m, skipWs rest)
      | [] => Except.ok (m, [])) = (Except.ok (m, rest) : Res Nat) := by
    intro m
    cases rest with
    | nil => rfl
    | cons c cs => rcases h c rfl with rfl | rfl | rfl <;> simp [skipWs, isWs]
  rcases natChars_head n with ⟨rfl, h0⟩ | ⟨c, cs, hc, h1, h2, h3⟩
  · rw [h0]; simp only [List.cons_append, List.nil_append, natPart]; exact done 0
  · have hd := digitsFrom_natChars 0 n rest
    rw [hc, digitsFrom_stop _ h] at hd
    rw [hc]
    simp only [List.cons_append, natPart]
    split
    · rename_i heq; cases heq; simp at h3
    · rename_i heq; cases heq
      simp only [show '1' ≤ c ∧ c ≤ '9' from ⟨h1, h2⟩, and_self, ↓reduceIte]
      have : digitsFrom (c.toNat - '0'.toNat) (cs ++ rest) = (n, rest) := by
        have hdig : isDigit c = true := by simp [isDigit, Char.le_trans (show '0' ≤ '1' by decide) h1, h2]
        simpa [digitsFrom, hdig] using hd
      simp only [this]; exact done n
    · rename_i heq; cases heq

theorem numPart_intChars (i : Int) {rest : List Char} (h : Stop rest) :
    numPart (intChars i ++ rest) = .ok (i, rest) := by
  cases i with
  | ofNat n =>
    simp only [intChars]
    rcases natChars_head n with ⟨rfl, h0⟩ | ⟨c, cs, hc, h1, h2, -⟩
    · rw [numPart.eq_2 _ (by rw [h0]; simp), natPart_natChars 0 h]; rfl
    · have hne : c ≠ '-' := by intro e; subst e; simp at h1
      rw [numPart.eq_2 _ (by rw [hc]; simpa using hne), natPart_natChars n h]; rfl
  | negSucc n =>
    simp only [intChars, List.cons_append, numPart, natPart_natChars _ h]
    rfl

/-! ### Values -/

mutual
/-- The depth of `value`, `items` and `members` calls reading the value's text. -/
def Wire.cost : Wire → Nat
  | .arr ws => Wire.costs ws + 1
  | .obj kvs => Wire.costKvs kvs + 1
  | .null | .bool _ | .num _ | .str _ => 1
def Wire.costs : List Wire → Nat
  | [] => 0
  | w :: ws => max w.cost (Wire.costs ws) + 1
def Wire.costKvs : List (String × Wire) → Nat
  | [] => 0
  | (_, w) :: kvs => max w.cost (Wire.costKvs kvs) + 1
end

theorem digit_head {c : Char} (h1 : '0' ≤ c) (h2 : c ≤ '9') :
    isWs c = false ∧ c ≠ ']' ∧ c ≠ '}' ∧ c ≠ ',' ∧ c ≠ '[' ∧ c ≠ '{' ∧ c ≠ '"' ∧ c ≠ 'f' ∧ c ≠ 't' ∧ c ≠ 'n' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [isWs, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> rintro rfl <;> exact absurd h1 (by decide)
  all_goals rintro rfl; first | exact absurd h1 (by decide) | exact absurd h2 (by decide)

/-- A printed number starts with `-` or a digit. -/
theorem intChars_head (n : Int) : ∃ c t, intChars n = c :: t ∧ (c = '-' ∨ ('0' ≤ c ∧ c ≤ '9')) := by
  cases n with
  | negSucc n => exact ⟨_, _, rfl, .inl rfl⟩
  | ofNat n =>
    rcases natChars_head n with ⟨rfl, h0⟩ | ⟨c, cs, hc, h1, h2, -⟩
    · exact ⟨'0', [], by simp [intChars, h0], .inr ⟨by decide, by decide⟩⟩
    · exact ⟨c, cs, by simp [intChars, hc], .inr ⟨Char.le_trans (show '0' ≤ '1' by decide) h1, h2⟩⟩

/-- A printed value starts with a character that is not a space and closes nothing. -/
theorem chars_head (w : Wire) : ∃ c t, w.chars = c :: t ∧ isWs c = false ∧ c ≠ ']' ∧ c ≠ '}' ∧ c ≠ ',' := by
  cases w with
  | null => exact ⟨_, _, rfl, rfl, by decide, by decide, by decide⟩
  | bool b => cases b <;> exact ⟨_, _, rfl, rfl, by decide, by decide, by decide⟩
  | str s => exact ⟨_, _, rfl, rfl, by decide, by decide, by decide⟩
  | arr ws => exact ⟨_, _, rfl, rfl, by decide, by decide, by decide⟩
  | obj kvs => exact ⟨_, _, rfl, rfl, by decide, by decide, by decide⟩
  | num n =>
    obtain ⟨c, t, ht, rfl | ⟨h1, h2⟩⟩ := intChars_head n
    · exact ⟨_, _, ht, rfl, by decide, by decide, by decide⟩
    · obtain ⟨a, b, c', d, -⟩ := digit_head h1 h2
      exact ⟨c, t, ht, a, b, c', d⟩

theorem skipWs_chars (w : Wire) (rest : List Char) : skipWs (w.chars ++ rest) = w.chars ++ rest := by
  obtain ⟨c, t, h, hw, -⟩ := chars_head w
  rw [h]; simp [skipWs, hw]

theorem keysAscend_iff {α : Type} {kvs : List (String × α)} : KeysAscend kvs ↔ (kvs.map Prod.fst).Pairwise (· < ·) :=
  List.pairwise_map.symm

theorem memberChars_fst (kvs : List (String × Wire)) : (Wire.memberChars kvs).map Prod.fst = kvs.map Prod.fst := by
  induction kvs with
  | nil => rfl
  | cons kv kvs ih => obtain ⟨k, w⟩ := kv; simp [Wire.memberChars, ih]

theorem memberChars_texts (kvs : List (String × Wire)) :
    (Wire.memberChars kvs).map (fun (k, t) => strChars k ++ ':' :: t) =
      kvs.map fun kw => strChars kw.1 ++ ':' :: kw.2.chars := by
  induction kvs with
  | nil => rfl
  | cons kv kvs ih => obtain ⟨k, w⟩ := kv; simp [Wire.memberChars, ih]

theorem fuel_succ {n fuel : Nat} (h : n + 1 ≤ fuel) : ∃ f, fuel = f + 1 ∧ n ≤ f := ⟨fuel - 1, by omega, by omega⟩

mutual
theorem value_chars (w : Wire) (fuel : Nat) (hf : w.cost ≤ fuel) (hc : w.Canonical) (rest : List Char)
    (hr : Stop rest) : value fuel (w.chars ++ rest) = .ok (w, rest) := by
  match w with
  | .null =>
    obtain ⟨f, rfl, -⟩ := fuel_succ hf
    simp [Wire.chars, value, skipWs_stop hr]
  | .bool true =>
    obtain ⟨f, rfl, -⟩ := fuel_succ hf
    simp [Wire.chars, value, skipWs_stop hr]
  | .bool false =>
    obtain ⟨f, rfl, -⟩ := fuel_succ hf
    simp [Wire.chars, value, skipWs_stop hr]
  | .str s =>
    obtain ⟨f, rfl, -⟩ := fuel_succ hf
    simp [Wire.chars, strChars, value, strBody_strChars, skipWs_stop hr, Except.map]
  | .num n =>
    obtain ⟨f, rfl, -⟩ := fuel_succ hf
    obtain ⟨c, t, ht, hd⟩ := intChars_head n
    have hn := numPart_intChars n hr
    simp only [Wire.chars]
    rw [ht] at hn ⊢
    have hc' : c = '-' ∨ isDigit c = true := by
      rcases hd with h | ⟨h1, h2⟩
      · exact .inl h
      · exact .inr (by simp [isDigit, h1, h2])
    unfold value
    split
    all_goals first
      | (rename_i heq; simp at heq; done)
      | (rename_i heq; simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, -⟩ := heq
         exact absurd hd (by decide))
      | skip
    rename_i heq
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    simp only [List.cons_append] at hn
    simp [hc', hn, Except.map]
  | .arr ws =>
    obtain ⟨f, rfl, hf'⟩ := fuel_succ hf
    simp only [Wire.chars, List.cons_append, List.append_assoc, List.nil_append]
    rw [value]
    match ws, hf', hc with
    | [], _, _ => simp [Wire.itemChars, commaJoin, skipWs, isWs, skipWs_stop hr]
    | w :: ws, hf, hc =>
      obtain ⟨c, t, ht, hw, hb, -⟩ := chars_head w
      have hi := items_chars (w :: ws) (by simp) f hf hc [] rest
      simp only [Wire.itemChars] at hi ⊢
      have hs : ∃ t', commaJoin (w.chars :: Wire.itemChars ws) ++ ']' :: rest = c :: t' := by
        cases ws with
        | nil => exact ⟨t ++ ']' :: rest, by simp [commaJoin, ht, Wire.itemChars]⟩
        | cons w' ws => exact ⟨t ++ ',' :: (commaJoin (w'.chars :: Wire.itemChars ws) ++ ']' :: rest),
            by simp [commaJoin, ht, Wire.itemChars]⟩
      obtain ⟨t', hct⟩ := hs
      have hb' := hb
      rw [hct] at hi ⊢
      simp only [skipWs, hw, Bool.false_eq_true, ite_false]
      split
      · rename_i heq; cases heq; exact absurd rfl hb'
      · simp [hi, skipWs_stop hr, Except.map]
  | .obj kvs =>
    obtain ⟨f, rfl, hf'⟩ := fuel_succ hf
    obtain ⟨hasc, hck⟩ := hc
    have hsort : sortKeys (Wire.memberChars kvs) = Wire.memberChars kvs :=
      sortKeys_of_ascend (keysAscend_iff.2 (by rw [memberChars_fst]; exact keysAscend_iff.1 hasc))
    simp only [Wire.chars, hsort, memberChars_texts, List.cons_append, List.append_assoc,
      List.nil_append]
    rw [value]
    match kvs, hf', hasc, hck with
    | [], _, _, _ => simp [commaJoin, skipWs, isWs, skipWs_stop hr]
    | (k, w) :: kvs, hf, hasc, hck =>
      have hi := members_chars ((k, w) :: kvs) (by simp) f hf hasc hck [] (by simp) rest
      have hs : ∃ t, commaJoin (List.map (fun x => strChars x.1 ++ ':' :: x.2.chars) ((k, w) :: kvs)) ++ '}' :: rest =
          '"' :: t := by
        cases kvs <;> simp [commaJoin, strChars]
      obtain ⟨t, ht⟩ := hs
      rw [ht] at hi ⊢
      simp only [skipWs, show isWs '"' = false from rfl, Bool.false_eq_true, ite_false]
      simp [hi, skipWs_stop hr, Except.map, sortKeys_of_ascend hasc]

theorem items_chars (ws : List Wire) (hne : ws ≠ []) (fuel : Nat) (hf : Wire.costs ws ≤ fuel)
    (hc : Wire.CanonicalAll ws) (acc : List Wire) (rest : List Char) :
    items fuel acc (commaJoin (Wire.itemChars ws) ++ ']' :: rest) = .ok (acc.reverse ++ ws, skipWs rest) := by
  match ws, hne, hf, hc with
  | w :: ws, _, hf, ⟨hw, hc⟩ =>
    obtain ⟨f, rfl, hf⟩ := fuel_succ hf
    match ws, hf, hc with
    | [], hf, _ =>
      simp only [Wire.itemChars, commaJoin, items]
      rw [value_chars w f (by simp [Wire.costs] at hf; omega) hw _ (stop_close rest)]
      simp
    | w' :: ws, hf, hc =>
      simp only [Wire.itemChars, commaJoin, items, List.append_assoc, List.cons_append]
      rw [value_chars w f (by simp [Wire.costs] at hf; omega) hw _ (stop_comma _)]
      simp only
      have := items_chars (w' :: ws) (by simp) f (by simp [Wire.costs] at hf ⊢; omega) hc (w :: acc) rest
      simp only [Wire.itemChars] at this
      have hs : skipWs (commaJoin (w'.chars :: Wire.itemChars ws) ++ ']' :: rest) =
          commaJoin (w'.chars :: Wire.itemChars ws) ++ ']' :: rest := by
        cases ws <;> simp [commaJoin, skipWs_chars, Wire.itemChars]
      simp only [hs, this]; simp

theorem members_chars (kvs : List (String × Wire)) (hne : kvs ≠ []) (fuel : Nat) (hf : Wire.costKvs kvs ≤ fuel)
    (hasc : KeysAscend kvs) (hc : Wire.CanonicalKvs kvs) (acc : List (String × Wire))
    (hacc : ∀ a ∈ acc, ∀ b ∈ kvs, a.1 < b.1) (rest : List Char) :
    members fuel acc (commaJoin (kvs.map fun kw => strChars kw.1 ++ ':' :: kw.2.chars) ++ '}' :: rest) =
      .ok (acc.reverse ++ kvs, skipWs rest) := by
  match kvs, hne, hf, hasc, hc with
  | (k, w) :: kvs, _, hf, hasc, ⟨hw, hc⟩ =>
    obtain ⟨f, rfl, hf⟩ := fuel_succ hf
    have hany : acc.any (·.1 == k) = false := by
      simp only [List.any_eq_false, beq_iff_eq]
      intro a ha e
      exact String.lt_irrefl k (e ▸ hacc a ha (k, w) (by simp))
    match kvs, hf, hasc, hc with
    | [], hf, _, _ =>
      simp only [List.map, commaJoin, strChars, List.cons_append, List.append_assoc, members, List.nil_append]
      rw [strBody_strChars]
      simp only [skipWs, show isWs ':' = false from rfl, skipWs_chars, hany, Bool.false_eq_true, ite_false]
      rw [value_chars w f (by simp [Wire.costKvs] at hf; omega) hw _ (stop_brace rest)]
      simp
    | (k', w') :: kvs, hf, hasc, hc =>
      simp only [List.map, commaJoin, strChars, List.cons_append, List.append_assoc, members, List.nil_append]
      rw [strBody_strChars]
      simp only [skipWs, show isWs ':' = false from rfl, skipWs_chars, hany, Bool.false_eq_true, ite_false]
      rw [value_chars w f (by simp [Wire.costKvs] at hf; omega) hw _ (stop_comma _)]
      simp only
      have := members_chars ((k', w') :: kvs) (by simp) f (by simp [Wire.costKvs] at hf ⊢; omega) hasc.tail hc
        ((k, w) :: acc) (by
          intro a ha b hb
          rcases List.mem_cons.1 ha with rfl | ha
          · exact List.rel_of_pairwise_cons hasc hb
          · exact hacc a ha b (List.mem_cons_of_mem _ hb)) rest
      simp only [List.map, strChars, List.cons_append, List.append_assoc, List.nil_append] at this
      have hj : ∀ (a : List Char) (l : List (List Char)) (r : List Char),
          skipWs (commaJoin (('"' :: a) :: l) ++ r) = commaJoin (('"' :: a) :: l) ++ r := by
        intro a l r; cases l <;> simp [commaJoin, skipWs, show isWs '"' = false from rfl]
      rw [hj, this]
      simp
end

theorem canonicalAll_iff : (ws : List Wire) → Wire.CanonicalAll ws ↔ ∀ w ∈ ws, w.Canonical
  | [] => by simp [Wire.CanonicalAll]
  | w :: ws => by simp [Wire.CanonicalAll, canonicalAll_iff ws]

theorem canonicalKvs_iff : (kvs : List (String × Wire)) → Wire.CanonicalKvs kvs ↔ ∀ kv ∈ kvs, kv.2.Canonical
  | [] => by simp [Wire.CanonicalKvs]
  | (k, w) :: kvs => by simp [Wire.CanonicalKvs, canonicalKvs_iff kvs]

theorem commaJoin_length_cons (t : List Char) (ts : List (List Char)) :
    (commaJoin (t :: ts)).length = t.length + (if ts = [] then 0 else (commaJoin ts).length + 1) := by
  cases ts <;> simp [commaJoin]

theorem strChars_length (s : String) : 2 ≤ (strChars s).length := by simp [strChars]

mutual
theorem cost_le (w : Wire) (hc : w.Canonical) : w.cost ≤ w.chars.length := by
  match w with
  | .null | .bool true | .bool false | .str _ => simp [Wire.cost, Wire.chars, strChars]
  | .num n => obtain ⟨c, t, ht, -⟩ := intChars_head n; simp [Wire.cost, Wire.chars, ht]
  | .arr ws =>
    have := costs_le ws hc
    simp only [Wire.cost, Wire.chars, List.length_cons, List.length_append]; omega
  | .obj kvs =>
    have := costKvs_le kvs hc.2
    have hsort : sortKeys (Wire.memberChars kvs) = Wire.memberChars kvs :=
      sortKeys_of_ascend (keysAscend_iff.2 (by rw [memberChars_fst]; exact keysAscend_iff.1 hc.1))
    simp only [Wire.cost, Wire.chars, hsort, memberChars_texts, List.length_cons, List.length_append]; omega
theorem costs_le (ws : List Wire) (hc : Wire.CanonicalAll ws) :
    Wire.costs ws ≤ (commaJoin (Wire.itemChars ws)).length + 1 := by
  match ws, hc with
  | [], _ => simp [Wire.costs]
  | w :: ws, ⟨hw, hc⟩ =>
    have h1 := cost_le w hw
    have h2 := costs_le ws hc
    simp only [Wire.costs, Wire.itemChars, commaJoin_length_cons]
    by_cases hws : ws = []
    · subst hws; simp [Wire.costs, Wire.itemChars]; omega
    · have hne : Wire.itemChars ws ≠ [] := by cases ws <;> simp_all [Wire.itemChars]
      simp only [hne, ↓reduceIte]
      have := Nat.max_le.2 (⟨by omega, by omega⟩ : w.cost ≤ w.chars.length + ((commaJoin (Wire.itemChars ws)).length + 1) ∧
        Wire.costs ws ≤ w.chars.length + ((commaJoin (Wire.itemChars ws)).length + 1))
      omega
theorem costKvs_le (kvs : List (String × Wire)) (hc : Wire.CanonicalKvs kvs) :
    Wire.costKvs kvs ≤ (commaJoin (kvs.map fun kw => strChars kw.1 ++ ':' :: kw.2.chars)).length + 1 := by
  match kvs, hc with
  | [], _ => simp [Wire.costKvs]
  | (k, w) :: kvs, ⟨hw, hc⟩ =>
    have h1 := cost_le w hw
    have h2 := costKvs_le kvs hc
    have h3 := strChars_length k
    simp only [Wire.costKvs, List.map, commaJoin_length_cons, List.length_append, List.length_cons]
    by_cases hk : kvs = []
    · subst hk; simp [Wire.costKvs]; omega
    · simp only [show ¬List.map (fun kw => strChars kw.1 ++ ':' :: kw.2.chars) kvs = [] by simpa using hk, ↓reduceIte]
      have := Nat.max_le.2 (⟨by omega, by omega⟩ : w.cost ≤ (strChars k).length + (w.chars.length + 1) +
          ((commaJoin (kvs.map fun kw => strChars kw.1 ++ ':' :: kw.2.chars)).length + 1) ∧
        Wire.costKvs kvs ≤ (strChars k).length + (w.chars.length + 1) +
          ((commaJoin (kvs.map fun kw => strChars kw.1 ++ ':' :: kw.2.chars)).length + 1))
      omega
end

mutual
theorem Wire.canon_canonical : (w : Wire) → {c : Wire} → Wire.canon w = .ok c → c.Canonical
  | .null, _, h | .bool _, _, h | .num _, _, h | .str _, _, h => by simp [Wire.canon] at h; subst h; trivial
  | .arr ws, _, h => by
    simp only [Wire.canon] at h
    cases e : Wire.canons ws with
    | error => rw [e] at h; cases h
    | ok cs =>
      rw [e] at h; cases h
      exact (canonicalAll_iff cs).2 (Wire.canons_canonical ws e)
  | .obj kvs, _, h => by
    simp only [Wire.canon, bind, Except.bind] at h
    cases e : Wire.canonKvs kvs with
    | error => rw [e] at h; cases h
    | ok cs =>
      rw [e] at h; simp only at h
      split at h
      · rename_i hn
        cases h
        refine ⟨sortKeys_ascend hn, (canonicalKvs_iff _).2 fun kv hkv => ?_⟩
        exact Wire.canonKvs_canonical kvs e kv ((List.mergeSort_perm _ _).mem_iff.1 hkv)
      · cases h
theorem Wire.canons_canonical : (ws : List Wire) → {cs : List Wire} → Wire.canons ws = .ok cs → ∀ c ∈ cs, c.Canonical
  | [], _, h => by simp [Wire.canons] at h; subst h; simp
  | w :: ws, _, h => by
    simp only [Wire.canons, bind, Except.bind, pure, Except.pure] at h
    cases e : Wire.canon w with
    | error => rw [e] at h; cases h
    | ok c =>
      rw [e] at h; simp only at h
      cases e' : Wire.canons ws with
      | error => rw [e'] at h; cases h
      | ok cs =>
        rw [e'] at h; cases h
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact Wire.canon_canonical w e
        · exact Wire.canons_canonical ws e' x hx
theorem Wire.canonKvs_canonical : (kvs : List (String × Wire)) → {cs : List (String × Wire)} →
    Wire.canonKvs kvs = .ok cs → ∀ kv ∈ cs, kv.2.Canonical
  | [], _, h => by simp [Wire.canonKvs] at h; subst h; simp
  | (k, w) :: kvs, _, h => by
    simp only [Wire.canonKvs, bind, Except.bind, pure, Except.pure] at h
    cases e : Wire.canon w with
    | error => rw [e] at h; cases h
    | ok c =>
      rw [e] at h; simp only at h
      cases e' : Wire.canonKvs kvs with
      | error => rw [e'] at h; cases h
      | ok cs =>
        rw [e'] at h; cases h
        intro kv hkv
        rcases List.mem_cons.1 hkv with rfl | hkv
        · exact Wire.canon_canonical w e
        · exact Wire.canonKvs_canonical kvs e' kv hkv
end

/-- Reading a canonical value's printed text gives the value back. -/
theorem Wire.parse_print (w : Wire) (hc : w.Canonical) : Wire.parse w.print = .ok w := by
  have hv := value_chars w (2 * w.chars.length + 2) (by have := cost_le w hc; omega) hc [] stop_nil
  have hs := skipWs_chars w []
  simp only [List.append_nil] at hv hs
  simp [Wire.parse, Wire.print, Wire.read, hs, hv]

theorem read_canonical (fuel : Nat) :
    (∀ cs w r, value fuel cs = .ok (w, r) → w.Canonical) ∧
    (∀ acc cs ws r, items fuel acc cs = .ok (ws, r) → (∀ x ∈ acc, x.Canonical) → ∀ x ∈ ws, x.Canonical) ∧
    (∀ acc cs kvs r, members fuel acc cs = .ok (kvs, r) → (acc.map Prod.fst).Nodup → (∀ x ∈ acc, x.2.Canonical) →
      (kvs.map Prod.fst).Nodup ∧ ∀ x ∈ kvs, x.2.Canonical) := by
  induction fuel with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intros <;> simp_all [value, items, members]
  | succ f ih =>
    obtain ⟨ihv, ihi, ihm⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro cs w r h
      unfold value at h
      split at h
      · split at h
        · cases h; trivial
        · simp only [Except.map] at h
          split at h
          · cases h
          · rename_i v hi
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            exact (canonicalAll_iff _).2 (ihi _ _ _ _ hi (by simp))
      · split at h
        · cases h; exact ⟨List.Pairwise.nil, trivial⟩
        · simp only [Except.map] at h
          split at h
          · cases h
          · rename_i v hm
            obtain ⟨kvs, r'⟩ := v
            simp only [Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, -⟩ := h
            obtain ⟨hn, hk⟩ := ihm _ _ _ _ hm (by simp) (by simp)
            exact ⟨sortKeys_ascend hn, (canonicalKvs_iff _).2 fun kv hkv => hk kv (List.mem_mergeSort.1 hkv)⟩
      · simp only [Except.map] at h
        split at h
        · cases h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; trivial
      all_goals first
        | (simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; trivial)
        | (simp [eof] at h; done)
        | skip
      split at h
      · simp only [Except.map] at h
        split at h
        · cases h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; trivial
      · cases h
    · intro acc cs ws r h hacc
      simp only [items] at h
      split at h
      · cases h
      · rename_i w r' hv
        have hw := ihv _ _ _ hv
        split at h
        · simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          intro x hx
          simp only [List.reverse_cons, List.mem_append, List.mem_reverse, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hacc x hx
          · exact hw
        · exact ihi _ _ _ _ h (by
            intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact hw
            · exact hacc x hx)
        · cases h
        · simp [eof] at h
    · intro acc cs kvs r h hn hacc
      simp only [members] at h
      split at h
      · split at h
        · cases h
        · rename_i k r' _
          split at h
          · split at h
            · cases h
            · rename_i hany
              split at h
              · cases h
              · rename_i w r'' hv
                have hw := ihv _ _ _ hv
                have hk : k ∉ acc.map Prod.fst := by
                  simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at hany
                  simp only [List.mem_map, not_exists, not_and]
                  intro x hx e; exact hany x hx e
                have hn' : (((k, w) :: acc).map Prod.fst).Nodup := List.nodup_cons.2 ⟨hk, hn⟩
                have hacc' : ∀ x ∈ (k, w) :: acc, x.2.Canonical := by
                  intro x hx
                  rcases List.mem_cons.1 hx with rfl | hx
                  · exact hw
                  · exact hacc x hx
                split at h
                · simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, -⟩ := h
                  refine ⟨?_, fun x hx => hacc' x (List.mem_reverse.1 hx)⟩
                  rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.2 hn'
                · exact ihm _ _ _ _ h hn' hacc'
                · cases h
                · simp [eof] at h
          · cases h
      · cases h

/-- Every value read is canonical: its objects' keys ascend. -/
theorem Wire.parse_canonical {text : String} {w : Wire} (h : Wire.parse text = .ok w) : w.Canonical := by
  simp only [Wire.parse] at h
  split at h
  · rename_i w' hr
    cases h
    simp only [Wire.read] at hr
    split at hr
    · cases hr
    · rename_i hv; cases hr; exact (read_canonical _).1 _ _ _ hv
    · cases hr
  · cases h

/-- Two canonical values print the same text only when they are the same value. -/
theorem Wire.print_inj {a b : Wire} (ha : a.Canonical) (hb : b.Canonical) (h : a.print = b.print) : a = b := by
  have := Wire.parse_print a ha
  rw [h, Wire.parse_print b hb] at this
  cases this; rfl

/-- A text reads as one value, and printing that value reads back as it. -/
theorem Wire.parse_reprint {text : String} {w : Wire} (h : Wire.parse text = .ok w) : Wire.parse w.print = .ok w :=
  Wire.parse_print w (Wire.parse_canonical h)

/-- A value whose text reads back as it (`Wire.parse_print`). -/
abbrev CanonicalWire := { w : Wire // w.Canonical }

namespace CanonicalWire

def null : CanonicalWire := ⟨.null, trivial⟩

def num (n : Int) : CanonicalWire := ⟨.num n, trivial⟩

def str (s : String) : CanonicalWire := ⟨.str s, trivial⟩

def arr (ws : List CanonicalWire) : CanonicalWire :=
  ⟨.arr (ws.map (·.1)), (canonicalAll_iff _).2 fun w hw => by obtain ⟨c, -, rfl⟩ := List.mem_map.1 hw; exact c.2⟩

/-- An object's entries, its keys ascending, as `CanonicalWire.obj` writes them. -/
abbrev _root_.Tazuna.Trace.CanonicalObj := { kvs : List (String × Wire) // (Wire.obj kvs).Canonical }

/-- The entries, keys sorted, of an object that names no key twice. -/
def _root_.Tazuna.Trace.CanonicalObj.of (kvs : List (String × CanonicalWire)) (h : (kvs.map (·.1)).Nodup) :
    CanonicalObj :=
  ⟨sortKeys (kvs.map fun kv => (kv.1, kv.2.1)),
    sortKeys_ascend (by simpa [List.map_map, Function.comp_def] using h),
    (canonicalKvs_iff _).2 fun kv hkv => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 ((List.mergeSort_perm _ _).mem_iff.1 hkv); exact c.2.2⟩

def obj (kvs : List (String × CanonicalWire)) (h : (kvs.map (·.1)).Nodup) : CanonicalWire :=
  let o := CanonicalObj.of kvs h
  ⟨.obj o.1, o.2⟩

end CanonicalWire

end Tazuna.Trace
