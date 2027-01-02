import Tazuna.Smt.Script

/-! **Formulas that a glance shows cannot all be true**, with no solver: what the last of them denies is one of the
others. Most rules do not look at what most moves change, and there the rule after the move is the rule before it. -/

namespace Tazuna.Smt

variable {L : Type}

/-- The labels of the known parts that the one at this place follows from, by `and`, `or`, `imp` and `ite` alone. -/
def follows (G : Graph) (known : List (Nat × Option L)) : Nat → Nat → Option (List L)
  | 0, _ => none
  | n + 1, i => match known.find? (·.1 == i) with
    | some x => some x.2.toList
    | none => match G.nodes[i]? with
      | some (.bool true) => some []
      | some (.app .and [a, b]) | some (.app .ite [_, a, b]) =>
          (follows G known n a).bind fun ls => (follows G known n b).map (ls ++ ·)
      | some (.app .or [a, b]) => follows G known n a <|> follows G known n b
      | some (.app .imp [_, b]) => follows G known n b
      | _ => none

private theorem either {α : Type} {a b : Option α} {x : α} (h : (a <|> b) = some x) : a = some x ∨ b = some x := by
  cases a with
  | none => exact .inr h
  | some _ => exact .inl h

section

variable {G : Graph} {known : List (Nat × Option L)} {K : L → Bool} {I : Interp} {ρ : Asn}

private theorem known_true (all : ∀ x, x ∈ known → x.2.all K = true → (G.worth I x.1 ρ).toBool = true) {p : Nat × Option L → Bool}
    {x : Nat × Option L} (h : known.find? p = some x) (kept : ∀ l, l ∈ x.2.toList → K l = true) :
    (G.worth I x.1 ρ).toBool = true :=
  all x (List.mem_of_find?_eq_some h) ((Option.all_eq_true ..).2 fun l hl => kept l (Option.mem_toList.2 hl))

private theorem follows_true (all : ∀ x, x ∈ known → x.2.all K = true → (G.worth I x.1 ρ).toBool = true) :
    ∀ (n i : Nat) {ls : List L}, follows G known n i = some ls → (∀ l, l ∈ ls → K l = true) → (G.worth I i ρ).toBool = true
  | 0, _, _, h, _ => nomatch h
  | n + 1, i, ls, h, kept => by
      have both {a b : Nat} (h : ((follows G known n a).bind fun xs => (follows G known n b).map (xs ++ ·)) = some ls) :
          (G.worth I a ρ).toBool = true ∧ (G.worth I b ρ).toBool = true := by
        obtain ⟨xs, ha, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨ys, hb, rfl⟩ := Option.map_eq_some_iff.1 h
        exact ⟨follows_true all n a ha fun l hl => kept l (List.mem_append_left _ hl),
          follows_true all n b hb fun l hl => kept l (List.mem_append_right _ hl)⟩
      rw [follows] at h
      split at h
      · rename_i x hx
        cases h
        have he := List.find?_some hx
        exact eq_of_beq he ▸ known_true all hx kept
      · split at h
        · rename_i hn; rw [Graph.worth_node hn]; rfl
        · rename_i a b hn
          have ⟨ha, hb⟩ := both h
          rw [Graph.worth_node hn]
          change ((G.worth I a ρ).toBool && (G.worth I b ρ).toBool) = true
          rw [ha, hb]; rfl
        · rename_i c a b hn
          have ⟨ha, hb⟩ := both h
          rw [Graph.worth_node hn]
          simp only [Node.worth, List.map_cons, List.map_nil, sop]
          split <;> assumption
        · rename_i a b hn
          rw [Graph.worth_node hn]
          change ((G.worth I a ρ).toBool || (G.worth I b ρ).toBool) = true
          rcases either h with h | h
          · simp [follows_true all n a h kept]
          · simp [follows_true all n b h kept]
        · rename_i a b hn
          rw [Graph.worth_node hn]
          change (!(G.worth I a ρ).toBool || (G.worth I b ρ).toBool) = true
          simp [follows_true all n b h kept]
        · cases h

/-- The labels of the known parts that cannot all be true together with the one at this place. -/
def against (G : Graph) (known : List (Nat × Option L)) (i : Nat) : Option (List L) :=
  (match G.nodes[i]? with
    | some (.bool false) => some []
    | some (.app .not [j]) => follows G known 100 j
    | _ => none) <|>
  (known.find? fun k => G.nodes[k.1]? == some (.app .not [i])).map (·.2.toList)

private theorem against_sound (all : ∀ x, x ∈ known → x.2.all K = true → (G.worth I x.1 ρ).toBool = true) {i : Nat}
    {ls : List L} (h : against G known i = some ls) (kept : ∀ l, l ∈ ls → K l = true) : (G.worth I i ρ).toBool = false := by
  rcases either h with h | h
  · split at h
    · rename_i hn; rw [Graph.worth_node hn]; rfl
    · rename_i j hn
      rw [Graph.worth_node hn]
      change (!(G.worth I j ρ).toBool) = false
      rw [follows_true all 100 j h kept]; rfl
    · cases h
  · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    have hn := List.find?_some hk
    have := known_true all hk kept
    rw [Graph.worth_node (eq_of_beq hn)] at this
    change (!(G.worth I i ρ).toBool) = true at this
    simpa using this

end

/-- The labels of some that cannot all be true. -/
def Said.clash {T : (L → Bool) → Interp → Asn → Prop} (s : Said T) : Option (List L) := match s.said with
  | last :: known => (against s.work.graph known last.1).map (last.2.toList ++ ·)
  | [] => none

theorem Said.clash_sound [BEq L] [LawfulBEq L] {T : (L → Bool) → Interp → Asn → Prop} {s : Said T} {uses : List L}
    (h : s.clash = some uses) (I : Interp) (ρ : Asn) : ¬ T uses.contains I ρ := fun hf => by
  have all := s.holds _ I ρ hf
  unfold clash at h
  split at h
  · rename_i last known hs
    rw [hs] at all
    obtain ⟨ls, hl, rfl⟩ := Option.map_eq_some_iff.1 h
    have := against_sound (fun x hx => all x (List.mem_cons_of_mem _ hx)) hl
      fun l hl => List.contains_iff_mem.2 (List.mem_append_right _ hl)
    rw [all last (List.mem_cons_self ..) ((Option.all_eq_true ..).2 fun l hl =>
      List.contains_iff_mem.2 (List.mem_append_left _ (Option.mem_toList.2 hl)))] at this
    cases this
  · cases h

end Tazuna.Smt
