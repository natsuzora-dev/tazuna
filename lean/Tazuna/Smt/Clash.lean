import Tazuna.Smt.Script

/-! **Formulas that a glance shows cannot all be true**, with no solver: what the last of them denies is one of
the others. Most rules do not look at what most moves change, and there the rule after the move is the rule
before it. -/

namespace Tazuna.Smt

/-- Whether the part at this place is true wherever the known ones are, as told by `and`, `or`, `imp` and
`ite` alone. -/
def follows (G : Graph) (known : List Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, i => known.contains i || match G.nodes[i]? with
    | some (.bool true) => true
    | some (.app .and [a, b]) => follows G known n a && follows G known n b
    | some (.app .or [a, b]) => follows G known n a || follows G known n b
    | some (.app .imp [_, b]) => follows G known n b
    | some (.app .ite [_, a, b]) => follows G known n a && follows G known n b
    | _ => false

private theorem follows_true {G : Graph} {known : List Nat} {I : Interp} {ρ : Asn}
    (hk : ∀ i, i ∈ known → (G.worth I i ρ).toBool = true) : ∀ (n i : Nat), follows G known n i = true →
      (G.worth I i ρ).toBool = true
  | 0, _, h => by simp [follows] at h
  | n + 1, i, h => by
      rw [follows, Bool.or_eq_true] at h
      rcases h with h | h
      · exact hk i (by simpa using h)
      · split at h
        · rename_i hn; rw [Graph.worth_node hn]; rfl
        · rename_i a b hn
          rw [Bool.and_eq_true] at h
          rw [Graph.worth_node hn]
          change ((G.worth I a ρ).toBool && (G.worth I b ρ).toBool) = true
          rw [follows_true hk n a h.1, follows_true hk n b h.2]; rfl
        · rename_i a b hn
          rw [Bool.or_eq_true] at h
          rw [Graph.worth_node hn]
          change ((G.worth I a ρ).toBool || (G.worth I b ρ).toBool) = true
          rcases h with h | h <;> simp [follows_true hk n _ h]
        · rename_i a b hn
          rw [Graph.worth_node hn]
          change (!(G.worth I a ρ).toBool || (G.worth I b ρ).toBool) = true
          simp [follows_true hk n b h]
        · rename_i c a b hn
          rw [Bool.and_eq_true] at h
          rw [Graph.worth_node hn]
          simp only [Node.worth, List.map_cons, List.map_nil, sop]
          split
          · exact follows_true hk n a h.1
          · exact follows_true hk n b h.2
        · cases h

/-- The last formula denies what the others say. -/
def Said.clash {T : Interp → Asn → Prop} (s : Said T) : Bool :=
  let G := s.work.graph
  match s.said with
  | last :: known => (match G.nodes[last]? with
      | some (.bool false) => true
      | some (.app .not [i]) => follows G known 100 i
      | _ => false) || known.any fun k => G.nodes[k]? == some (.app .not [last])
  | [] => false

theorem Said.clash_sound {T : Interp → Asn → Prop} {s : Said T} (h : s.clash = true) (I : Interp) (ρ : Asn) :
    ¬ T I ρ := fun hf => by
  have all := s.holds I ρ hf
  unfold clash at h
  dsimp only at h
  split at h
  · rename_i last known hs
    rw [hs] at all
    have hl := all last (List.mem_cons_self ..)
    have hk := fun i hi => all i (List.mem_cons_of_mem _ hi)
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rename_i hn; rw [Graph.worth_node hn] at hl; cases hl
      · rename_i i hn
        rw [Graph.worth_node hn] at hl
        change (!(s.work.graph.worth I i ρ).toBool) = true at hl
        rw [follows_true hk 100 i h] at hl; cases hl
      · cases h
    · obtain ⟨k, hm, hn⟩ := List.any_eq_true.1 h
      have := hk k hm
      rw [Graph.worth_node (eq_of_beq hn)] at this
      change (!(s.work.graph.worth I last ρ).toBool) = true at this
      rw [hl] at this; cases this
  · cases h

end Tazuna.Smt
