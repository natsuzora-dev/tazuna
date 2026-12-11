import Tazuna.Ir.ExprWithin

/-! A kept function's body read in a scope of only the variables it captures: the variables an expression reads
(`usesE`), and the expression with each of them renamed into a smaller context (`ExprAt.restrict`). -/

namespace Tazuna.Ir

section
variable {L : Type} {G : List Ty}

theorem Var.getElem_idx : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → Γ[v.idx]? = some t
  | _, _, .here => rfl
  | _ :: _, _, .there v => Var.getElem_idx v

theorem Var.getElem_idx_of {Δ Δ' : List Ty} {t : Ty} (h : Δ = Δ') (v : Var Δ t) : Δ'[v.idx]? = some t := by
  subst h; exact Var.getElem_idx v

mutual
/-- The variables the expression reads from its context, by their place there, below `d` binders the expression
introduces. -/
def usesE {Γ : List Ty} {t : Ty} (d : Nat) : ExprAt L G Γ t → List Nat
  | .var v => if d ≤ v.idx then [v.idx - d] else []
  | .int _ | .str _ | .bool _ | .global _ | .prim .. => []
  | .ctor _ es _ | .tuple es _ => usesEs d es
  | .field _ _ _ e _ | .index e _ _ | .not e | .neg e => usesE d e
  | .update e p _ => usesE d e ++ usesP d p
  | .call f args => usesE d f ++ usesEs d args
  | @ExprAt.lam _ _ _ ps _ body => usesE (d + ps.length) body
  | .let_ e body => usesE d e ++ usesE (d + 1) body
  | .case e cs _ _ => usesE d e ++ usesC d cs
  | .list items _ => usesI d items
  | .bin _ l r _ => usesE d l ++ usesE d r
  | .close _ env _ _ _ _ | .closeRequest _ env _ _ _ _ _ => usesEs d env
def usesEs {Γ : List Ty} {ts : List Ty} (d : Nat) : ExprsAt L G Γ ts → List Nat
  | .nil => []
  | .cons e es => usesE d e ++ usesEs d es
def usesI {Γ : List Ty} {t : Ty} (d : Nat) : ItemsAt L G Γ t → List Nat
  | .nil => []
  | .cons e es => usesE d e ++ usesI d es
def usesP {Γ : List Ty} {ts : List Ty} (d : Nat) : PatchAt L G Γ ts → List Nat
  | .nil => []
  | .keep rest => usesP d rest
  | .set e rest => usesE d e ++ usesP d rest
def usesC {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (d : Nat) : ClausesAt L G Γ t r sh ne → List Nat
  | .nil => []
  | @ClausesAt.cons _ _ _ _ _ _ _ Δ _ body rest => usesE (d + Δ.length) body ++ usesC d rest
  | @ClausesAt.guarded _ _ _ _ _ _ _ Δ _ g body rest => usesE (d + Δ.length) g ++ usesE (d + Δ.length) body ++ usesC d rest
end

/-- Where each variable of `U` in `Γ` stands in `Γ'`, at the same type. -/
abbrev Ren (Γ Γ' : List Ty) (U : List Nat) : Type :=
  ∀ i t, i ∈ U → Γ[i]? = some t → {j : Nat // Γ'[j]? = some t}

variable {Γ Γ' : List Ty} {U : List Nat} (ρ : Ren Γ Γ' U)

theorem uses_append_len {pre ps : List Ty} {i : Nat} {us : Nat → List Nat} (h : i ∈ us (ps ++ pre).length) :
    i ∈ us (pre.length + ps.length) := by
  rwa [List.length_append, Nat.add_comm] at h

mutual
/-- The expression in the context `pre ++ Γ'`, each variable it reads below `pre` renamed by `ρ`. -/
def ExprAt.restrict (pre : List Ty) {Δ : List Ty} {t : Ty} (hΔ : Δ = pre ++ Γ) :
    (e : ExprAt L G Δ t) → (∀ i ∈ usesE pre.length e, i ∈ U) → ExprAt L G (pre ++ Γ') t
  | .var v, hu =>
    if hlt : v.idx < pre.length then
      .var (Var.atIdx _ v.idx (by
        have h := Var.getElem_idx_of hΔ v
        rw [List.getElem?_append_left hlt] at h
        rw [List.getElem?_append_left hlt]; exact h))
    else
      have hle : pre.length ≤ v.idx := Nat.le_of_not_lt hlt
      let j := ρ (v.idx - pre.length) t (hu _ (by simp [usesE, hle])) (by
        have h := Var.getElem_idx_of hΔ v
        rw [List.getElem?_append_right hle] at h; exact h)
      .var (Var.atIdx _ (pre.length + j.1) (by
        rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact j.2))
  | .int n, _ => .int n
  | .str s, _ => .str s
  | .bool b, _ => .bool b
  | .global v, _ => .global v
  | .prim p args h pl, _ => .prim p args h pl
  | .ctor v es pl, hu => .ctor v (ExprsAt.restrict pre hΔ es (by simpa [usesE] using hu)) pl
  | .tuple es pl, hu => .tuple (ExprsAt.restrict pre hΔ es (by simpa [usesE] using hu)) pl
  | .field l k hk e pl, hu => .field l k hk (ExprAt.restrict pre hΔ e (by simpa [usesE] using hu)) pl
  | .index e k pl, hu => .index (ExprAt.restrict pre hΔ e (by simpa [usesE] using hu)) k pl
  | .not e, hu => .not (ExprAt.restrict pre hΔ e (by simpa [usesE] using hu))
  | .neg e, hu => .neg (ExprAt.restrict pre hΔ e (by simpa [usesE] using hu))
  | .update e p pl, hu =>
    .update (ExprAt.restrict pre hΔ e fun i h => hu i (by simp [usesE, h]))
      (PatchAt.restrict pre hΔ p fun i h => hu i (by simp [usesE, h])) pl
  | .call f args, hu =>
    .call (ExprAt.restrict pre hΔ f fun i h => hu i (by simp [usesE, h]))
      (ExprsAt.restrict pre hΔ args fun i h => hu i (by simp [usesE, h]))
  | @ExprAt.lam _ _ _ ps _ body, hu =>
    .lam (List.append_assoc ps pre Γ' ▸ ExprAt.restrict (ps ++ pre) (by rw [hΔ, List.append_assoc]) body
      fun i h => hu i (by simp only [usesE]; exact uses_append_len (us := fun d => usesE d body) h))
  | .let_ e body, hu =>
    .let_ (ExprAt.restrict pre hΔ e fun i h => hu i (by simp [usesE, h]))
      (ExprAt.restrict (_ :: pre) (by rw [hΔ]; rfl) body fun i h => hu i (by simp only [usesE]; exact List.mem_append_right _ h))
  | .case e cs hc pl, hu =>
    .case (ExprAt.restrict pre hΔ e fun i h => hu i (by simp [usesE, h]))
      (ClausesAt.restrict pre hΔ cs fun i h => hu i (by simp [usesE, h])) hc pl
  | .list items pl, hu => .list (ItemsAt.restrict pre hΔ items (by simpa [usesE] using hu)) pl
  | .bin op l r pl, hu =>
    .bin op (ExprAt.restrict pre hΔ l fun i h => hu i (by simp [usesE, h]))
      (ExprAt.restrict pre hΔ r fun i h => hu i (by simp [usesE, h])) pl
  | .close site env hΓ hF ht body, hu =>
    .close site (ExprsAt.restrict pre hΔ env (by simpa [usesE] using hu)) hΓ hF ht body
  | .closeRequest site env hΓ hF hps hr body, hu =>
    .closeRequest site (ExprsAt.restrict pre hΔ env (by simpa [usesE] using hu)) hΓ hF hps hr body
def ExprsAt.restrict (pre : List Ty) {Δ : List Ty} {ts : List Ty} (hΔ : Δ = pre ++ Γ) :
    (es : ExprsAt L G Δ ts) → (∀ i ∈ usesEs pre.length es, i ∈ U) → ExprsAt L G (pre ++ Γ') ts
  | .nil, _ => .nil
  | .cons e es, hu =>
    .cons (ExprAt.restrict pre hΔ e fun i h => hu i (by simp [usesEs, h]))
      (ExprsAt.restrict pre hΔ es fun i h => hu i (by simp [usesEs, h]))
def ItemsAt.restrict (pre : List Ty) {Δ : List Ty} {t : Ty} (hΔ : Δ = pre ++ Γ) :
    (es : ItemsAt L G Δ t) → (∀ i ∈ usesI pre.length es, i ∈ U) → ItemsAt L G (pre ++ Γ') t
  | .nil, _ => .nil
  | .cons e es, hu =>
    .cons (ExprAt.restrict pre hΔ e fun i h => hu i (by simp [usesI, h]))
      (ItemsAt.restrict pre hΔ es fun i h => hu i (by simp [usesI, h]))
def PatchAt.restrict (pre : List Ty) {Δ : List Ty} {ts : List Ty} (hΔ : Δ = pre ++ Γ) :
    (p : PatchAt L G Δ ts) → (∀ i ∈ usesP pre.length p, i ∈ U) → PatchAt L G (pre ++ Γ') ts
  | .nil, _ => .nil
  | .keep rest, hu => .keep (PatchAt.restrict pre hΔ rest (by simpa [usesP] using hu))
  | .set e rest, hu =>
    .set (ExprAt.restrict pre hΔ e fun i h => hu i (by simp [usesP, h]))
      (PatchAt.restrict pre hΔ rest fun i h => hu i (by simp [usesP, h]))
def ClausesAt.restrict (pre : List Ty) {Δ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} (hΔ : Δ = pre ++ Γ) :
    (cs : ClausesAt L G Δ t r sh ne) → (∀ i ∈ usesC pre.length cs, i ∈ U) → ClausesAt L G (pre ++ Γ') t r sh ne
  | .nil, _ => .nil
  | @ClausesAt.cons _ _ _ _ _ _ _ Δc p body rest, hu =>
    .cons p (List.append_assoc Δc pre Γ' ▸ ExprAt.restrict (Δc ++ pre) (by rw [hΔ, List.append_assoc]) body
        fun i h => hu i (by simp only [usesC]; exact List.mem_append_left _ (uses_append_len (us := fun d => usesE d body) h)))
      (ClausesAt.restrict pre hΔ rest fun i h => hu i (by simp [usesC, h]))
  | @ClausesAt.guarded _ _ _ _ _ _ _ Δc p g body rest, hu =>
    .guarded p
      (List.append_assoc Δc pre Γ' ▸ ExprAt.restrict (Δc ++ pre) (by rw [hΔ, List.append_assoc]) g
        fun i h => hu i (by simp only [usesC]; exact List.mem_append_left _ (List.mem_append_left _
          (uses_append_len (us := fun d => usesE d g) h))))
      (List.append_assoc Δc pre Γ' ▸ ExprAt.restrict (Δc ++ pre) (by rw [hΔ, List.append_assoc]) body
        fun i h => hu i (by simp only [usesC]; exact List.mem_append_left _ (List.mem_append_right _
          (uses_append_len (us := fun d => usesE d body) h))))
      (ClausesAt.restrict pre hΔ rest fun i h => hu i (by simp [usesC, h]))
end

variable {P : Ty → Prop}

mutual
theorem ExprAt.parts_restrict (pre : List Ty) {Δ : List Ty} {t : Ty} (hΔ : Δ = pre ++ Γ) :
    (e : ExprAt L G Δ t) → (hu : ∀ i ∈ usesE pre.length e, i ∈ U) → e.Parts P → (e.restrict ρ pre hΔ hu).Parts P
  | .var v, hu, _ => by unfold ExprAt.restrict; split <;> trivial
  | .int _, _, h | .str _, _, h | .bool _, _, h | .global _, _, h | .prim .., _, h => h
  | .ctor _ es _, _, h | .tuple es _, _, h => ExprsAt.all_restrict pre hΔ es _ h
  | .field _ _ _ e _, _, h | .index e _ _, _, h | .not e, _, h | .neg e, _, h =>
    ⟨h.1, ExprAt.parts_restrict pre hΔ e _ h.2⟩
  | .update e p _, _, h => ⟨⟨h.1.1, ExprAt.parts_restrict pre hΔ e _ h.1.2⟩, PatchAt.all_restrict pre hΔ p _ h.2⟩
  | .call g args, _, h => ⟨⟨h.1.1, ExprAt.parts_restrict pre hΔ g _ h.1.2⟩, ExprsAt.all_restrict pre hΔ args _ h.2⟩
  | @ExprAt.lam _ _ _ ps _ body, hu, h => by
    unfold ExprAt.restrict
    exact (ExprAt.all_cast _ _).2 ⟨h.1, ExprAt.parts_restrict (ps ++ pre) _ body _ h.2⟩
  | .let_ e b, _, h =>
    ⟨⟨h.1.1, ExprAt.parts_restrict pre hΔ e _ h.1.2⟩, ⟨h.2.1, ExprAt.parts_restrict (_ :: pre) _ b _ h.2.2⟩⟩
  | .bin _ e b _, _, h =>
    ⟨⟨h.1.1, ExprAt.parts_restrict pre hΔ e _ h.1.2⟩, ⟨h.2.1, ExprAt.parts_restrict pre hΔ b _ h.2.2⟩⟩
  | .case e cs _ _, _, h => ⟨⟨h.1.1, ExprAt.parts_restrict pre hΔ e _ h.1.2⟩, ClausesAt.all_restrict pre hΔ cs _ h.2⟩
  | .list items _, _, h => ItemsAt.all_restrict pre hΔ items _ h
  | .close _ env _ _ _ _, _, h | .closeRequest _ env _ _ _ _ _, _, h =>
    ⟨h.1, ExprsAt.all_restrict pre hΔ env _ h.2.1, h.2.2⟩
theorem ExprsAt.all_restrict (pre : List Ty) {Δ : List Ty} {ts : List Ty} (hΔ : Δ = pre ++ Γ) :
    (es : ExprsAt L G Δ ts) → (hu : ∀ i ∈ usesEs pre.length es, i ∈ U) → es.All P → (es.restrict ρ pre hΔ hu).All P
  | .nil, _, h => h
  | .cons e es, _, h => ⟨⟨h.1.1, ExprAt.parts_restrict pre hΔ e _ h.1.2⟩, ExprsAt.all_restrict pre hΔ es _ h.2⟩
theorem ItemsAt.all_restrict (pre : List Ty) {Δ : List Ty} {t : Ty} (hΔ : Δ = pre ++ Γ) :
    (es : ItemsAt L G Δ t) → (hu : ∀ i ∈ usesI pre.length es, i ∈ U) → es.All P → (es.restrict ρ pre hΔ hu).All P
  | .nil, _, h => h
  | .cons e es, _, h => ⟨⟨h.1.1, ExprAt.parts_restrict pre hΔ e _ h.1.2⟩, ItemsAt.all_restrict pre hΔ es _ h.2⟩
theorem PatchAt.all_restrict (pre : List Ty) {Δ : List Ty} {ts : List Ty} (hΔ : Δ = pre ++ Γ) :
    (p : PatchAt L G Δ ts) → (hu : ∀ i ∈ usesP pre.length p, i ∈ U) → p.All P → (p.restrict ρ pre hΔ hu).All P
  | .nil, _, h => h
  | .keep rest, _, h => PatchAt.all_restrict pre hΔ rest _ h
  | .set e rest, _, h => ⟨⟨h.1.1, ExprAt.parts_restrict pre hΔ e _ h.1.2⟩, PatchAt.all_restrict pre hΔ rest _ h.2⟩
theorem ClausesAt.all_restrict (pre : List Ty) {Δ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool}
    (hΔ : Δ = pre ++ Γ) :
    (cs : ClausesAt L G Δ t r sh ne) → (hu : ∀ i ∈ usesC pre.length cs, i ∈ U) → cs.All P →
      (cs.restrict ρ pre hΔ hu).All P
  | .nil, _, h => h
  | @ClausesAt.cons _ _ _ _ _ _ _ Δc _ body rest, _, h => by
    unfold ClausesAt.restrict
    exact ⟨(ExprAt.all_cast _ _).2 ⟨h.1.1, ExprAt.parts_restrict (Δc ++ pre) _ body _ h.1.2⟩,
      ClausesAt.all_restrict pre hΔ rest _ h.2⟩
  | @ClausesAt.guarded _ _ _ _ _ _ _ Δc _ g body rest, _, h => by
    unfold ClausesAt.restrict
    exact ⟨(ExprAt.all_cast _ _).2 ⟨h.1.1, ExprAt.parts_restrict (Δc ++ pre) _ g _ h.1.2⟩,
      (ExprAt.all_cast _ _).2 ⟨h.2.1.1, ExprAt.parts_restrict (Δc ++ pre) _ body _ h.2.1.2⟩,
      ClausesAt.all_restrict pre hΔ rest _ h.2.2⟩
end

theorem ExprAt.all_restrict {Δ : List Ty} {t : Ty} (hΔ : Δ = [] ++ Γ) (e : ExprAt L G Δ t)
    (hu : ∀ i ∈ usesE 0 e, i ∈ U) (h : e.All P) : (e.restrict ρ [] hΔ hu).All P :=
  ⟨h.1, ExprAt.parts_restrict ρ [] hΔ e hu h.2⟩

end

end Tazuna.Ir
