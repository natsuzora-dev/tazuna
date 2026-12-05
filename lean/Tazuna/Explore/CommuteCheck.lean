import Tazuna.Semantics.CascadeStates
import Tazuna.Semantics.CommuteOrdersRen
import Tazuna.Semantics.OwnKey

namespace Tazuna.Explore

open Tazuna.Ir Tazuna.Ir.Step

variable {T : List TypeDecl} {v : ServiceV}

def ownKindOf {e : Ty} : OwnKey → OwnEffectV e → Bool
  | .command _ n c i j a, .command n' c' i' j' _ f =>
    n == n' && (Ty.same c c').isSome && (Ty.same i i').isSome && (Ty.same j j').isSome && f.source.site == a.site &&
      (Ty.sames f.Γ a.Γ).isSome
  | .query _ n c i o a, .query n' c' i' o' _ f =>
    n == n' && (Ty.same c c').isSome && (Ty.same i i').isSome && (Ty.same o o').isSome && f.source.site == a.site &&
      (Ty.sames f.Γ a.Γ).isSome
  | _, _ => false

variable (T)

def breakIn (bs : List (Acc v)) (k1 k2 : OwnKey) : Option (Acc v × Nat × Nat) :=
  bs.findSome? fun b =>
    (List.range b.own.length).findSome? fun i => (List.range b.own.length).findSome? fun j =>
      match b.own[i]?, b.own[j]? with
      | some e1, some e2 =>
        if i ≠ j ∧ ownKindOf k1 e1 = true ∧ ownKindOf k2 e2 = true ∧
            (commuteOrders T { b with own := dropTwo b.own i j } e1 e2).violated = true then some (b, i, j)
        else none
      | _, _ => none

def commuteBreak (s : State v) (x : Input v) (k1 k2 : OwnKey) : Option (Acc v × Nat × Nat) :=
  (begins T s x).bind fun a => breakIn T (cascadeStates T v.cascadeNat a) k1 k2

def breaksIn (checks : List (OwnKey × OwnKey)) (bs : List (Acc v)) : List Nat :=
  (checks.zipIdx.filter fun (ks, _) => (breakIn T bs ks.1 ks.2).isSome).map (·.2)

def commuteBreaks (checks : List (OwnKey × OwnKey)) (s : State v) (x : Input v) : List Nat :=
  breaksIn T checks ((begins T s x).elim [] (cascadeStates T v.cascadeNat))

variable {T}

theorem mem_commuteBreaks {checks : List (OwnKey × OwnKey)} {s : State v} {x : Input v} {c : Nat} {k1 k2 : OwnKey}
    (hc : checks[c]? = some (k1, k2)) (h : (commuteBreak T s x k1 k2).isSome = true) :
    c ∈ commuteBreaks T checks s x := by
  unfold commuteBreak at h
  unfold commuteBreaks breaksIn
  cases hb : begins T s x with
  | none => simp [hb] at h
  | some a =>
    simp only [hb, Option.bind_some] at h
    simp only [Option.elim, List.mem_map, List.mem_filter]
    refine ⟨((k1, k2), c), ⟨?_, h⟩, rfl⟩
    rw [List.mem_iff_getElem?]
    exact ⟨c, by rw [List.getElem?_zipIdx, hc]; simp⟩

theorem commuteBreak_sound {s : State v} {x : Input v} {k1 k2 : OwnKey} {b : Acc v} {i j : Nat}
    (h : commuteBreak T s x k1 k2 = some (b, i, j)) :
    ∃ a, begins T s x = some a ∧ Diamond.Within (ownSys T v) v.cascadeNat a b ∧
      ∃ (hi : i < b.own.length) (hj : j < b.own.length), i ≠ j ∧ ownKindOf k1 b.own[i] = true ∧
        ownKindOf k2 b.own[j] = true ∧
        (commuteOrders T { b with own := dropTwo b.own i j } b.own[i] b.own[j]).violated = true := by
  unfold commuteBreak at h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨b', hb', h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨i', -, h⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨j', -, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · rename_i e1 e2 h1 h2
    split at h
    · rename_i hc
      cases h
      obtain ⟨hi, he1⟩ := List.getElem?_eq_some_iff.1 h1
      obtain ⟨hj, he2⟩ := List.getElem?_eq_some_iff.1 h2
      subst he1 he2
      exact ⟨a, ha, (Diamond.mem_reachRun _ _ _).1 hb', hi, hj, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
    · cases h
  · cases h

theorem commuteBreak_of {s : State v} {x : Input v} {k1 k2 : OwnKey} {a b : Acc v} (ha : begins T s x = some a)
    (hb : Diamond.Within (ownSys T v) v.cascadeNat a b) {i j : Nat} (hi : i < b.own.length) (hj : j < b.own.length)
    (hij : i ≠ j) (h1 : ownKindOf k1 b.own[i] = true) (h2 : ownKindOf k2 b.own[j] = true)
    (hc : (commuteOrders T { b with own := dropTwo b.own i j } b.own[i] b.own[j]).violated = true) :
    (commuteBreak T s x k1 k2).isSome = true := by
  unfold commuteBreak breakIn
  rw [ha, Option.bind_some, List.findSome?_isSome_iff]
  refine ⟨b, (Diamond.mem_reachRun _ _ _).2 hb, ?_⟩
  rw [List.findSome?_isSome_iff]
  refine ⟨i, List.mem_range.2 hi, ?_⟩
  rw [List.findSome?_isSome_iff]
  refine ⟨j, List.mem_range.2 hj, ?_⟩
  simp [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, hij, h1, h2, hc]

section Renaming
variable {R : Renaming}

theorem forall2_getElem?_rel {α β : Type} {r : α → β → Prop} : {xs : List α} → {ys : List β} → Forall2 r xs ys →
    (i : Nat) → Option.Rel r xs[i]? ys[i]?
  | [], [], _, _ => .none
  | _ :: _, _ :: _, ⟨h1, _⟩, 0 => .some h1
  | _ :: _, _ :: _, ⟨_, h⟩, i + 1 => forall2_getElem?_rel h i
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

theorem findSome?_map_congr {α β γ : Type} {f g : α → Option β} {p : β → γ} (h : ∀ x, (f x).map p = (g x).map p) :
    (l : List α) → (l.findSome? f).map p = (l.findSome? g).map p
  | [] => rfl
  | x :: l => by
    have hx := h x
    simp only [List.findSome?_cons]
    cases hf : f x <;> cases hg : g x <;> simp only [hf, hg, Option.map_none, Option.map_some, reduceCtorEq] at hx ⊢
    · exact findSome?_map_congr h l
    · exact hx

theorem findSome?_forall2 {α β γ δ : Type} {r : α → β → Prop} {f : α → Option γ} {g : β → Option γ} {p : γ → δ}
    (h : ∀ a b, r a b → (f a).map p = (g b).map p) : {xs : List α} → {ys : List β} → Forall2 r xs ys →
    (xs.findSome? f).map p = (ys.findSome? g).map p
  | [], [], _ => rfl
  | a :: xs, b :: ys, ⟨hab, hs⟩ => by
    have hx := h a b hab
    simp only [List.findSome?_cons]
    cases hf : f a <;> cases hg : g b <;> simp only [hf, hg, Option.map_none, Option.map_some, reduceCtorEq] at hx ⊢
    · exact findSome?_forall2 h hs
    · exact hx
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem ownKindOf_rel {e : Ty} {k : OwnKey} {a b : OwnEffectV e} (h : OwnEffectV.Rel R.ctr a b) :
    ownKindOf k a = ownKindOf k b := by
  cases h with
  | command n c i j hv hf => obtain ⟨_, rfl, _⟩ := hf; cases k <;> rfl
  | query n c i o hv hf => obtain ⟨_, rfl, _⟩ := hf; cases k <;> rfl

variable (ho : Step.Ordered T v) (hmo : R.ctr.Mono)
include ho hmo

theorem breakIn_ren {bs bs' : List (Acc v)} (h : Forall2 (AccRen R) bs bs') (k1 k2 : OwnKey) :
    (breakIn T bs k1 k2).map (·.2) = (breakIn T bs' k1 k2).map (·.2) := by
  unfold breakIn
  refine findSome?_forall2 (fun b b' hb => ?_) h
  have hown := hb.2.2.2
  rw [forall2_length hown]
  refine findSome?_map_congr (fun i => findSome?_map_congr (fun j => ?_) _) _
  have hi := forall2_getElem?_rel hown i
  have hj := forall2_getElem?_rel hown j
  revert hi hj
  generalize b.own[i]? = x
  generalize b'.own[i]? = x'
  generalize b.own[j]? = y
  generalize b'.own[j]? = y'
  intro hi hj
  cases hi with
  | none => rfl
  | @some e1 e1' h1 =>
    cases hj with
    | none => rfl
    | @some e2 e2' h2 =>
      have hd : AccRen R { b with own := dropTwo b.own i j } { b' with own := dropTwo b'.own i j } :=
        ⟨hb.1, hb.2.1, hb.2.2.1, forall2_eraseIdx (forall2_eraseIdx hown i) _⟩
      simp only [ownKindOf_rel (k := k1) h1, ownKindOf_rel (k := k2) h2, commuteOrders_ren ho hmo hd h1 h2]
      split <;> rfl

theorem commuteBreak_ren {s s' : State v} (hs : StateRen R s s') {x x' : Input v} (hx : Input.Renaming R x x')
    (k1 k2 : OwnKey) : (commuteBreak T s x k1 k2).isSome = (commuteBreak T s' x' k1 k2).isSome := by
  unfold commuteBreak
  have hb := begins_ren ho hmo hs hx
  revert hb
  generalize begins T s x = a
  generalize begins T s' x' = a'
  intro hb
  cases hb with
  | none => rfl
  | some ha =>
    have e := breakIn_ren ho hmo (cascadeStates_ren ho hmo v.cascadeNat ha) k1 k2
    simp only [Option.bind_some]
    rw [← Option.isSome_map (f := (·.2)), e, Option.isSome_map]

end Renaming

end Tazuna.Explore
