import Tazuna.Semantics.CascadeStates
import Tazuna.Smt.CommuteOrders
import Tazuna.Smt.Encode

/-! explore's check of a commute target on the cascades it runs, as TLC checks a property on the states it reaches:
at each step in progress the cascade of a step passes in the semantics' order, every two waiting own effects of the
target's own kinds, run in both orders by `commuteOrders`, the one reading of two orders that prove's commute lines
use. Where the orders show that the two do not commute, the state the step started from was reached by a run, so the
run is a counterexample (`commuteBreak_sound`), not a counterexample to induction. -/

namespace Tazuna.Explore

open Tazuna.Ir Tazuna.Ir.Step Tazuna.Smt

variable {T : List TypeDecl} {v : ServiceV}

/-- Whether an own effect is of the own kind `key`: its command or query by name, its caller, input, and rejection or
output types, and the site of its `on_answer`, as `OwnKey.Holds` reads them without the values. -/
def ownKindOf {e : Ty} : OwnKey → OwnEffectV e → Bool
  | .command _ n c i j a, .command n' c' i' j' _ f =>
    n == n' && (Ty.same c c').isSome && (Ty.same i i').isSome && (Ty.same j j').isSome && f.site == a.site &&
      (Ty.sames f.Γ a.Γ).isSome
  | .query _ n c i o a, .query n' c' i' o' _ f =>
    n == n' && (Ty.same c c').isSome && (Ty.same i i').isSome && (Ty.same o o').isSome && f.site == a.site &&
      (Ty.sames f.Γ a.Γ).isSome
  | _, _ => false

variable (T)

/-- Among the steps in progress `bs`, the first with two waiting own effects at the places `i` and `j`, the first of
the kind `k1` and the second of the kind `k2`, whose two orders `commuteOrders` finds not commuting. -/
def breakIn (bs : List (Acc v)) (k1 k2 : OwnKey) : Option (Acc v × Nat × Nat) :=
  bs.findSome? fun b =>
    (List.range b.own.length).findSome? fun i => (List.range b.own.length).findSome? fun j =>
      match b.own[i]?, b.own[j]? with
      | some e1, some e2 =>
        if i ≠ j ∧ ownKindOf k1 e1 = true ∧ ownKindOf k2 e2 = true ∧
            (commuteOrders T { b with own := dropTwo b.own i j } e1 e2).violated = true then some (b, i, j)
        else none
      | _, _ => none

/-- Where the cascade of a step from `s` on `x` passes two waiting own effects of the kinds `k1` and `k2` that do not
commute: the step in progress and their places. -/
def commuteBreak (s : State v) (x : Input v) (k1 k2 : OwnKey) : Option (Acc v × Nat × Nat) :=
  (begins T s x).bind fun a => breakIn T (cascadeStates T v.cascadeNat a) k1 k2

/-- The places in `checks` of the commute targets whose own kinds the steps in progress `bs` break (`breakIn`). -/
def breaksIn (checks : List (OwnKey × OwnKey)) (bs : List (Acc v)) : List Nat :=
  (checks.zipIdx.filter fun (ks, _) => (breakIn T bs ks.1 ks.2).isSome).map (·.2)

/-- The places in `checks` of the commute targets whose own kinds the cascade of a step from `s` on `x` breaks
(`commuteBreak`). explore reads them off the cascade the step itself ran (`Step.stepStates`). -/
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

/-- A break the check reports is one: the step from `s` on `x` starts a cascade that passes, in the semantics'
order, a step in progress with two waiting own effects of the kinds `k1` and `k2` whose orders, with the rest of the
queue left waiting, show that they do not commute (`commute_violates` turns that into `¬ Step.Commutes`). -/
theorem commuteBreak_sound {s : State v} {x : Input v} {k1 k2 : OwnKey} {b : Acc v} {i j : Nat}
    (h : commuteBreak T s x k1 k2 = some (b, i, j)) :
    ∃ a, Begins T s x a ∧ b ∈ cascadeStates T v.cascadeNat a ∧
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
      exact ⟨a, begins_spec T ha, hb', hi, hj, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
    · cases h
  · cases h

end Tazuna.Explore
