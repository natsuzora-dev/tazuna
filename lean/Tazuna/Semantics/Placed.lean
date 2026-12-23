import Tazuna.Semantics.Uses

/-! What an expression whose every construct has a place (`ExprAt.Placed`) passes on: the closures it writes and the
handles it names have one too. -/

namespace Tazuna.Ir

variable {T : Signatures} {k : Nat} {W : NodeRef → Prop}

theorem ExprAt.placed_collect {α : Type} {v : Visit T k α} {Q : α → Prop}
    (hown : ∀ {Γ : List Ty} {t : Ty} (e : Expr T k Γ t), e.Placed W → ∀ a ∈ v.own e, Q a) {Γ : List Ty} {t : Ty}
    (e : Expr T k Γ t) : e.Placed W → ∀ a ∈ e.collect v, Q a := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.Placed W → ∀ a ∈ e.collect v, Q a)
    (motive_2 := fun _ _ es => es.Placed W → ∀ a ∈ es.collect v, Q a)
    (motive_3 := fun _ _ es => es.Placed W → ∀ a ∈ es.collect v, Q a)
    (motive_4 := fun _ _ p => p.Placed W → ∀ a ∈ p.collect v, Q a)
    (motive_5 := fun _ _ _ _ _ cs => cs.Placed W → ∀ a ∈ cs.collect v, Q a)
  all_goals intros
  all_goals rename_i h a ha
  all_goals first
    | (have h' := hown _ h a; simp only [ExprAt.Placed] at h)
    | simp only [ExprsAt.Placed, ItemsAt.Placed, PatchAt.Placed, ClausesAt.Placed] at h
  all_goals simp only [ExprAt.collect_int, ExprAt.collect_str, ExprAt.collect_bool, ExprAt.collect_var,
    ExprAt.collect_global, ExprAt.collect_prim, ExprAt.collect_ctor, ExprAt.collect_tuple, ExprAt.collect_field,
    ExprAt.collect_index, ExprAt.collect_not, ExprAt.collect_neg, ExprAt.collect_lam, ExprAt.collect_update,
    ExprAt.collect_call, ExprAt.collect_let, ExprAt.collect_bin, ExprAt.collect_case, ExprAt.collect_list,
    ExprAt.collect_close, ExprAt.collect_closeRequest, ExprsAt.collect_nil, ExprsAt.collect_cons, ItemsAt.collect_nil,
    ItemsAt.collect_cons, PatchAt.collect_nil, PatchAt.collect_keep, PatchAt.collect_set, ClausesAt.collect_nil,
    ClausesAt.collect_cons, ClausesAt.collect_guarded, List.mem_append, List.not_mem_nil] at ha
  all_goals grind

theorem ExprAt.placed_true {Γ : List Ty} {t : Ty} (e : Expr T k Γ t) : e.Placed fun _ => True := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.Placed fun _ => True) (motive_2 := fun _ _ es => es.Placed fun _ => True)
    (motive_3 := fun _ _ es => es.Placed fun _ => True) (motive_4 := fun _ _ p => p.Placed fun _ => True)
    (motive_5 := fun _ _ _ _ _ cs => cs.Placed fun _ => True)
  all_goals intros
  all_goals simp_all [ExprAt.Placed, ExprsAt.Placed, ItemsAt.Placed, PatchAt.Placed, ClausesAt.Placed]

theorem Code.placed_true (D : Code T) : D.Placed fun _ => True :=
  ⟨fun g => (D.global g).placed_true, fun s => ⟨trivial, (D.site s).body.placed_true⟩⟩

theorem Code.placed_body {D : Code T} (h : D.Placed W) (k : Nat) (hk : k < T.size) : (D.body k hk).Placed W :=
  D.body_of (Q := fun e => e.Placed W) h.1 (fun s => (h.2 s).2) k hk

theorem Code.placed_collect {α : Type} {f : Collect T α} {Q : α → Prop}
    (h : ∀ {k : Nat} {Γ : List Ty} {t : Ty} (e : Expr T k Γ t), e.Placed W → ∀ a ∈ f e, Q a) {D : Code T}
    (hD : D.Placed W) : ∀ a ∈ D.collect f, Q a := by
  intro a ha
  obtain ⟨k, -, ha⟩ := List.mem_flatMap.1 ha
  exact h _ (Code.placed_body hD k k.2) a ha

theorem handleAtPlaced_placed {Γ ps : List Ty} {r : Ty} {f : Expr T k Γ (.fn ps r)} {args : Exprs T k Γ ps}
    (h : f.Placed W) :
    ∀ x ∈ handleAtPlaced f args, W x.1 := by
  intro x hx
  unfold handleAtPlaced at hx
  split at hx
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact h
  · cases hx

theorem Code.placed_handles {D : Code T} (h : D.Placed W) : ∀ x ∈ D.collect handlesAtC, W x.1 :=
  Code.placed_collect (f := handlesAtC) (Q := fun x => W x.1) (fun e he => ExprAt.placed_collect (fun e h x hx => by
    cases e <;> try cases hx
    case call => exact handleAtPlaced_placed h.1 x (Option.mem_toList.1 hx)
    case prim =>
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      exact h) e he) h

end Tazuna.Ir
