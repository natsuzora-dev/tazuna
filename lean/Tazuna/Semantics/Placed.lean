import Tazuna.Semantics.Uses

/-! What an expression whose every construct has a place (`ExprAt.Placed`) passes on: the closures it writes and the
handles it names have one too. -/

namespace Tazuna.Ir

variable {T : TypeTable} {G : List Ty} {W : NodeRef → Prop}

/-- Every construct a closure is made of has a place: its site, its body, and the definitions the body names. -/
structure AnySite.Placed (W : NodeRef → Prop) (s : AnySite T) : Prop where
  place : W s.source.site.place
  defs : s.source.defs.Placed W
  body : s.source.body.Placed W

theorem ExprAt.placed_collect {α : Type} {v : Visit T G α} {Q : α → Prop}
    (hown : ∀ {Γ : List Ty} {t : Ty} (e : Expr T G Γ t), e.Placed W → ∀ a ∈ v.own e, Q a) {Γ : List Ty} {t : Ty}
    (e : Expr T G Γ t) : e.Placed W → ∀ a ∈ e.collect v, Q a := by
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

theorem ExprAt.placed_true {Γ : List Ty} {t : Ty} (e : Expr T G Γ t) : e.Placed fun _ => True := by
  revert Γ t e
  apply ExprAt.rec (motive_1 := fun _ _ e => e.Placed fun _ => True) (motive_2 := fun _ _ es => es.Placed fun _ => True)
    (motive_3 := fun _ _ es => es.Placed fun _ => True) (motive_4 := fun _ _ p => p.Placed fun _ => True)
    (motive_5 := fun _ _ _ _ _ cs => cs.Placed fun _ => True)
  all_goals intros
  all_goals simp_all [ExprAt.Placed, ExprsAt.Placed, ItemsAt.Placed, PatchAt.Placed, ClausesAt.Placed]

theorem Defs.placed_true : {G : List Ty} → (D : Defs T G) → D.Placed fun _ => True
  | [], .nil => trivial
  | _ :: _, .snoc defs _ body => ⟨Defs.placed_true defs, body.placed_true⟩

theorem Defs.placed_collect {α : Type} {f : Collect T α} {Q : α → Prop}
    (h : ∀ {G Γ : List Ty} {t : Ty} (D : Defs T G) (e : Expr T G Γ t), D.Placed W → e.Placed W → ∀ a ∈ f D e, Q a) :
    {G : List Ty} → (D : Defs T G) → D.Placed W → ∀ a ∈ D.collect f, Q a
  | [], .nil, _, _, ha => nomatch ha
  | _ :: _, .snoc defs _ body, hD, a, ha =>
    (List.mem_append.1 ha).elim (Defs.placed_collect h defs hD.1 a) (h defs body hD.1 hD.2 a)

theorem ExprAt.placed_sites {Γ : List Ty} {t : Ty} {D : Defs T G} (hD : D.Placed W) (e : Expr T G Γ t)
    (h : e.Placed W) :
    ∀ s ∈ e.sites D, s.Placed W := by
  rw [ExprAt.sites_eq_collect]
  refine ExprAt.placed_collect (fun e h s hs => ?_) e h
  cases e <;> try cases hs
  all_goals first
    | exact ⟨h.1, hD, h.2.2⟩
    | (rename_i hs; cases hs)

theorem Defs.placed_sites (D : Defs T G) (h : D.Placed W) : ∀ s ∈ D.sites, s.Placed W :=
  Defs.placed_collect (fun _ e hD he => ExprAt.placed_sites hD e he) D h

theorem handleAtPlaced_placed {Γ ps : List Ty} {r : Ty} {f : Expr T G Γ (.fn ps r)} {args : Exprs T G Γ ps}
    (h : f.Placed W) :
    ∀ x ∈ handleAtPlaced f args, W x.1 := by
  intro x hx
  unfold handleAtPlaced at hx
  split at hx
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact h
  · cases hx

theorem Defs.placed_handles (D : Defs T G) (h : D.Placed W) : ∀ x ∈ D.collect handlesAtC, W x.1 :=
  Defs.placed_collect (fun _ e _ he => ExprAt.placed_collect (fun e h x hx => by
    cases e <;> try cases hx
    case call => exact handleAtPlaced_placed h.1 x (Option.mem_toList.1 hx)
    case prim =>
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      exact h) e he) D h

end Tazuna.Ir
