import Tazuna.Smt.Encode.Picks

/-! The claims of the built-ins that name or make a request. -/

namespace Tazuna.Smt

open Tazuna.Ir BuildE G
variable {T : Signatures} {M : SolverModel} {L : Layout T} {t : TermTable}

theorem externalCommand_ok : PrimOk T M L .externalCommand := by
  intro pl args hp t s h X; cases h
  refine rel_known rfl ?_ ?_; · exact fun _ _ => trivial
  exact fun _ _ _ => rfl

theorem command_ok : PrimOk T M L .command := by
  intro pl args hp t s h X; cases h
  refine rel_known rfl ?_ ?_; · exact fun _ _ => trivial
  exact fun _ _ _ => rfl

theorem ownCommand_ok : PrimOk T M L .ownCommand := by
  intro pl args hp t s h X; cases h
  refine rel_known rfl ?_ ?_; · exact fun _ _ => trivial
  exact fun _ _ _ => rfl

theorem query_ok : PrimOk T M L .query := by
  intro pl args hp t s h X; cases h
  refine rel_known rfl ?_ ?_; · exact fun _ _ => trivial
  exact fun _ _ _ => rfl

theorem ownQuery_ok : PrimOk T M L .ownQuery := by
  intro pl args hp t s h X; cases h
  refine rel_known rfl ?_ ?_; · exact fun _ _ => trivial
  exact fun _ _ _ => rfl

theorem outside_ok : PrimOk T M L .outside := by
  intro pl args hp t s h X; cases h
  refine rel_known rfl ?_ ?_; · exact fun _ _ => trivial
  exact fun _ _ _ => trivial

theorem externalQuery_ok : PrimOk T M L .externalQuery := by
  intro pl args hp t s h X; cases h
  refine rel_known rfl ?_ ?_; · exact fun _ _ => trivial
  exact fun _ _ ⟨hf, _⟩ => ⟨rfl, hf⟩

theorem rule_ok : PrimOk T M L .rule := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  exact fun xs a _ => one_keeps ((lit_keeps true).mono fun _ _ _ => show RelWith L _ _ (.dsl .rule _) _ _ from (RelWith_dsl L).mpr trivial)

theorem requestExternalCommand_ok : PrimOk T M L .requestExternalCommand := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine fun xs (nm, x, f, _) ⟨hn, hx, hf, _⟩ => termOf_keeps (T := T) (M := M) fun it _ hit => .bind (externalT_keeps (M := M)) fun h1 r hr =>
    one_keeps fun X hX => (RelWith_dsl (k := .request) (a := [_]) _).mpr ?_
  obtain ⟨_, env, rfl, he⟩ := closureRel_le (X' := X) (t := .fn _ (.list _)) (c := xs.tl.tl.hd.val) (by le_chain) hf
  have hx := relV_up _ (structureFreeArg hp rfl 1) (Ty.down _ (structureFreeArg hp rfl 1) x) _ (by erw [Ty.up_down]; exact hit X (by le_chain) x (Rel.le (by le_chain) hx))
  obtain rfl : nm = _ := hn
  exact hr X hX (_, (), env, ()) ⟨hx, rfl, he⟩

theorem requestExternalQuery_ok : PrimOk T M L .requestExternalQuery := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine fun xs ((nm, g), x, f, _) ⟨⟨hn, hg⟩, hx, hf, _⟩ => termOf_keeps (T := T) (M := M) fun it _ hit => .bind (externalT_keeps (M := M)) fun h1 r hr =>
    one_keeps fun X hX => (RelWith_dsl (k := .request) (a := [_]) _).mpr ?_
  obtain ⟨_, env, rfl, he⟩ := closureRel_le (X' := X) (t := .fn _ (.list _)) (c := xs.tl.tl.hd.val) (by le_chain) hf
  obtain ⟨_, envg, rfl, heg⟩ := closureRel_le (X' := X) (t := .fn _ .bool) (c := xs.hd.val.2) (by le_chain) hg
  have hx := relV_up _ (structureFreeArg hp rfl 1) (Ty.down _ (structureFreeArg hp rfl 1) x) _ (by erw [Ty.up_down]; exact hit X (by le_chain) x (Rel.le (by le_chain) hx))
  obtain rfl : nm = _ := hn
  exact hr X hX (_, envg, env, ()) ⟨hx, heg, he⟩

theorem requestCommand_ok : PrimOk T M L .requestCommand := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine fun xs (cmd, x, f, _) ⟨hn, hx, hf, _⟩ => termOf_keeps (T := T) (M := M) fun it _ hit => .bind (ownT_keeps (M := M)) fun h1 r hr =>
    one_keeps fun X hX => (RelWith_dsl (k := .request) (a := [_]) _).mpr ?_
  obtain ⟨_, env, rfl, he⟩ := closureRel_le (X' := X) (t := .fn _ (.list _)) (c := xs.tl.tl.hd.val) (by le_chain) hf
  have hx := relV_up _ (structureFreeArg hp rfl 2) (Ty.down _ (structureFreeArg hp rfl 2) x) _ (by erw [Ty.up_down]; exact hit X (by le_chain) x (Rel.le (by le_chain) hx))
  replace hn : cmd.1.handle = xs.hd.val := hn
  have h := hr X hX (_, env, ()) ⟨hx, he⟩
  simp only [OwnKind.request, ← hn] at h
  exact h

theorem requestQuery_ok : PrimOk T M L .requestQuery := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine fun xs (q, x, f, _) ⟨hn, hx, hf, _⟩ => termOf_keeps (T := T) (M := M) fun it _ hit => .bind (ownT_keeps (M := M)) fun h1 r hr =>
    one_keeps fun X hX => (RelWith_dsl (k := .request) (a := [_]) _).mpr ?_
  obtain ⟨_, env, rfl, he⟩ := closureRel_le (X' := X) (t := .fn _ (.list _)) (c := xs.tl.tl.hd.val) (by le_chain) hf
  have hx := relV_up _ (structureFreeArg hp rfl 2) (Ty.down _ (structureFreeArg hp rfl 2) x) _ (by erw [Ty.up_down]; exact hit X (by le_chain) x (Rel.le (by le_chain) hx))
  replace hn : q.1.handle = xs.hd.val := hn
  have h := hr X hX (_, env, ()) ⟨hx, he⟩
  simp only [OwnKind.request, ← hn] at h
  exact h

end Tazuna.Smt
