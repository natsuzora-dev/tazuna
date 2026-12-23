import Tazuna.Smt.Encode.Picks

/-! The claims of the built-ins that name or make a request. -/

namespace Tazuna.Smt

open Tazuna.Ir BuildE G
variable {T : Signatures} {M : SolverModel} {L : Layout} {t : TermTable}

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
    one_keeps fun X hX => ?_
  replace hf : ClosureRel X M L f xs.tl.tl.hd.val := closureRel_le (by le_chain) hf
  obtain ⟨d, n, k, de, da, hd, hk, ⟨m, hde⟩, ⟨m', hda⟩, hden⟩ := hr X hX
  have hdi := (Ty.isStructureFree_inst (Prim.structureFreeOf hp rfl) (.param 1)).trans rfl
  have hi := hit X (by le_chain) x (Rel.le (by le_chain) hx)
  refine (RelWith_dsl (k := .request) (a := [_]) L).mpr ?_
  refine ⟨d, n, hd, k, _, _, hk, hden, hn, rfl, rfl, rfl, hf.2.1, hf.2.2.1, _, _, _, rfl, ?_, ?_, ?_⟩
  · exact relV_up _ hdi (Ty.down _ hdi x) _ (by erw [Ty.up_down]; exact hi)
  · exact ⟨da, m', _, hf.2.2.1 ▸ hda, rfl, hf.2.2.2⟩
  · exact ⟨de, m, hde, rfl⟩

theorem requestExternalQuery_ok : PrimOk T M L .requestExternalQuery := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine fun xs ((nm, g), x, f, _) ⟨⟨hn, hg⟩, hx, hf, _⟩ => termOf_keeps (T := T) (M := M) fun it _ hit => .bind (externalT_keeps (M := M)) fun h1 r hr =>
    one_keeps fun X hX => ?_
  replace hf : ClosureRel X M L f xs.tl.tl.hd.val := closureRel_le (by le_chain) hf
  replace hg : ClosureRel X M L g xs.hd.val.2 := closureRel_le (by le_chain) hg
  obtain ⟨d, n, k, de, da, hd, hk, ⟨m, hde⟩, ⟨m', hda⟩, hden⟩ := hr X hX
  have hdi := (Ty.isStructureFree_inst (Prim.structureFreeOf hp rfl) (.param 1)).trans rfl
  have hi := hit X (by le_chain) x (Rel.le (by le_chain) hx)
  refine (RelWith_dsl (k := .request) (a := [_]) L).mpr ?_
  refine ⟨d, n, hd, k, _, _, hk, hden, hn, rfl, rfl, rfl, hf.2.1, hf.2.2.1, _, _, _, rfl, ?_, ?_, ?_⟩
  · exact relV_up _ hdi (Ty.down _ hdi x) _ (by erw [Ty.up_down]; exact hi)
  · exact ⟨da, m', _, hf.2.2.1 ▸ hda, rfl, hf.2.2.2⟩
  · exact ⟨hg.2.1, hg.2.2.1, de, m, _, hg.2.2.1 ▸ hde, rfl, hg.2.2.2⟩

theorem requestCommand_ok : PrimOk T M L .requestCommand := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine fun xs (cmd, x, f, _) ⟨hn, hx, hf, _⟩ => termOf_keeps (T := T) (M := M) fun it _ hit => .bind (ownT_keeps (M := M)) fun h1 r hr =>
    one_keeps fun X hX => ?_
  replace hf : ClosureRel X M L f xs.tl.tl.hd.val := closureRel_le (by le_chain) hf
  obtain ⟨d, n, k, da, hd, hk, ⟨m', hda⟩, hden⟩ := hr X hX
  have hdi := (Ty.isStructureFree_inst (Prim.structureFreeOf hp rfl) (.param 2)).trans rfl
  have hi := hit X (by le_chain) x (Rel.le (by le_chain) hx)
  refine (RelWith_dsl (k := .request) (a := [_]) L).mpr ?_
  refine ⟨d, n, hd, k, _, _, hk, hden, hn, rfl, rfl, hf.2.1, hf.2.2.1, _, _, rfl, ?_, ?_⟩
  · exact relV_up _ hdi (Ty.down _ hdi x) _ (by erw [Ty.up_down]; exact hi)
  · exact ⟨da, m', _, hf.2.2.1 ▸ hda, rfl, hf.2.2.2⟩

theorem requestQuery_ok : PrimOk T M L .requestQuery := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine fun xs (cmd, x, f, _) ⟨hn, hx, hf, _⟩ => termOf_keeps (T := T) (M := M) fun it _ hit => .bind (ownT_keeps (M := M)) fun h1 r hr =>
    one_keeps fun X hX => ?_
  replace hf : ClosureRel X M L f xs.tl.tl.hd.val := closureRel_le (by le_chain) hf
  obtain ⟨d, n, k, da, hd, hk, ⟨m', hda⟩, hden⟩ := hr X hX
  have hdi := (Ty.isStructureFree_inst (Prim.structureFreeOf hp rfl) (.param 2)).trans rfl
  have hi := hit X (by le_chain) x (Rel.le (by le_chain) hx)
  refine (RelWith_dsl (k := .request) (a := [_]) L).mpr ?_
  refine ⟨d, n, hd, k, _, _, hk, hden, hn, rfl, rfl, hf.2.1, hf.2.2.1, _, _, rfl, ?_, ?_⟩
  · exact relV_up _ hdi (Ty.down _ hdi x) _ (by erw [Ty.up_down]; exact hi)
  · exact ⟨da, m', _, hf.2.2.1 ▸ hda, rfl, hf.2.2.2⟩

end Tazuna.Smt
