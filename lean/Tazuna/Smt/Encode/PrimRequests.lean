import Tazuna.Smt.Encode.PrimSteps

/-! The claims of the built-ins that name or make a request, and every built-in's claim. -/

namespace Tazuna.Smt

open Tazuna.Ir GrownE G
variable {T : TypeTable} {M : SolverModel} {L : Layout} {t : TermTable}

/-- A built-in whose code is there without a term of its own, and always fits. -/
theorem rel_known {ps : List Ty} {r : Ty} (hr : r.isFn = false) {f : (Ty.fn ps r).den T} {φ : Fitting T (.fn ps r)} (hφ : ∀ a φs, (φ a φs).1)
    {k : {u : TermTable} → CodesIn L ps u → CodeIn L r u}
    (h : ∀ {u} (xs : CodesIn L ps u) (a : Ty.dens T ps), Rels M L u ps a xs.val → Rel M L u r (f a) (k xs).val) {X : TermTable} :
    Rel M L X (.fn ps r) f (closed (fun xs => always (.pure (k xs))) (t := t)).val ∧
      FRel M L X (.fn ps r) f φ (closed (fun xs => always (.pure (k xs))) (t := t)).val :=
  rel_closed hr fun xs a ha => .mono (always_keeps fun _ hX => (h xs a ha).le hX) fun _ _ _ h => .always (hφ a) h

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
  replace hf : ClosureRel X M L f xs.tl.tl.hd.val := closureRel_le (h1.trans hX) hf
  obtain ⟨d, n, k, de, da, hd, hk, ⟨m, hde⟩, ⟨m', hda⟩, hden⟩ := hr X hX
  have hdi := (Ty.isStructureFree_inst (Prim.structureFreeOf hp rfl) (.param 1)).trans rfl
  have hi := hit X (h1.trans hX) x (Rel.le (h1.trans hX) hx)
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
  replace hf : ClosureRel X M L f xs.tl.tl.hd.val := closureRel_le (h1.trans hX) hf
  replace hg : ClosureRel X M L g xs.hd.val.2 := closureRel_le (h1.trans hX) hg
  obtain ⟨d, n, k, de, da, hd, hk, ⟨m, hde⟩, ⟨m', hda⟩, hden⟩ := hr X hX
  have hdi := (Ty.isStructureFree_inst (Prim.structureFreeOf hp rfl) (.param 1)).trans rfl
  have hi := hit X (h1.trans hX) x (Rel.le (h1.trans hX) hx)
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
  replace hf : ClosureRel X M L f xs.tl.tl.hd.val := closureRel_le (h1.trans hX) hf
  obtain ⟨d, n, k, da, hd, hk, ⟨m', hda⟩, hden⟩ := hr X hX
  have hdi := (Ty.isStructureFree_inst (Prim.structureFreeOf hp rfl) (.param 2)).trans rfl
  have hi := hit X (h1.trans hX) x (Rel.le (h1.trans hX) hx)
  refine (RelWith_dsl (k := .request) (a := [_]) L).mpr ?_
  refine ⟨d, n, hd, k, _, _, hk, hden, hn, rfl, rfl, hf.2.1, hf.2.2.1, _, _, rfl, ?_, ?_⟩
  · exact relV_up _ hdi (Ty.down _ hdi x) _ (by erw [Ty.up_down]; exact hi)
  · exact ⟨da, m', _, hf.2.2.1 ▸ hda, rfl, hf.2.2.2⟩

theorem requestQuery_ok : PrimOk T M L .requestQuery := by
  intro pl args hp t s h X; cases h
  refine rel_one (hr := rfl) ?_ ?_; · exact fun _ _ => trivial
  refine fun xs (cmd, x, f, _) ⟨hn, hx, hf, _⟩ => termOf_keeps (T := T) (M := M) fun it _ hit => .bind (ownT_keeps (M := M)) fun h1 r hr =>
    one_keeps fun X hX => ?_
  replace hf : ClosureRel X M L f xs.tl.tl.hd.val := closureRel_le (h1.trans hX) hf
  obtain ⟨d, n, k, da, hd, hk, ⟨m', hda⟩, hden⟩ := hr X hX
  have hdi := (Ty.isStructureFree_inst (Prim.structureFreeOf hp rfl) (.param 2)).trans rfl
  have hi := hit X (h1.trans hX) x (Rel.le (h1.trans hX) hx)
  refine (RelWith_dsl (k := .request) (a := [_]) L).mpr ?_
  refine ⟨d, n, hd, k, _, _, hk, hden, hn, rfl, rfl, hf.2.1, hf.2.2.1, _, _, rfl, ?_, ?_⟩
  · exact relV_up _ hdi (Ty.down _ hdi x) _ (by erw [Ty.up_down]; exact hi)
  · exact ⟨da, m', _, hf.2.2.1 ▸ hda, rfl, hf.2.2.2⟩

theorem primCode_ok (p : Prim) : PrimOk T M L p := by
  cases p
  case length => exact length_ok
  case dateFromEpochDay => exact dateFromEpochDay_ok
  case durationMilliseconds => exact durationMilliseconds_ok
  case dateAddDays => exact dateAddDays_ok
  case durationAdd => exact durationAdd_ok
  case instantAdd => exact instantAdd_ok
  case dateDaysBetween => exact dateDaysBetween_ok
  case instantDiff => exact instantDiff_ok
  case instantIsBefore => exact instantIsBefore_ok
  case instantIsAfter => exact instantIsAfter_ok
  case durationSeconds => exact durationSeconds_ok
  case durationMinutes => exact durationMinutes_ok
  case durationHours => exact durationHours_ok
  case fresh => exact fresh_ok
  case outsideId => exact outsideId_ok
  case bagSize => exact bagSize_ok
  case tableSize => exact tableSize_ok
  case bagCount => exact bagCount_ok
  case bagAny => exact bagAny_ok
  case bagAll => exact bagAll_ok
  case bagSum => exact bagSum_ok
  case bagFilter => exact bagFilter_ok
  case tableCount => exact tableCount_ok
  case tableAny => exact tableAny_ok
  case tableAll => exact tableAll_ok
  case tableFilter => exact tableFilter_ok
  case bagMap => exact bagMap_ok
  case tableMap => exact tableMap_ok
  case tableKeys => exact tableKeys_ok
  case tableValues => exact tableValues_ok
  case bagMinBy => exact bagMinBy_ok
  case bagMaxBy => exact bagMaxBy_ok
  case bagInsert => exact bagInsert_ok
  case bagContains => exact bagContains_ok
  case tableNew => exact tableNew_ok
  case tableRemove => exact tableRemove_ok
  case tableInsert => exact tableInsert_ok
  case bagFromList => exact bagFromList_ok
  case tableFromList => exact tableFromList_ok
  case require => exact require_ok
  case tableGet => exact tableGet_ok
  case tableLookup => exact tableLookup_ok
  case externalCommand => exact externalCommand_ok
  case command => exact command_ok
  case ownCommand => exact ownCommand_ok
  case query => exact query_ok
  case ownQuery => exact ownQuery_ok
  case outside => exact outside_ok
  case externalQuery => exact externalQuery_ok
  case rule => exact rule_ok
  case requestExternalCommand => exact requestExternalCommand_ok
  case requestExternalQuery => exact requestExternalQuery_ok
  case requestCommand => exact requestCommand_ok
  case requestQuery => exact requestQuery_ok
  all_goals intro pl args hp t s h; simp [primCode] at h
end Tazuna.Smt
