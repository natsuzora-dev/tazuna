import Tazuna.Smt.Unroll
import Tazuna.Smt.StepLike

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {L : Layout} {P : List AnySite} {W W' : AtomCheck}

theorem mapM_slots_isSome {s : SmtSort} {ss : List SmtSort} {d dt n : Nat} {x x' : Term (.dt d)} {β : Type}
    {f g : Slot (s :: ss) → Option β} (hfg : ∀ a b, (f a).isSome → (g b).isSome)
    (h : ((slotsOf d dt n (s :: ss) x).mapM f).isSome) : ((slotsOf d dt n (s :: ss) x').mapM g).isSome := by
  rw [mapM_isSome_iff] at h ⊢
  intro b hb
  cases n with
  | zero => simp [slotsOf] at hb
  | succ n => exact hfg _ b (h _ (List.mem_map.2 ⟨0, by simp, rfl⟩))

mutual
theorem atomsT_like (hW : W.keyed = W'.keyed) : (t : Ty) → (x x' : Term (L.sort t)) →
    (atomsT L W t x).isSome → (atomsT L W' t x').isSome
  | .int, _, _, _ | .str, _, _, _ | .point _, _, _, _ | .span, _, _, _ | .bool, _, _, _ => rfl
  | .id, _, _, h => by simpa only [atomsT, Option.isSome_map] using h
  | .dsl k a, _, _, h => by cases k <;> first | rfl | simp [atomsT] at h
  | .adt i a vs, x, x', h => by
    simp only [atomsT] at h ⊢
    cases hf : L.find? (.adt i a vs) with
    | none => simp [hf] at h
    | some _ =>
      simp only [hf, Option.bind_some] at h ⊢
      exact atomsAlts_like hW _ 0 vs x x' h
  | .tuple ts, x, x', h => by
    simp only [atomsT] at h ⊢
    cases hf : L.find? (.tuple ts) with
    | none => simp [hf] at h
    | some _ =>
      simp only [hf, Option.bind_some] at h ⊢
      exact atomsFields_like hW _ 0 ts x x' 0 h
  | .bag t, x, x', h => by
    simp only [atomsT] at h ⊢
    split at h
    · simp only [Option.isSome_map] at h ⊢
      exact mapM_slots_isSome (fun a b ha => by
        rw [Option.isSome_map] at ha ⊢; exact atomsT_like hW t _ _ ha) h
    · cases h
  | .list t, x, x', h => by
    simp only [atomsT] at h ⊢
    split at h
    · simp only [Option.isSome_map] at h ⊢
      exact mapM_slots_isSome (fun a b ha => by
        rw [Option.isSome_map] at ha ⊢; exact atomsT_like hW t _ _ ha) h
    · cases h
  | .table k w, x, x', h => by
    simp only [atomsT] at h ⊢
    split at h
    · simp only [← hW]
      split at h
      · rename_i hq
        simp only [hq, ↓reduceIte, Option.isSome_map] at h ⊢
        refine mapM_slots_isSome (fun a b ha => ?_) h
        rw [Option.isSome_map] at ha ⊢
        obtain ⟨c, hc1, hc2⟩ := Option.bind_eq_some_iff.1 (Option.isSome_iff_exists.1 ha).choose_spec
        obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 (atomsT_like hW k _ b.2.1 (by rw [hc1]; rfl))
        obtain ⟨_, hw, -⟩ := Option.map_eq_some_iff.1 hc2
        obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.1 (atomsT_like hW w _ b.2.2.1 (by rw [hw]; rfl))
        simp [hc', hw']
      · cases h
    · cases h
  | .fn .., _, _, h | .param _, _, _, h => by simp [atomsT] at h
theorem atomsFields_like (hW : W.keyed = W'.keyed) (d k : Nat) : (ts : List Ty) → (x x' : Term (.dt d)) → (j : Nat) →
    (atomsFields L W d k ts x j).isSome → (atomsFields L W' d k ts x' j).isSome
  | [], _, _, _, _ => rfl
  | t :: ts, x, x', j, h => by
    simp only [atomsFields] at h ⊢
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 (Option.isSome_iff_exists.1 h).choose_spec
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 (atomsT_like hW t _ (.sel d k j x') (by rw [hc]; rfl))
    obtain ⟨_, hr, -⟩ := Option.map_eq_some_iff.1 h
    simp only [hc', Option.bind_some, Option.isSome_map]
    exact atomsFields_like hW d k ts x x' (j + 1) (by rw [hr]; rfl)
theorem atomsAlts_like (hW : W.keyed = W'.keyed) (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (x x' : Term (.dt d)) →
    (atomsAlts L W d k vs x).isSome → (atomsAlts L W' d k vs x').isSome
  | _, [], _, _, _ => rfl
  | k, ⟨_, fs⟩ :: vs, x, x', h => by
    simp only [atomsAlts] at h ⊢
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 (Option.isSome_iff_exists.1 h).choose_spec
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 (atomsVariant_like hW d k fs x x' 0 (by rw [hc]; rfl))
    obtain ⟨_, hr, -⟩ := Option.map_eq_some_iff.1 h
    simp only [hc', Option.bind_some, Option.isSome_map]
    exact atomsAlts_like hW d (k + 1) vs x x' (by rw [hr]; rfl)
theorem atomsVariant_like (hW : W.keyed = W'.keyed) (d k : Nat) : (fs : List (Field Ty)) → (x x' : Term (.dt d)) →
    (j : Nat) → (atomsVariant L W d k fs x j).isSome → (atomsVariant L W' d k fs x' j).isSome
  | [], _, _, _, _ => rfl
  | ⟨_, t⟩ :: fs, x, x', j, h => by
    simp only [atomsVariant] at h ⊢
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 (Option.isSome_iff_exists.1 h).choose_spec
    obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 (atomsT_like hW t _ (.sel d k j x') (by rw [hc]; rfl))
    obtain ⟨_, hr, -⟩ := Option.map_eq_some_iff.1 h
    simp only [hc', Option.bind_some, Option.isSome_map]
    exact atomsVariant_like hW d k fs x x' (j + 1) (by rw [hr]; rfl)
end

end

section
variable {L : Layout} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L P v (shapes v)}

theorem validT_like {n : Nat} (inp : SymInput L v (shapes v) n) (f f' : Term .int) {t : Term .bool}
    (h : inp.validT L f = .ok t) : ∃ t', inp.validT L f' = .ok t' := by
  have at_ok : ∀ (ty : Ty) (x : Term (L.sort ty)) (c : Term .bool), atomsT L (.names f) ty x = some c →
      ∃ c', atomsT L (.names f') ty x = some c' :=
    fun ty x c hc => Option.isSome_iff_exists.1 (atomsT_like (W := .names f) (W' := .names f') rfl ty x x (by rw [hc]; rfl))
  cases inp
  case command i caller input =>
    simp only [SymInput.validT] at h ⊢
    obtain ⟨c, hc, h⟩ := bind_ok.1 h
    obtain ⟨x, hx, -⟩ := bind_ok.1 h
    obtain ⟨c', hc'⟩ := at_ok _ _ _ (need_ok.1 hc)
    obtain ⟨x', hx'⟩ := at_ok _ _ _ (need_ok.1 hx)
    rw [hc', hx']
    exact ⟨_, rfl⟩
  case answer k j to value =>
    simp only [SymInput.validT] at h ⊢
    obtain ⟨c', hc'⟩ := at_ok _ _ _ (need_ok.1 h)
    rw [hc']
    exact ⟨_, rfl⟩
  case event i value =>
    simp only [SymInput.validT] at h ⊢
    obtain ⟨c', hc'⟩ := at_ok _ _ _ (need_ok.1 h)
    rw [hc']
    exact ⟨_, rfl⟩
  all_goals exact ⟨_, rfl⟩

/-- An input kind's part of an unrolled step has terms from a state wherever it has them from another whose records
are alike, whatever the step meets and the ids shown before it. -/
theorem unrollKind_like {goal goal' : StepGoal L v senv.nT} {S S' : SymState L v (shapes v)}
    (hS : TermLike S.records S'.records) {shown shown' : List (Term .bool × Term (L.sort .id))} {sel sel' : Term .int}
    {inp : SymInput L v (shapes v) senv.nT} {x : KindPart L v senv.nT}
    (h : unrollKind L P v senv goal S shown sel inp = .ok x) :
    ∃ y, unrollKind L P v senv goal' S' shown' sel' inp = .ok y := by
  unfold unrollKind at h ⊢
  rcases ht : encodeStep L P v senv S inp with _ | t <;> rw [ht] at h
  · simp at h
  rcases hv : inp.validT L S.fresh with _ | valid <;> rw [hv] at h
  · simp at h
  rcases hw : need (lacksDatas inp.dataTys) (inp.wf L) with _ | wf <;> rw [hw] at h
  · simp at h
  obtain ⟨t', ht', -⟩ := fwd_ok_of (encodeStep_like P senv hS inp) ht
  obtain ⟨valid', hv'⟩ := validT_like inp S.fresh S'.fresh hv
  rw [ht', hv']
  exact ⟨_, rfl⟩

end

section
variable {L : Layout} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L P v (shapes v)}

/-- A step of an unrolled run that fixes a pick has no gaps wherever the step taking every kind at the same position
has none: each kind's gaps are its input's, not the state's (`encodeStep_like`). -/
theorem unrollOne_gaps {goal goal' : StepGoal L v senv.nT} {S S' : SymState L v (shapes v)}
    (hS : TermLike S.records S'.records) {shown shown' : List (Term .bool × Term (L.sort .id))} {i b : Nat}
    {p : Option (PickKind v)} (h : (unrollOne L P v senv goal S shown i b none).gaps = []) :
    (unrollOne L P v senv goal' S' shown' i b p).gaps = [] := by
  simp only [unrollOne] at h ⊢
  rw [List.filterMap_eq_nil_iff] at h ⊢
  intro r hr
  obtain ⟨inp, hinp, rfl⟩ := List.mem_map.1 hr
  have hl := h _ (List.mem_map_of_mem (List.mem_filter.2 ⟨(List.mem_filter.1 hinp).1, rfl⟩))
  rcases hx : unrollKind L P v senv goal S shown (Term.var b) inp with x | x <;> rw [hx] at hl
  · cases hl
  obtain ⟨y, hy⟩ := unrollKind_like (goal' := goal') (shown' := shown') (sel' := Term.var b) hS hx
  rw [hy]

theorem unrollOne_after {goal goal' : StepGoal L v senv.nT} {S S' : SymState L v (shapes v)}
    (hS : TermLike S.records S'.records) {shown shown' : List (Term .bool × Term (L.sort .id))} {i b : Nat}
    {p : Option (PickKind v)} (h : (unrollOne L P v senv goal S shown i b none).gaps = []) :
    TermLike (unrollOne L P v senv goal S shown i b none).step.after.records
      (unrollOne L P v senv goal' S' shown' i b p).step.after.records := by
  simp only [unrollOne] at h ⊢
  generalize (placeKinds (unrollKinds (L := L) v (shapes v) senv.nT (i != 0)) (b + 1)).fst = inps at h ⊢
  cases inps with
  | nil => exact termLike_share hS
  | cons inp0 rest =>
    apply termLike_of_none
    have h0 := (List.filterMap_eq_nil_iff.1 h) (unrollKind L P v senv goal S shown (Term.var b) inp0) (by simp)
    rcases hx : unrollKind L P v senv goal S shown (Term.var b) inp0 with x0 | x0 <;> rw [hx] at h0
    · cases h0
    simp only [Option.all, List.filter_cons, ↓reduceIte, List.map_cons, hx, List.filterMap_cons]
    rfl

theorem unrollSteps_like : (fs : List (Option (PickKind v))) → (S S' : SymState L v (shapes v)) →
    TermLike S.records S'.records → (shown shown' : List (Term .bool × Term (L.sort .id))) → (i b : Nat) →
    (unrollSteps L P v senv S shown i b (List.replicate fs.length none)).gaps = [] →
    (unrollSteps L P v senv S' shown' i b fs).gaps = [] ∧
      TermLike (unrollSteps L P v senv S shown i b (List.replicate fs.length none)).last.records
        (unrollSteps L P v senv S' shown' i b fs).last.records
  | [], _, _, hS, _, _, _, _, _ => ⟨rfl, hS⟩
  | p :: fs, S, S', hS, shown, shown', i, b, h => by
    simp only [List.length_cons, List.replicate_succ, unrollSteps, List.append_eq_nil_iff] at h ⊢
    have ho := unrollOne_gaps (goal' := .taken) (shown' := shown') (p := p) hS h.1
    have ha := unrollOne_after (goal' := .taken) (shown' := shown') (p := p) hS h.1
    have hn : (unrollOne L P v senv .taken S' shown' i b p).next =
        (unrollOne L P v senv .taken S shown i b none).next := rfl
    rw [hn]
    obtain ⟨h1, h2⟩ := unrollSteps_like fs _ _ ha _ (shown' ++ (unrollOne L P v senv .taken S' shown' i b p).step.shows)
      (i + 1) _ h.2
    exact ⟨⟨ho, h1⟩, h2⟩

end

end Tazuna.Smt
