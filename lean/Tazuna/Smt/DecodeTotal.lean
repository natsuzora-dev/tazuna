import Tazuna.Smt.Sorts

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)}

theorem sorted_of_varSorted {t : Ty} {w : Val} (ht : t.isStructureFree T = true) (h : VarSorted L T t w) : Sorted L T t w := by
  unfold VarSorted at h
  split at h
  · simp at ht
  · exact h

theorem sorted_append_left {A B : List Ty} (hM : ∀ n (h : n < (A ++ B).length), VarSorted L T (A ++ B)[n] (M.vars n))
    (hA : ∀ t ∈ A, t.isStructureFree T = true) : ∀ n (h : n < A.length), Sorted L T A[n] (M.vars (0 + n)) := by
  intro n h
  have hs := hM n (by simp; omega)
  rw [List.getElem_append_left h] at hs
  rw [Nat.zero_add]
  exact sorted_of_varSorted (hA _ (List.getElem_mem h)) hs

theorem sorted_append_right {A B : List Ty} (hM : ∀ n (h : n < (A ++ B).length), VarSorted L T (A ++ B)[n] (M.vars n))
    (hB : ∀ t ∈ B, t.isStructureFree T = true) : ∀ n (h : n < B.length), Sorted L T B[n] (M.vars (A.length + n)) := by
  intro n h
  have hs := hM (A.length + n) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at hs
  simp only [Nat.add_sub_cancel_left] at hs
  exact sorted_of_varSorted (hB _ (List.getElem_mem h)) hs



theorem forall2_range_vars : (tys : List Ty) → (b : Nat) →
    (∀ n (h : n < tys.length), Sorted L T tys[n] (M.vars (b + n))) →
    Forall2 (fun t x => Sorted L T t (M.vars x)) tys ((List.range tys.length).map (b + ·))
  | [], _, _ => trivial
  | t :: tys, b, h => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine ⟨h 0 (by simp), ?_⟩
    have e : ((b + ·) ∘ Nat.succ) = ((b + 1) + ·) := by funext i; simp only [Function.comp]; omega
    rw [e]
    exact forall2_range_vars tys (b + 1) fun n hn => by
      have := h (n + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 n] using this

theorem machinesSorted_vars {X : TermTable} {v : ServiceV T} : (ms : List (MachineV T v.data v.event)) →
    (xs : PerMachine (fun m => Tm (L.sort m.table)) ms) → (k : Nat) →
    X.dens M (tableTerms xs) = (List.range ms.length).map (fun j => M.vars (k + j)) →
    (∀ i (h : i < ms.length), Sorted L T ms[i].table (M.vars (k + i))) → MachinesSorted X M L ms xs
  | [], .nil, _, _, _ => trivial
  | m :: ms, .cons x xs, k, he, h => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map] at he
    simp only [tableTerms, TermTable.dens, List.map_cons, List.cons.injEq] at he
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    refine ⟨by rw [he.1]; simpa using h0, machinesSorted_vars ms xs (k + 1) ?_ fun i hi => ?_⟩
    · rw [TermTable.dens, he.2]; apply List.map_congr_left; intro i _; simp only [Function.comp]; congr 1; omega
    · have := h (i + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- State variables in their sorts, where the state's checks hold, decode. -/
theorem vars_decode (b : Nat) {v : ServiceV T} (lf : LayoutFacts v) {X : TermTable} {S : SymState L v}
    (hv : S.IsVars X b) {wf below : Tm .bool}
    (htot : ∀ M, Sorted L T v.data (X.den M S.data.id) → PendingSorted L lf (X.den M S.pending.id) →
      MachinesSorted X M L v.machines S.machines → (∃ n, X.den M S.now.id = .int n) →
      (∃ n, X.den M S.fresh.id = .int n) → (∃ n, X.den M S.nextId.id = .int n) →
      X.Holds M wf → X.Holds M below → ∃ s, S.decode X M L lf = some s)
    (hH : X.Holds M wf) (hbH : X.Holds M below)
    (hs : ∀ n (h : n < (stateTys v).length), Sorted L lf.table (stateTys v)[n] (M.vars (b + n))) :
    ∃ s, S.decode X M L lf = some s := by
  have hf : ∀ f : StateField, Sorted L lf.table (f.ty v) (M.vars (b + f.index)) := fun f => by
    have e := StateField.getElem?_index (StateField.ty v) (v.machines.map (·.table)) f
    obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.1 e
    simpa [stateTys, he] using hs f.index (by simpa [stateTys] using h)
  have hm : ∀ i (h : i < v.machines.length), Sorted L T v.machines[i].table (M.vars (b + StateField.all.length + i)) :=
    fun i h => by
      have e := StateField.getElem?_rest (StateField.ty v) (v.machines.map (·.table)) i
      rw [List.getElem?_map, List.getElem?_eq_getElem h] at e
      obtain ⟨h', he⟩ := List.getElem?_eq_some_iff.1 e
      refine (lf.Sorted_push _ (lf.table_within (List.mem_map_of_mem (List.getElem_mem h))) _).1 ?_
      simpa [stateTys, he, Nat.add_assoc] using hs (StateField.all.length + i) (by simpa [stateTys] using h')
  have h0 := (lf.Sorted_push _ (lf.within _ (by simp [ServiceIn.stateTys, StateField.ty])) _).1 (hf .data)
  have h1 := hf .now
  have h2 := hf .fresh
  have h3 := hf .nextId
  have h4 := hf .pending
  simp only [StateField.ty] at h0 h1 h2 h3 h4
  simp only [Sorted] at h1 h2 h3
  obtain ⟨ed, en, efr, enx, ep, ems⟩ := hv M
  exact htot M (by rw [ed]; exact h0) (by rw [ep]; exact h4)
    (machinesSorted_vars v.machines S.machines (b + StateField.all.length) ems hm) (by rw [en]; exact h1)
    (by rw [efr]; exact h2) (by rw [enx]; exact h3) hH hbH
end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {n b : Nat}

theorem stepInputs_terms {inp : SymInput L v lf n} (h : inp ∈ stepInputs v lf n b) :
    inp.terms = (List.range inp.tys.length).map (b + ·) := by
  rw [mem_stepInputs] at h
  rcases h with ((⟨i, -, rfl⟩ | ⟨k, -, j, -, rfl⟩) | ⟨i, -, rfl⟩) | (rfl | ⟨j, -, rfl⟩) <;> rfl

end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T}


/-- Where a step question's context holds and its variables are in their sorts, the step's state variables and its input
variables decode. -/
theorem questions_decode [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    {coded : StateCoded L lf} {inp : SymInput L v lf senv.nT}
    (hmem : inp ∈ stepInputs v lf senv.nT (stateWidth v)) {gs : List FaultTarget}
    {qs : List (Question L v lf senv.nT)} (hq : questions L P v senv chk coded inp = (gs, qs))
    {q : Question L v lf senv.nT} (hqm : q ∈ qs)
    (hM : ∀ n (h : n < q.ask.tys.length), VarSorted L lf.table q.ask.tys[n] (M.vars n))
    (hctx : ∀ a ∈ q.ask.context, Holds M a) :
    ∃ s x, (stepAsk L P v senv chk coded inp).S.decode (stepAsk L P v senv chk coded inp).kind.tab M L lf = some s ∧
      inp.decode M L chk.callerStructureFree = some x := by
  have htys := questions_tys hq q hqm
  rw [htys] at hM
  have hin := stepInputs_isStructureFree chk.callerStructureFree hmem
  have hst := sorted_append_left hM (stateTys_isStructureFree lf)
  have hip := sorted_append_right hM fun t ht => lf.isStructureFree_push (stepInputs_within hmem t ht) (hin t ht)
  have hip' : ∀ n (h : n < inp.tys.length), Sorted L T inp.tys[n] (M.vars ((stateTys v).length + n)) := fun n h =>
    (lf.Sorted_push _ (stepInputs_within hmem _ (List.getElem_mem h)) _).1 (hip n h)
  have K := stepAsk_means L P v senv chk coded inp (TermTable.Le.refl _)
  obtain ⟨wf, iwf, below, _, _, _, _, _, _, hcx, -, -, htot, -, hitot, -⟩ := K.contextMeans
  have hsub : ∀ c ∈ (stepAsk L P v senv chk coded inp).context, c ∈ q.ask.context := by
    rcases mem_questions hq hqm with rfl | ⟨j, g, f, -, rfl⟩
    · exact fun _ h => h
    · exact fun _ h => by rw [((stepAsk L P v senv chk coded inp).target_trees j).1]; exact List.mem_append_left _ h
  have hX : ∀ c ∈ (stepAsk L P v senv chk coded inp).kind.context,
      (stepAsk L P v senv chk coded inp).kind.tab.Holds M c := fun c hc => by
    have := hctx _ (hsub _ (List.mem_map_of_mem hc))
    unfold Holds at this
    exact (TermTable.holds_tree (K.valid c (by simp [hc])) M).1 this
  rw [hcx] at hX
  obtain ⟨s, hs⟩ := vars_decode 0 lf K.vars.2 htot (hX wf (by simp)) (hX below (by simp)) hst
  have hterms := stepInputs_terms hmem
  obtain ⟨x, hx⟩ := hitot M (by
    rw [hterms]; exact forall2_range_vars inp.tys _ hip') (hX iwf (by simp))
  exact ⟨s, x, hs, hx⟩
end


end Tazuna.Smt
