import Tazuna.Smt.Sorts

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)}

theorem decode_of_wf {t : Ty} {x : Term (L.sort t)} {c : Term .bool} (hc : atomsT L .wf T t x = some c) (hs : Sorted L T t (x.denote M))
    (h : Holds M c) : ∃ y, decodeV (T := T) L t (x.denote M) = some y :=
  Option.isSome_iff_exists.1 ((wf_iff t x c hc hs).1 h)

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

theorem forall2_vars : (tys : List Ty) → (ts : List (Σ s, Term s)) → (b : Nat) →
    ts.map (·.2.varNum?) = (List.range tys.length).map (fun i => some (b + i)) →
    (∀ n (h : n < tys.length), Sorted L T tys[n] (M.vars (b + n))) →
    Forall2 (fun t x => Sorted L T t (x.2.denote M)) tys ts
  | [], [], _, _, _ => trivial
  | [], _ :: _, _, he, _ => by simp at he
  | _ :: _, [], _, he, _ => by simp [List.range_succ_eq_map] at he
  | t :: tys, ⟨_, x⟩ :: ts, b, he, h => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map] at he
    obtain ⟨e0, he⟩ := List.cons.inj he
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0 e0
    refine ⟨by show Sorted L T t (x.denote M); rw [Term.varNum?_denote M e0]; exact h0, ?_⟩
    refine forall2_vars tys ts (b + 1) (by rw [he]; apply List.map_congr_left; intro i _; simp only [Function.comp]; congr 1; omega) fun n hn => ?_
    have := h (n + 1) (by simp; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 n] using this

theorem machinesSorted_vars {v : ServiceV T} : (ms : List (MachineV T v.data v.event)) → (k : Nat) →
    (∀ i (h : i < ms.length), Sorted L T ms[i].table (M.vars (k + i))) → MachinesSorted M L ms (machineVars ms k)
  | [], _, _ => trivial
  | m :: ms, k, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    refine ⟨by simpa [Term.denote] using h0, machinesSorted_vars ms (k + 1) fun i hi => ?_⟩
    have := h (i + 1) (by simp; omega)
    simp only [List.getElem_cons_succ] at this
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

theorem vars_decode (b : Nat) {v : ServiceV T} (lf : LayoutFacts v) {c : Term .bool} {cb : Term .bool}
    (hw : (SymState.vars (L := L) (v := v) b).wf L = some c) (hH : Holds M c)
    (hb : pendingBelowT L v (SymState.vars (L := L) (v := v) b).pending (SymState.vars (L := L) (v := v) b).nextId = .ok cb)
    (hbH : Holds M cb)
    (hs : ∀ n (h : n < (stateTys v).length), Sorted L (layoutTable v) (stateTys v)[n] (M.vars (b + n))) :
    ∃ s, (SymState.vars (L := L) (v := v) b).decode M L lf = some s := by
  have hf : ∀ f : StateField, Sorted L (layoutTable v) (f.ty v) (M.vars (b + f.index)) := fun f => by
    have e := StateField.getElem?_index (StateField.ty v) (v.machines.map (·.table)) f
    obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.1 e
    simpa [stateTys, he] using hs f.index (by simpa [stateTys] using h)
  have hm : ∀ i (h : i < v.machines.length), Sorted L T v.machines[i].table (M.vars (b + StateField.all.length + i)) :=
    fun i h => by
      have e := StateField.getElem?_rest (StateField.ty v) (v.machines.map (·.table)) i
      rw [List.getElem?_map, List.getElem?_eq_getElem h] at e
      obtain ⟨h', he⟩ := List.getElem?_eq_some_iff.1 e
      refine (Sorted_push (pendingDecl v) _ (lf.table_within (List.mem_map_of_mem (List.getElem_mem h))) _).1 ?_
      simpa [stateTys, he, Nat.add_assoc] using hs (StateField.all.length + i) (by simpa [stateTys] using h')
  have h0 := (Sorted_push (pendingDecl v) _ (lf.within _ (by simp [ServiceIn.stateTys, StateField.ty])) _).1 (hf .data)
  have h1 := hf .now
  have h2 := hf .fresh
  have h3 := hf .nextId
  have h4 := hf .pending
  simp only [StateField.ty] at h0 h1 h2 h3 h4
  simp only [Sorted] at h1 h2 h3
  exact Option.isSome_iff_exists.1 ((wf_decode hw (by simpa [SymState.vars, Term.denote] using h0)
    (by simpa [PendingSorted, SymState.vars, Term.denote] using h4)
    (machinesSorted_vars v.machines (b + StateField.all.length) hm) (by simpa [SymState.vars, Term.denote] using h1)
    (by simpa [SymState.vars, Term.denote] using h2) (by simpa [SymState.vars, Term.denote] using h3)
    fun _ hps _ hn => (pendingBelow_iff (decode_pending lf hps) hn hb).1 hbH).1 hH)

theorem SymInput.decode_total {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}
    (hc : v.caller.isStructureFree T = true) {inp : SymInput L v lf n} (hin : ∀ t ∈ inp.tys, t.isStructureFree T = true) {c : Term .bool}
    (hw : inp.wf L = some c) (hH : Holds M c) (hs : Forall2 (fun t x => Sorted L T t (x.2.denote M)) inp.tys inp.terms) :
    ∃ x, inp.decode M L hc = some x := by
  have response : ∀ {t : Ty} {to : Term .int} {value : Term (L.sort t)}, t.isStructureFree T = true → (atomsT L .wf T t value).map (andT (.le (.int 0) to)) = some c →
      Sorted L T .int (to.denote M) → Sorted L T t (value.denote M) → ∃ x : Input v, decodeResponse M L t to value = some x := by
    intro t to value ht hw hto hv
    obtain ⟨cv, hcv, rfl⟩ := map_some.1 hw
    rw [holds_andT] at hH
    obtain ⟨y, hy⟩ := decode_of_wf (T := T) hcv hv hH.2
    simp only [Sorted] at hto
    obtain ⟨k, hk⟩ := hto
    have h0 : 0 ≤ k := by simpa [Holds, Term.denote, hk, Val.toBool, Val.toInt] using hH.1
    exact Option.isSome_iff_exists.1 (by simp [decodeResponse, ht, natOf, hk, h0, hy])
  cases inp with
  | command i caller payload | query i caller payload =>
    obtain ⟨c1, hc1, hw⟩ := bind_some.1 hw
    obtain ⟨c2, hc2, rfl⟩ := map_some.1 hw
    rw [holds_andT] at hH
    obtain ⟨y1, h1⟩ := decode_of_wf (T := T) hc1 hs.1 hH.1
    obtain ⟨y2, h2⟩ := decode_of_wf (T := T) hc2 hs.2.1 hH.2
    simp only [List.get_eq_getElem] at h2
    exact Option.isSome_iff_exists.1 (by simp [SymInput.decode, h1, h2])
  | response k j to value => exact response (hin _ (by simp [SymInput.tys, SymInput.slots])) hw hs.1 hs.2.1
  | unmatched t to value => exact response (hin _ (by simp [SymInput.tys, SymInput.slots])) hw hs.1 hs.2.1
  | event i value =>
    obtain ⟨y, h⟩ := decode_of_wf (T := T) hw hs.1 hH
    simp only [List.get_eq_getElem] at h
    exact Option.isSome_iff_exists.1 (by simp [SymInput.decode, h])
  | clock advance =>
    cases hw
    have h1 := hs.1
    simp only [Sorted] at h1
    obtain ⟨k, hk⟩ := h1
    have h0 : 0 ≤ k := by simpa [Holds, Term.denote, hk, Val.toBool, Val.toInt] using hH
    exact Option.isSome_iff_exists.1 (by simp [SymInput.decode, natOf, hk, h0])
  | timer j key =>
    obtain ⟨y, h⟩ := decode_of_wf (T := T) hw hs.1 hH
    simp only [List.get_eq_getElem] at h
    exact Option.isSome_iff_exists.1 (by simp [SymInput.decode, h])

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {n b : Nat}

theorem stepInputs_terms {inp : SymInput L v lf n} (h : inp ∈ stepInputs v lf n b) :
    inp.terms.map (·.2.varNum?) = (List.range inp.tys.length).map fun i => some (b + i) := by
  rw [mem_stepInputs] at h
  rcases h with ((⟨i, -, rfl⟩ | ⟨k, -, j, -, rfl⟩) | ⟨i, -, rfl⟩) | (rfl | ⟨j, -, rfl⟩) <;> rfl


end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T}

theorem questions_decode {lf : LayoutFacts v} (senv : ServiceEnv L P v lf) {coded : StateCoded L v} {inp : SymInput L v
    lf senv.nT}
    (hmem : inp ∈ stepInputs v lf senv.nT (stateWidth v)) (hc : v.caller.isStructureFree T = true) {gs : List FaultTarget}
    {qs : List (Question L v lf senv.nT)} (hq : questions L P v senv coded inp = .ok (gs, qs))
    {q : Question L v lf senv.nT} (hqm : q ∈ qs)
    (hM : ∀ n (h : n < q.ask.tys.length), VarSorted L (layoutTable v) q.ask.tys[n] (M.vars n)) (hctx : ∀ a ∈ q.ask.context, Holds M a) :
    ∃ s x, (SymState.vars (L := L) (v := v) 0).decode M L lf = some s ∧ inp.decode M L hc = some x := by
  have htys := questions_tys L P v senv hq q hqm
  rw [htys] at hM
  have hin := stepInputs_isStructureFree hc hmem
  have hst := sorted_append_left hM (stateTys_isStructureFree lf)
  have hip := sorted_append_right hM fun t ht => Ty.isStructureFree_push _ t (stepInputs_within hmem t ht) (hin t ht)
  have hip' : ∀ n (h : n < inp.tys.length), Sorted L T inp.tys[n] (M.vars ((stateTys v).length + n)) := fun n h =>
    (Sorted_push (pendingDecl v) _ (stepInputs_within hmem _ (List.getElem_mem h)) _).1 (hip n h)
  simp only [questions] at hq
  obtain ⟨a, ha, hq⟩ := bind_ok.1 hq
  cases pure_ok.1 hq
  obtain ⟨iwf, shape, hiwf, -, hbase⟩ := (stepAsk_ok ha).context
  have hcx : q.ask.context = [(stateContext lf coded).wf, iwf, (stateContext lf coded).below, (stateContext lf coded).names, a.t.out.case, shape] ++
      asking [boundsT L (SymState.vars (L := L) (v := v) 0).data (SymState.vars (L := L) (v := v) 0).machines, inputT L inp] := by
    rcases List.mem_cons.1 hqm with rfl | hqm
    · exact hbase
    · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hqm; exact hbase
  rw [hcx] at hctx
  obtain ⟨s, hs⟩ := vars_decode 0 lf (stateContext_ok (lf := lf) coded).1 (hctx (stateContext lf coded).wf (by simp))
    (stateContext_ok (lf := lf) coded).2.1 (hctx (stateContext lf coded).below (by simp)) hst
  have hterms := stepInputs_terms hmem
  have hw := SymInput.decode_total hc hin hiwf (hctx iwf (by simp))
    (forall2_vars inp.tys inp.terms (stateTys v).length hterms hip')
  obtain ⟨x, hx⟩ := hw
  exact ⟨s, x, hs, hx⟩

end


end Tazuna.Smt
