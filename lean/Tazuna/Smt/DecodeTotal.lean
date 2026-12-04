import Tazuna.Smt.Sorts

/-! Decoding never fails on a model the solver may give: for every question family whose models `prove` reads
back (an input kind's step and bound questions, a commute target's; a response's is `resp_decode`), every model whose variables
hold values of their sorts and that satisfies the family's context decodes. The context asserts the well-formedness
of each value it reads (`SymState.wf`, `SymInput.wf`, `atomsT`, `ownAtoms`), and for values of the right sort
well-formedness is exactly decoding (`wf_iff`). So the CLI's "does not decode" lines are unreachable while the solver
answers as SMT-LIB says. -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {M : Model} {L : Layout}

theorem decode_of_wf {t : Ty} {x : Term (L.sort t)} {c : Term .bool} (hc : atomsT L .wf t x = some c) (hs : Sorted L t (x.denote M))
    (h : Holds M c) : ∃ y, decodeV L t (x.denote M) = some y :=
  Option.isSome_iff_exists.1 ((wf_iff t x c hc hs).1 h)

/-- A data type's variable holds a value of its sort as `Sorted` reads it: only an effect type's is read otherwise,
and an effect type is no data. -/
theorem sorted_of_varSorted {t : Ty} {w : Val} (ht : t.isData = true) (h : VarSorted L t w) : Sorted L t w := by
  unfold VarSorted at h
  split at h
  · simp [Ty.isData] at ht
  · exact h

theorem sorted_append_left {A B : List Ty} (hM : ∀ n (h : n < (A ++ B).length), VarSorted L (A ++ B)[n] (M.vars n))
    (hA : ∀ t ∈ A, t.isData = true) : ∀ n (h : n < A.length), Sorted L A[n] (M.vars (0 + n)) := by
  intro n h
  have hs := hM n (by simp; omega)
  rw [List.getElem_append_left h] at hs
  rw [Nat.zero_add]
  exact sorted_of_varSorted (hA _ (List.getElem_mem h)) hs

theorem sorted_append_right {A B : List Ty} (hM : ∀ n (h : n < (A ++ B).length), VarSorted L (A ++ B)[n] (M.vars n))
    (hB : ∀ t ∈ B, t.isData = true) : ∀ n (h : n < B.length), Sorted L B[n] (M.vars (A.length + n)) := by
  intro n h
  have hs := hM (A.length + n) (by simp; omega)
  rw [List.getElem_append_right (by omega)] at hs
  simp only [Nat.add_sub_cancel_left] at hs
  exact sorted_of_varSorted (hB _ (List.getElem_mem h)) hs

/-- Terms that are the constants from `v<b>` on, whose values have the types' sorts. -/
theorem forall2_vars : (tys : List Ty) → (ts : List (Σ s, Term s)) → (b : Nat) →
    ts.map (·.2.varNum?) = (List.range tys.length).map (fun i => some (b + i)) →
    (∀ n (h : n < tys.length), Sorted L tys[n] (M.vars (b + n))) →
    Forall2 (fun t x => Sorted L t (x.2.denote M)) tys ts
  | [], [], _, _, _ => trivial
  | [], _ :: _, _, he, _ => by simp at he
  | _ :: _, [], _, he, _ => by simp [List.range_succ_eq_map] at he
  | t :: tys, ⟨_, x⟩ :: ts, b, he, h => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_map] at he
    obtain ⟨e0, he⟩ := List.cons.inj he
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0 e0
    refine ⟨by show Sorted L t (x.denote M); rw [Term.varNum?_denote M e0]; exact h0, ?_⟩
    refine forall2_vars tys ts (b + 1) (by rw [he]; apply List.map_congr_left; intro i _; simp only [Function.comp]; congr 1; omega) fun n hn => ?_
    have := h (n + 1) (by simp; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 n] using this

theorem machinesSorted_vars {v : ServiceV} : (ms : List (MachineV v.records v.event)) → (k : Nat) →
    (∀ i (h : i < ms.length), Sorted L ms[i].table (M.vars (k + i))) → MachinesSorted M L ms (machineVars ms k)
  | [], _, _ => trivial
  | m :: ms, k, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    refine ⟨by simpa [Term.denote] using h0, machinesSorted_vars ms (k + 1) fun i hi => ?_⟩
    have := h (i + 1) (by simp; omega)
    simp only [List.getElem_cons_succ] at this
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- A state whose constants from `v<b>` on hold values of their sorts and satisfy the state's well-formedness and the
bound on its pending wire ids decodes. -/
theorem vars_decode (b : Nat) (T : List TypeDecl) {v : ServiceV} (shs : List (PendingShape v.event)) {c : Term .bool} {cb : Term .bool}
    (hw : (SymState.vars (L := L) (v := v) (shs := shs) b).wf L = some c) (hH : Holds M c)
    (hb : pendingBelowT L shs (SymState.vars (L := L) (v := v) (shs := shs) b).pending (SymState.vars (L := L) (v := v) (shs := shs) b).nextId = .ok cb)
    (hbH : Holds M cb)
    (hs : ∀ n (h : n < (stateTys v shs).length), Sorted L (stateTys v shs)[n] (M.vars (b + n))) :
    ∃ s, (SymState.vars (L := L) (v := v) (shs := shs) b).decode M L T = some s := by
  have hf : ∀ f : StateField, Sorted L (f.ty v shs) (M.vars (b + f.index)) := fun f => by
    have e := StateField.getElem?_index (StateField.ty v shs) (v.machines.map (·.table)) f
    obtain ⟨h, he⟩ := List.getElem?_eq_some_iff.1 e
    simpa [stateTys, he] using hs f.index (by simpa [stateTys] using h)
  have hm : ∀ i (h : i < v.machines.length), Sorted L v.machines[i].table (M.vars (b + StateField.all.length + i)) :=
    fun i h => by
      have e := StateField.getElem?_rest (StateField.ty v shs) (v.machines.map (·.table)) i
      rw [List.getElem?_map, List.getElem?_eq_getElem h] at e
      obtain ⟨h', he⟩ := List.getElem?_eq_some_iff.1 e
      simpa [stateTys, he, Nat.add_assoc] using hs (StateField.all.length + i) (by simpa [stateTys] using h')
  have h0 := hf .records
  have h1 := hf .now
  have h2 := hf .fresh
  have h3 := hf .nextId
  have h4 := hf .pending
  simp only [StateField.ty, Sorted] at h0 h1 h2 h3 h4
  exact Option.isSome_iff_exists.1 ((wf_decode (T := T) hw (by simpa [SymState.vars, Term.denote] using h0)
    (by simpa [PendingSorted, SymState.vars, Term.denote] using h4)
    (machinesSorted_vars v.machines (b + StateField.all.length) hm) (by simpa [SymState.vars, Term.denote] using h1)
    (by simpa [SymState.vars, Term.denote] using h2) (by simpa [SymState.vars, Term.denote] using h3)
    fun _ hps _ hn => (pendingBelow_iff (decode_pending shs hps) hn hb).1 hbH).1 hH)

/-- An input whose terms hold values of their types' sorts and satisfy the input's well-formedness decodes, where
its types are data. -/
theorem SymInput.decode_total {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat}
    (hc : v.caller.isData = true) {inp : SymInput L v shs n} (hin : ∀ t ∈ inp.tys, t.isData = true) {c : Term .bool}
    (hw : inp.wf L = some c) (hH : Holds M c) (hs : Forall2 (fun t x => Sorted L t (x.2.denote M)) inp.tys inp.terms) :
    ∃ x, inp.decode M L hc = some x := by
  have answer : ∀ {t : Ty} {to : Term .int} {value : Term (L.sort t)}, t.isData = true → (atomsT L .wf t value).map (andT (.le (.int 0) to)) = some c →
      Sorted L .int (to.denote M) → Sorted L t (value.denote M) → ∃ x : Input v, decodeAnswer M L t to value = some x := by
    intro t to value ht hw hto hv
    obtain ⟨cv, hcv, rfl⟩ := map_some.1 hw
    rw [holds_andT] at hH
    obtain ⟨y, hy⟩ := decode_of_wf hcv hv hH.2
    obtain ⟨k, hk⟩ := hto
    have h0 : 0 ≤ k := by simpa [Holds, Term.denote, hk, Val.toBool, Val.toInt] using hH.1
    exact Option.isSome_iff_exists.1 (by simp [decodeAnswer, ht, natOf, hk, h0, hy])
  cases inp with
  | command i caller input | query i caller input =>
    obtain ⟨c1, hc1, hw⟩ := bind_some.1 hw
    obtain ⟨c2, hc2, rfl⟩ := map_some.1 hw
    rw [holds_andT] at hH
    obtain ⟨y1, h1⟩ := decode_of_wf hc1 hs.1 hH.1
    obtain ⟨y2, h2⟩ := decode_of_wf hc2 hs.2.1 hH.2
    simp only [List.get_eq_getElem] at h2
    exact Option.isSome_iff_exists.1 (by simp [SymInput.decode, h1, h2])
  | answer k j to value => exact answer (hin _ (by simp [SymInput.tys, SymInput.slots])) hw hs.1 hs.2.1
  | unmatched t to value => exact answer (hin _ (by simp [SymInput.tys, SymInput.slots])) hw hs.1 hs.2.1
  | event i value =>
    obtain ⟨y, h⟩ := decode_of_wf hw hs.1 hH
    simp only [List.get_eq_getElem] at h
    exact Option.isSome_iff_exists.1 (by simp [SymInput.decode, h])
  | clock time tm =>
    cases tm with
    | none =>
      obtain ⟨k, hk⟩ := hs.1
      exact Option.isSome_iff_exists.1 (by simp [SymInput.decode, hk, intOf])
    | some p =>
      obtain ⟨j, key⟩ := p
      obtain ⟨k, hk⟩ := hs.1
      obtain ⟨y, h⟩ := decode_of_wf hw hs.2.1 hH
      simp only [List.get_eq_getElem] at h
      exact Option.isSome_iff_exists.1 (by simp [SymInput.decode, hk, intOf, h])

end

section
variable {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} {n b : Nat}

theorem stepInputs_terms {inp : SymInput L v shs n} (h : inp ∈ stepInputs v shs n b) :
    inp.terms.map (·.2.varNum?) = (List.range inp.tys.length).map fun i => some (b + i) := by
  simp only [stepInputs, clockInputs, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons] at h
  rcases h with ((⟨i, -, rfl⟩ | ⟨k, -, j, -, rfl⟩) | ⟨i, -, rfl⟩) | (rfl | ⟨j, -, rfl⟩) <;> rfl


end

section
variable {M : Model} {L : Layout} {T : List TypeDecl} {P : List AnySite} {v : ServiceV}

/-- An input kind's step and bound questions never yield a model that does not decode: a model of their context
whose variables hold values of their sorts decodes to a state and an input. -/
theorem questions_decode (senv : ServiceEnv L v (shapes v)) {coded : StateCoded L v} {inp : SymInput L v
    (shapes v) senv.nT}
    (hmem : inp ∈ stepInputs v (shapes v) senv.nT (stateWidth v)) (hc : v.caller.isData = true) {gs : List FaultTarget}
    {qs : List (Question L v (shapes v) senv.nT)} (hq : questions L T P v senv coded inp = .ok (gs, qs))
    {q : Question L v (shapes v) senv.nT} (hqm : q ∈ qs)
    (hM : ∀ n (h : n < q.ask.tys.length), VarSorted L q.ask.tys[n] (M.vars n)) (hctx : ∀ a ∈ q.ask.context, Holds M a) :
    ∃ s x, (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L T = some s ∧ inp.decode M L hc = some x := by
  have htys := questions_tys L T P v senv hq q hqm
  rw [htys] at hM
  have hin := stepInputs_data hc hmem
  have hst := sorted_append_left hM (stateTys_data v)
  have hip := sorted_append_right hM hin
  simp only [questions] at hq
  obtain ⟨a, ha, hq⟩ := bind_ok.1 hq
  cases pure_ok.1 hq
  obtain ⟨iwf, shape, hiwf, -, hbase⟩ := (stepAsk_ok ha).context
  have hcx : q.ask.context = [(stateContext coded).wf, iwf, (stateContext coded).below, (stateContext coded).names, a.t.out.case, shape] ++
      asking [boundsT L (SymState.vars (L := L) (v := v) (shs := shapes v) 0).records (SymState.vars (L := L) (v := v) (shs := shapes v) 0).machines, inputT L inp] := by
    rcases List.mem_cons.1 hqm with rfl | hqm
    · exact hbase
    · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hqm; exact hbase
  rw [hcx] at hctx
  obtain ⟨s, hs⟩ := vars_decode 0 T (shapes v) (stateContext_ok coded).1 (hctx (stateContext coded).wf (by simp))
    (stateContext_ok coded).2.1 (hctx (stateContext coded).below (by simp)) hst
  have hterms := stepInputs_terms hmem
  have hw := SymInput.decode_total hc hin hiwf (hctx iwf (by simp))
    (forall2_vars inp.tys inp.terms (stateTys v (shapes v)).length hterms hip)
  obtain ⟨x, hx⟩ := hw
  exact ⟨s, x, hs, hx⟩

end

section
variable {M : Model} {L : Layout} {T : List TypeDecl} {P : List AnySite} {v : ServiceV}

theorem sortedVs_getElem? : {ts : List Ty} → {ws : List Val} → SortedVs L ts ws → {j : Nat} → {t : Ty} →
    ts[j]? = some t → ∃ w, ws[j]? = some w ∧ Sorted L t w
  | [], [], _, _, _, h => by cases h
  | _ :: _, _ :: _, ⟨hs, _⟩, 0, _, h => by cases h; exact ⟨_, rfl, hs⟩
  | _ :: _, _ :: _, ⟨_, hs⟩, j + 1, _, h => sortedVs_getElem? hs (j := j) (by simpa using h)
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => h.elim

theorem readData_some {t : Ty} {z : Val} (ht : t.isData = true) {y : t.den} (h : decodeV L t z = some y) :
    ∃ x, readData L t z = some x := ⟨Ty.down t ht y, by simp [readData, ht, h]⟩

theorem isDatas_mem : {ts : List Ty} → Ty.isDatas ts = true → ∀ t ∈ ts, t.isData = true
  | [], _, _, h => by cases h
  | _ :: _, h, _, hm => by
    simp only [Ty.isDatas, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hm with rfl | hm
    · exact h.1
    · exact isDatas_mem h.2 _ hm


/-- A model's effect of a kind the program builds, of its sort, at the kind's variant, with well-formed fields,
decodes. -/
theorem decodeOwn_total (hL : SortedLayout L) {d n : Nat} (hE : L.find? (.dsl .effect [v.event]) = some (d, n))
    {k : OwnPlace L v.event} {i : Nat} (hz : EffectSorted L v.event (M.vars i))
    (ht : Holds M (.is d (L.ownCtor v.event k) (.var i))) {c : Term .bool} (hw : ownAtoms L v.event d .wf k (.var i) = some c)
    (hH : Holds M c) (hf : ownFound P L v.event k = true) : ∃ x, decodeOwn L P v k (M.vars i) = some x := by
  obtain ⟨d', n', kc, vals, hE', hzv, hfs⟩ := hz
  rw [hE] at hE'
  cases hE'
  have hkc : kc = L.ownCtor v.event k := by simpa [Holds, Term.denote, hzv, Val.toBool] using ht
  subst hkc
  have hfsk : (L.effectFields v.event)[L.ownCtor v.event k]? = some (L.ownsOf v.event)[k].fields := by
    simp [Layout.effectFields, Layout.ownCtor]
  have hsv : SortedVs L (L.ownsOf v.event)[k].fields vals := by
    rcases hfs with ⟨fs, hfs', hs⟩ | ⟨he, -, -⟩
    · rw [hfsk] at hfs'; cases hfs'; exact hs
    · rw [he] at hfsk; cases hfsk
  have hdata : (Ty.tuple (L.ownsOf v.event)[k].fields).isData = true :=
    (hL.owns _ (List.mem_filter.1 (List.getElem_mem k.isLt)).1).2
  unfold ownAtoms at hw
  obtain ⟨cs, hcs, rfl⟩ := map_some.1 hw
  rw [holds_allT] at hH
  have hF := mapM_forall2 hcs
  have hdec : ∀ (j : Nat) (t : Ty), (L.ownsOf v.event)[k].fields[j]? = some t → ∃ z, vals[j]? = some z ∧ ∃ x, readData L t z = some x := by
    intro j t hj
    obtain ⟨cj, hcj, hwj⟩ := forall2_getElem? hF (i := j) (a := (t, j)) (by simp [List.getElem?_zipIdx]; simpa using hj)
    obtain ⟨z, hzj, hs⟩ := sortedVs_getElem? hsv hj
    have hden : (Term.sel (s := L.sort t) d (L.ownCtor v.event k) j (.var i)).denote M = z := by
      simp [Term.denote, hzv, hzj]
    obtain ⟨y, hy⟩ := decode_of_wf (M := M) hwj (hden ▸ hs) (hH cj (List.mem_of_getElem? hcj))
    have htd : t.isData = true := by
      exact isDatas_mem (by simpa [Ty.isData] using hdata) t (List.mem_of_getElem? hj)
    exact ⟨z, hzj, readData_some htd (hden ▸ hy)⟩
  unfold ownFound at hf
  unfold decodeOwn
  rw [hzv]
  simp only [ne_eq, not_true_eq_false, ite_false]
  generalize (L.ownsOf v.event)[k] = key at hf hdec hsv
  cases key with
  | command e name c j rj a =>
    obtain ⟨⟨Γ, site⟩, hs⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨-, -, rfl⟩ := siteFor_spec hs
    match vals, hsv with
    | [vi, va], _ =>
      obtain ⟨_, h1, x1, hx1⟩ := hdec 0 j rfl
      obtain ⟨_, h2, x2, hx2⟩ := hdec 1 (.tuple a.Γ) rfl
      cases h1; cases h2
      simp only [OwnKey.answerFn, OwnKey.answer] at hs
      exact ⟨_, by simp [hs, hx1, hx2]; rfl⟩
  | query e name c j o a =>
    obtain ⟨⟨Γ, site⟩, hs⟩ := Option.isSome_iff_exists.1 hf
    obtain ⟨-, -, rfl⟩ := siteFor_spec hs
    match vals, hsv with
    | [vi, va], _ =>
      obtain ⟨_, h1, x1, hx1⟩ := hdec 0 j rfl
      obtain ⟨_, h2, x2, hx2⟩ := hdec 1 (.tuple a.Γ) rfl
      cases h1; cases h2
      simp only [OwnKey.answerFn, OwnKey.answer] at hs
      exact ⟨_, by simp [hs, hx1, hx2]; rfl⟩


/-- A commute target's questions never yield a model that does not decode: a model of their context whose variables
hold values of their sorts decodes to a state and two own effects. -/
theorem commute_decode (hL : SortedLayout L) (senv : ServiceEnv L v (shapes v)) {coded : StateCoded L v}
    {k1 k2 : OwnPlace L v.event}
    {bq tq : TypedScript} (hq : commuteQuestions L T P v senv coded k1 k2 = .ok (bq, tq)) {q : TypedScript} (hqm : q = bq ∨ q = tq)
    (hM : ∀ n (h : n < q.tys.length), VarSorted L q.tys[n] (M.vars n)) (hctx : ∀ a ∈ q.context, Holds M a) :
    ∃ s e1 e2, (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L T = some s ∧
      decodeOwn L P v k1 (M.vars (commuteVar v)) = some e1 ∧ decodeOwn L P v k2 (M.vars (commuteVar v + 1)) = some e2 := by
  obtain ⟨o, -, hq⟩ := bind_ok.1 hq
  obtain ⟨w1, hw1, hq⟩ := bind_ok.1 hq
  obtain ⟨w2, hw2, hq⟩ := bind_ok.1 hq
  obtain ⟨n1, -, hq⟩ := bind_ok.1 hq
  obtain ⟨n2, -, hq⟩ := bind_ok.1 hq
  obtain ⟨np, -, hq⟩ := bind_ok.1 hq
  obtain ⟨vars, -, hq⟩ := bind_ok.1 hq
  obtain ⟨dts, -, hq⟩ := bind_ok.1 hq
  cases pure_ok.1 hq
  have htys : q.tys = commuteQTys v o.w := by rcases hqm with rfl | rfl <;> rfl
  have hcx : q.context = [(stateContext coded).wf, (stateContext coded).below, (stateContext coded).names] ++ [Term.is senv.dE (L.ownCtor v.event k1) (.var (commuteVar v)),
      .is senv.dE (L.ownCtor v.event k2) (.var (commuteVar v + 1))] ++ [w1, w2, n1, n2, np] ++
      (if ownFound P L v.event k1 && ownFound P L v.event k2 then [] else [Term.bool false]) ++
      asking [boundsT L (SymState.vars (L := L) (v := v) (shs := shapes v) 0).records (SymState.vars (L := L) (v := v) (shs := shapes v) 0).machines] := by
    rcases hqm with rfl | rfl <;> rfl
  rw [hcx] at hctx
  rw [htys] at hM
  replace hM : ∀ n (h : n < (commuteTys v).length), VarSorted L (commuteTys v)[n] (M.vars n) := fun n h => by
    have hn : n < (commuteTys v ++ List.replicate (o.w + 6 - (commuteVar v + 2)) Ty.int).length := by
      simp only [List.length_append]; omega
    have : VarSorted L (commuteTys v ++ List.replicate (o.w + 6 - (commuteVar v + 2)) Ty.int)[n] (M.vars n) := hM n hn
    rwa [List.getElem_append_left h] at this
  have hfound : ownFound P L v.event k1 = true ∧ ownFound P L v.event k2 = true := by
    have hfalse : ¬ Holds M (.bool false) := by simp [Holds, Term.denote, Val.toBool]
    cases h1 : ownFound P L v.event k1 <;> cases h2 : ownFound P L v.event k2 <;>
      first | exact ⟨rfl, rfl⟩ | exact (hfalse (hctx (.bool false)
        (List.mem_append_left _ (List.mem_append_right _ (by simp [h1, h2]))))).elim
  have hst := sorted_append_left hM (stateTys_data v)
  obtain ⟨s, hs⟩ := vars_decode 0 T (shapes v) (stateContext_ok coded).1 (hctx (stateContext coded).wf (by simp))
    (stateContext_ok coded).2.1 (hctx (stateContext coded).below (by simp)) hst
  have heff : ∀ j (hj : j < 2), EffectSorted L v.event (M.vars (commuteVar v + j)) := by
    intro j hj
    have := hM (commuteVar v + j) (by simp [commuteTys, commuteVar, stateWidth]; omega)
    simp only [commuteTys, commuteVar, stateWidth] at this ⊢
    rw [List.getElem_append_right (by omega)] at this
    have e : (stateTys v (shapes v)).length + j - (stateTys v (shapes v)).length = j := by omega
    simp only [e] at this
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
    · obtain rfl : j = 0 := by omega
      simpa [VarSorted] using this
    · simpa [VarSorted] using this
  obtain ⟨e1, he1⟩ := decodeOwn_total hL senv.hE (by simpa using heff 0 (by omega)) (hctx _ (by simp))
    (need_ok.1 hw1) (hctx w1 (by simp)) hfound.1
  obtain ⟨e2, he2⟩ := decodeOwn_total hL senv.hE (heff 1 (by omega)) (hctx _ (by simp))
    (need_ok.1 hw2) (hctx w2 (by simp)) hfound.2
  exact ⟨s, e1, e2, hs, he1, he2⟩

end


end Tazuna.Smt
