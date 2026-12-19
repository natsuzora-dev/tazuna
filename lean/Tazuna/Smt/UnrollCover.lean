import Tazuna.Smt.UnrollDecode

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

section
variable {v : ServiceV T} {lf : LayoutFacts v}

/-- Whether the kind is the input's: the same command, query or subscription, a clock line, or a response at a shape
whose responses have the response's type. -/
def SymInput.isOf {L : Layout} {n : Nat} (x : Input v) : SymInput L v lf n → Bool
  | .command i _ _ => match x with | .command i' _ _ => i == i' | _ => false
  | .query i _ _ => match x with | .query i' _ _ => i == i' | _ => false
  | .response k _ _ _ => match x with | .response _ ⟨t, _⟩ => (Ty.same (responseTy lf.shapes[k].result lf.shapes[k].rejection) t).isSome | _ => false
  | .event i _ => match x with | .event i' _ => i == i' | _ => false
  | .clock _ => match x with | .clock _ => true | _ => false
  | .timer j _ => match x with | .timer t => j == t.machine | _ => false

theorem SymInput.isOf_of_kind {L : Layout} {n : Nat} {x : Input v} {inp : SymInput L v lf n}
    (h : x.kind = inp.kind) (ha : inp.kind ≠ .response) : inp.isOf x = true := by
  cases inp with
  | response => simp [SymInput.kind] at ha
  | clock _ =>
    cases x with
    | clock _ => rfl
    | _ => simp [Input.kind, SymInput.kind] at h
  | timer j _ =>
    cases x with
    | timer t => simp_all [SymInput.isOf, Input.kind, SymInput.kind]
    | _ => simp [Input.kind, SymInput.kind] at h
  | _ =>
    cases x with
    | clock _ | timer _ => simp [Input.kind, SymInput.kind] at h
    | _ => simp_all [SymInput.isOf, Input.kind, SymInput.kind]

variable (L : Layout) {P : List (AnySite T)}

def unrollVals (hc : v.caller.isStructureFree T = true) : Input v → Option (List Val)
  | .query i caller payload => (embedV (T := T) L v.caller (Ty.up _ hc caller)).bind fun c =>
    (embedV (T := T) L _ (Ty.up _ (v.queries.get i).payload_isStructureFree payload)).map fun x => [c, x]
  | x => inputVals L hc x

noncomputable def someVal (T : TypeTable) (t : Ty) : Val :=
  open Classical in if h : ∃ w, Sorted L T t w then intoSort L T t h.choose else .bool false

/-- The values a kind's constants take in the model of a run whose step takes the input `x`: the input's where the
kind is the input's and they fit; for another response kind, the response's wire id and some value; else some value of each sort. -/
noncomputable def kindVals (hc : v.caller.isStructureFree T = true) {n : Nat} (x : Input v) (inp : SymInput L v lf n) :
    List Val :=
  match inp.isOf x, unrollVals L hc x with
  | true, some vs => vs
  | _, _ =>
    match inp, x with
    | .response .., .response to _ => .int (Int.ofNat to) :: (inp.tys.drop 1).map (someVal L T)
    | _, _ => inp.tys.map (someVal L T)

end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v}

/-- Where a response's slot holds the request it names, of the shape `k`, the state has that request, of the shape's
response type. -/
theorem hit_find (s : State v) {to : Nat} {w : Val} (hpend : PendingRel L lf w s.pending) (senv : StepEnv L lf)
    (k : Fin lf.shapes.length) (j : Fin senv.nT)
    (hhit : pendingHit M (L.dtOf (pendingTable T)) senv.dtT senv.dP k j w (.int (Int.ofNat to)) = true) :
    ∃ p, s.pending.find? (·.id == to) = some p ∧ p.request.result = lf.shapes[k].result ∧
      p.request.rejection = lf.shapes[k].rejection := by
  obtain ⟨tbl, htbl, hlist⟩ := hpend
  obtain ⟨d, n, dt, sv, hc, hl, rfl, hl2, ys, hperm, hh⟩ := (RelWith_table L).1 htbl
  have hco := collD_coll senv.hT
  rw [pendingTable] at hco
  rw [hco] at hc
  cases hc
  rw [← collD_dtOf senv.hT] at hhit
  have hj : (j : Nat) < sv.length := by rw [hl]; exact j.2
  have h2 := hl2 _ (List.getElem_mem hj)
  rcases hsv : sv[(j : Nat)] with ⟨b, vs⟩
  rw [hsv] at h2
  obtain ⟨zk, zv, rfl⟩ : ∃ zk zv, vs = [zk, zv] := by
    match vs, h2 with
    | [a, c], _ => exact ⟨a, c, rfl⟩
  simp only [pendingHit, pendingSlotV, sel_slotsVal _ _ hj, hsv] at hhit
  rw [M.sel_self (by simp), M.sel_self (by simp), M.sel_self (by simp)] at hhit
  simp only [List.getElem_cons_zero, List.getElem_cons_succ, Bool.and_eq_true] at hhit
  obtain ⟨hb, hzk, hzis⟩ := hhit
  have hb' : b = true := by simpa [Val.toBool] using hb
  subst hb'
  obtain ⟨y, hy, zk', zv', hxs, hzk', hzv'⟩ := forall2_mem_right hh [zk, zv] (by
    simp only [occupied, List.mem_filterMap]; exact ⟨_, hsv ▸ List.getElem_mem hj, rfl⟩)
  simp only [List.cons.injEq, and_true] at hxs
  obtain ⟨rfl, rfl⟩ := hxs
  have hkey : (y.1 : Nat) = to := by
    replace hzk' := (RelWith_dsl L).1 hzk'
    change zk = Val.int (Int.ofNat y.1) at hzk'
    rw [hzk'] at hzk
    exact Int.ofNat.inj (Val.int.inj (Val.eq_of_beq _ _ hzk))
  obtain ⟨d', n', hf', hra⟩ := (lf.relV_entry _ _).1 hzv'
  have hde := find_det hf' senv.hPE
  subst d'
  obtain ⟨j', sh', fx, vals, hj', hzv'', -, hpo⟩ := relAlts_pending (L := L) to lf.shapes 0 (lf.entry y.2) zv hra
  have hjk : j' = k := by
    rw [hzv''] at hzis
    simp only [Val.is, Nat.zero_add, Bool.and_eq_true, beq_iff_eq] at hzis
    omega
  subst j'
  rw [List.getElem?_eq_getElem k.2] at hj'
  cases hj'
  refine ⟨lf.shapes[k].pending to fx, ?_, rfl, rfl⟩
  rw [find?_perm_ids hlist (pendingList_nodup _ tbl)]
  change _ = some (lf.shapes[(k : Nat)].pending to fx)
  rw [← hpo, ← hkey]
  exact find_pending lf tbl.1 tbl.2 y (hperm.mem_iff.1 hy)

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} {n : Nat}

theorem placeKinds_split : (ks : List (Nat × (Nat → SymInput L v lf n))) → (b : Nat) →
    (∀ p ∈ ks, ∀ c, (p.2 c).tys.length = p.1 ∧ (p.2 c).terms = (List.range p.1).map (c + ·)) →
    ∀ x ∈ (placeKinds ks b).1, ∃ pre post c, (placeKinds ks b).1 = pre ++ x :: post ∧
      c = b + (pre.flatMap SymInput.tys).length ∧ (∃ p ∈ ks, x = p.2 c)
  | [], b, _ => fun _ h => by cases h
  | (w, f) :: ks, b, hk => by
    have hf := hk (w, f) (by simp) b
    have ih := placeKinds_split ks (b + w) fun p hp => hk p (by simp [hp])
    intro x hm
    simp only [placeKinds, List.mem_cons] at hm ⊢
    rcases hm with rfl | hm
    · exact ⟨[], _, b, rfl, by simp, (w, f), by simp, rfl⟩
    · obtain ⟨pre, post, c, he, hc, p, hp, rfl⟩ := ih x hm
      refine ⟨f b :: pre, post, c, by rw [he]; rfl, ?_, p, by simp [hp], rfl⟩
      simp only [List.flatMap_cons, List.length_append, hf.1, hc]
      omega

theorem placeKinds_mem : (ks : List (Nat × (Nat → SymInput L v lf n))) → (b : Nat) →
    ∀ p ∈ ks, ∃ c, p.2 c ∈ (placeKinds ks b).1
  | [], _ => fun _ h => by cases h
  | (w, f) :: ks, b => by
    intro p hp
    simp only [placeKinds, List.mem_cons] at hp ⊢
    rcases hp with rfl | hp
    · exact ⟨b, .inl rfl⟩
    · obtain ⟨c, hc⟩ := placeKinds_mem ks (b + w) p hp
      exact ⟨c, .inr hc⟩

end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v}

theorem response_found [Runnable v] {s : State v} {to : Nat} {t : Ty} {value : t.den0 T}
    (hno : (step v s (.response to ⟨t, value⟩)).outcome ≠ .halted (.notEnabled .unmatched)) :
    ∃ p, s.pending.find? (·.id == to) = some p ∧ t = responseTy p.request.result p.request.rejection := by
  refine Classical.byContradiction fun hn => hno ?_
  rw [Step.step_unmatched fun p hf => ?_]
  cases hsame : Ty.same t (responseTy p.request.result p.request.rejection) with
  | none => rfl
  | some e => exact absurd ⟨p, hf, e.down⟩ hn

theorem pick_of_eq {b : Nat} {m n : Nat} (h : M.vars b = .int (n : Int)) (hb : M.vars b = .int (m : Int)) : m = n :=
  Int.ofNat.inj (Val.int.inj (hb.symm.trans h))

variable (hc : v.caller.isStructureFree T = true)

theorem kindVals_of {n : Nat} {x : Input v} {inp : SymInput L v lf n} {vs : List Val} (hi : inp.isOf x = true)
    (hv : unrollVals L hc x = some vs) : kindVals L hc x inp = vs := by
  simp [kindVals, hi, hv]

theorem kindVals_response {n : Nat} {k : Fin lf.shapes.length} {j : Fin n} {toT valT : Nat} {to : Nat} {w : WireVal T}
    (hv : (unrollVals L hc (.response to w)).isSome = true) :
    (kindVals L hc (.response to w) (.response k j toT valT))[0]? = some (.int (Int.ofNat to)) := by
  obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.1 hv
  obtain ⟨t, value⟩ := w
  cases hi : (SymInput.response (v := v) (lf := lf) k j toT valT).isOf (.response to ⟨t, value⟩)
  · rw [kindVals, hi]
    rfl
  · rw [kindVals_of hc hi hvs]
    simp only [unrollVals, inputVals] at hvs
    split at hvs
    · obtain ⟨w, -, rfl⟩ := map_some.1 hvs; rfl
    · cases hvs


end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v}
  (hc : v.caller.isStructureFree T = true) (senv : ServiceEnv L P v lf)

/-- A kind the selector picks, in the case its step asks about, is the kind of the input `x` whose pick the selector
holds, where the step takes `x` and the kind's constants take `x`'s values. -/
theorem isOf_of_picks [Runnable v] {ans : Bool} {p : Nat × (Nat → SymInput L v lf senv.nT)}
    (hp : p ∈ unrollKinds (L := L) v lf senv.nT ans) (c : Nat) {s : State v} {w : Val} (hpend : PendingRel L lf w s.pending)
    {x : Input v} (hno : (step v s x).outcome ≠ .halted (.notEnabled .unmatched))
    (hv : (unrollVals L hc x).isSome = true)
    (hvars : ∀ q (h : q < (kindVals L hc x (p.2 c)).length), M.vars (c + q) = (kindVals L hc x (p.2 c))[q])
    (he : (p.2 c).kind = x.kind) (hhit : (p.2 c).hits senv.toStepEnv M w = true) : (p.2 c).isOf x = true := by
  replace hp := mem_unrollKinds hp
  rcases hp with (((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | hp) | ⟨i, -, rfl⟩) | hp
  · exact SymInput.isOf_of_kind he.symm (by simp [SymInput.kind])
  · exact SymInput.isOf_of_kind he.symm (by simp [SymInput.kind])
  · split at hp
    · simp only [List.mem_flatMap, List.mem_map] at hp
      obtain ⟨k, -, j, -, rfl⟩ := hp
      cases x with
      | response to w' =>
        obtain ⟨ty, value⟩ := w'
        have hk0 := kindVals_response (k := k) (j := j) (toT := c) (valT := c + 1) hc hv
        have h0 := hvars 0 (List.getElem?_eq_some_iff.1 hk0).1
        rw [(List.getElem?_eq_some_iff.1 hk0).2, Nat.add_zero] at h0
        simp only [SymInput.hits, h0] at hhit
        obtain ⟨p', hf, hout, hrej⟩ := hit_find s hpend senv.toStepEnv k j hhit
        obtain ⟨p'', hf', hty⟩ := response_found hno
        rw [hf] at hf'
        cases hf'
        simp only [SymInput.isOf]
        rw [hty, hout, hrej]
        exact Ty_same_self _
      | _ => simp [Input.kind, SymInput.kind] at he
    · cases hp
  · exact SymInput.isOf_of_kind he.symm (by simp [SymInput.kind])
  · rcases hp with rfl | ⟨j, -, rfl⟩ <;> exact SymInput.isOf_of_kind he.symm (by simp [SymInput.kind])

end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} (hc : v.caller.isStructureFree T = true)

theorem decode_of_isOf {n : Nat} {ans : Bool} {p : Nat × (Nat → SymInput L v lf n)}
    (hp : p ∈ unrollKinds (L := L) v lf n ans) (c : Nat) {x : Input v} {vs : List Val}
    (hv : unrollVals L hc x = some vs)
    (hvars : ∀ q (h : q < (kindVals L hc x (p.2 c)).length), M.vars (c + q) = (kindVals L hc x (p.2 c))[q])
    (hi : (p.2 c).isOf x = true) : (p.2 c).decode M L hc = some x := by
  rw [kindVals_of hc hi hv] at hvars
  replace hp := mem_unrollKinds hp
  rcases hp with (((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | hp) | ⟨i, -, rfl⟩) | hp
  · cases x with
    | command i' caller payload =>
      simp only [SymInput.isOf, beq_iff_eq] at hi
      subst hi
      obtain ⟨wc, hwc, h⟩ := bind_some.1 hv
      obtain ⟨wa, hwa, rfl⟩ := map_some.1 h
      have h0 := hvars 0 (by simp)
      have h1 := hvars 1 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1
      simp [SymInput.decode, h0, h1, decode_embed _ _ _ hwc, Ty.down_up]
      exact ⟨_, decode_embed _ _ _ hwa, Ty.down_up _ _ _⟩
    | _ => simp [SymInput.isOf] at hi
  · cases x with
    | query i' caller payload =>
      simp only [SymInput.isOf, beq_iff_eq] at hi
      subst hi
      obtain ⟨wc, hwc, h⟩ := bind_some.1 hv
      obtain ⟨wa, hwa, rfl⟩ := map_some.1 h
      have h0 := hvars 0 (by simp)
      have h1 := hvars 1 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1
      simp [SymInput.decode, h0, h1, decode_embed _ _ _ hwc, Ty.down_up]
      exact ⟨_, decode_embed _ _ _ hwa, Ty.down_up _ _ _⟩
    | _ => simp [SymInput.isOf] at hi
  · split at hp
    · simp only [List.mem_flatMap, List.mem_map] at hp
      obtain ⟨k, -, j, -, rfl⟩ := hp
      cases x with
      | response to w =>
        obtain ⟨t, value⟩ := w
        simp only [SymInput.isOf] at hi
        have heq := eq_of_same hi
        subst heq
        simp only [unrollVals, inputVals] at hv
        split at hv
        · rename_i htd
          obtain ⟨w, hw, rfl⟩ := map_some.1 hv
          have h0 := hvars 0 (by simp)
          have h1 := hvars 1 (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1
          simp [SymInput.decode, decodeResponse, h0, h1, natOf]
          exact ⟨htd, _, decode_embed _ _ _ hw, Ty.down_up _ _ _⟩
        · cases hv
      | _ => simp [SymInput.isOf] at hi
    · cases hp
  · cases x with
    | event i' value =>
      simp only [SymInput.isOf, beq_iff_eq] at hi
      subst hi
      obtain ⟨w, hw, rfl⟩ := map_some.1 hv
      have h0 := hvars 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at h0
      simp [SymInput.decode, h0]
      exact ⟨_, decode_embed _ _ _ hw, Ty.down_up _ _ _⟩
    | _ => simp [SymInput.isOf] at hi
  · rcases hp with rfl | ⟨j, -, rfl⟩
    · cases x with
      | clock advance =>
        cases hv
        have h0 := hvars 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at h0
        simp [SymInput.decode, h0, natOf]
      | _ => simp [SymInput.isOf] at hi
    · cases x with
      | timer t =>
        simp only [SymInput.isOf, beq_iff_eq] at hi
        subst hi
        simp only [unrollVals, inputVals] at hv
        obtain ⟨w, hw, rfl⟩ := map_some.1 hv
        have h0 := hvars 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.add_zero] at h0
        simp [SymInput.decode, h0]
        exact ⟨_, decode_embed _ _ _ hw, by erw [Ty.down_up]⟩
      | _ => simp [SymInput.isOf] at hi

end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} (hc : v.caller.isStructureFree T = true)

end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} (hc : v.caller.isStructureFree T = true)

end

section
variable {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} (hc : v.caller.isStructureFree T = true)

def SortedIf (L : Layout) (T : TypeTable) (t : Ty) (w : Val) : Prop :=
  (∃ w', Sorted L T t w') → Sorted L T t w ∧ InTypeSort (T := T) L t w

theorem someVal_sorted (t : Ty) : SortedIf L T t (someVal L T t) := fun h => by
  simp only [someVal, h, dite_true]; exact ⟨intoSort_sorted t _ h.choose_spec, intoSort_inTypeSort t _⟩

theorem someVals_sorted : (ts : List Ty) → Forall2 (SortedIf L T) ts (ts.map (someVal L T))
  | [] => trivial
  | t :: ts => ⟨someVal_sorted t, someVals_sorted ts⟩

theorem kindVals_sorted {n : Nat} {ans : Bool} {p : Nat × (Nat → SymInput L v lf n)}
    (hp : p ∈ unrollKinds (L := L) v lf n ans) (c : Nat) (x : Input v) :
    Forall2 (SortedIf L T) (p.2 c).tys (kindVals L hc x (p.2 c)) := by
  unfold kindVals
  split
  · rename_i vs hi hv
    replace hp := mem_unrollKinds hp
    rcases hp with (((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | hp) | ⟨i, -, rfl⟩) | hp
    · cases x with
      | command i' caller payload =>
        simp only [SymInput.isOf, beq_iff_eq] at hi
        subst hi
        obtain ⟨wc, hwc, h⟩ := bind_some.1 hv
        obtain ⟨wa, hwa, rfl⟩ := map_some.1 h
        exact ⟨fun _ => ⟨sorted_of_embed hwc, embedV_inTypeSort hwc⟩, fun _ => ⟨sorted_of_embed hwa, embedV_inTypeSort hwa⟩, trivial⟩
      | _ => simp [SymInput.isOf] at hi
    · cases x with
      | query i' caller payload =>
        simp only [SymInput.isOf, beq_iff_eq] at hi
        subst hi
        obtain ⟨wc, hwc, h⟩ := bind_some.1 hv
        obtain ⟨wa, hwa, rfl⟩ := map_some.1 h
        exact ⟨fun _ => ⟨sorted_of_embed hwc, embedV_inTypeSort hwc⟩, fun _ => ⟨sorted_of_embed hwa, embedV_inTypeSort hwa⟩, trivial⟩
      | _ => simp [SymInput.isOf] at hi
    · split at hp
      · simp only [List.mem_flatMap, List.mem_map] at hp
        obtain ⟨k, -, j, -, rfl⟩ := hp
        cases x with
        | response to w =>
          obtain ⟨t, value⟩ := w
          simp only [SymInput.isOf] at hi
          have heq := eq_of_same hi
          subst heq
          simp only [unrollVals, inputVals] at hv
          split at hv
          · obtain ⟨w, hw, rfl⟩ := map_some.1 hv
            exact ⟨fun _ => ⟨Sorted_int _, inTypeSort_int (Sorted_int _)⟩, fun _ => ⟨sorted_of_embed hw, embedV_inTypeSort hw⟩, trivial⟩
          · cases hv
        | _ => simp [SymInput.isOf] at hi
      · cases hp
    · cases x with
      | event i' value =>
        simp only [SymInput.isOf, beq_iff_eq] at hi
        subst hi
        obtain ⟨w, hw, rfl⟩ := map_some.1 hv
        exact ⟨fun _ => ⟨sorted_of_embed hw, embedV_inTypeSort hw⟩, trivial⟩
      | _ => simp [SymInput.isOf] at hi
    · rcases hp with rfl | ⟨j, -, rfl⟩
      · cases x with
        | clock advance => cases hv; exact ⟨fun _ => ⟨Sorted_int _, inTypeSort_int (Sorted_int _)⟩, trivial⟩
        | _ => simp [SymInput.isOf] at hi
      · cases x with
        | timer t =>
          simp only [SymInput.isOf, beq_iff_eq] at hi
          subst hi
          simp only [unrollVals, inputVals] at hv
          obtain ⟨w, hw, rfl⟩ := map_some.1 hv
          exact ⟨fun _ => ⟨sorted_of_embed hw, embedV_inTypeSort hw⟩, trivial⟩
        | _ => simp [SymInput.isOf] at hi
  · generalize p.2 c = inp
    cases inp <;> cases x <;> first
      | exact someVals_sorted _
      | exact ⟨fun _ => ⟨Sorted_int _, inTypeSort_int (Sorted_int _)⟩, someVals_sorted _⟩


end

section
variable {M : SolverModel} {L : Layout} {P : List (AnySite T)} {v : ServiceV T} {lf : LayoutFacts v} (hc : v.caller.isStructureFree T = true)

end

section
variable (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (lf : LayoutFacts v) (hc : v.caller.isStructureFree T = true)

noncomputable def stepVals (n i b : Nat) (x : Input v) : List Val :=
  .int (x.kind.pick : Int) :: (placeKinds (unrollKinds (L := L) v lf n (i != 0)) (b + 1)).1.flatMap (kindVals L hc x)

def RunStep [Runnable v] (seen : List IdV) (s : State v) (x : Input v) : Prop :=
  (unrollVals L hc x).isSome ∧ L.written.input x = true ∧ StepFits L P v s x ∧ x.Shown seen s ∧
    (step v s x).outcome.taken = true

end

theorem length_flatMap_congr {α β γ : Type} {f : α → List β} {g : α → List γ} :
    (l : List α) → (∀ a ∈ l, (f a).length = (g a).length) → (l.flatMap f).length = (l.flatMap g).length
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.flatMap_cons, List.length_append]
    rw [h a (by simp), length_flatMap_congr l fun b hb => h b (by simp [hb])]

section
variable {M : SolverModel} {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {P : List (AnySite T)}
  (chk : Checked P v) (senv : ServiceEnv L P v lf)
open TermTable

/-- A step part covers a step that takes `x`: where its constants take `x`'s values (`stepVals`) and the goal holds of
what the step does, its assertions hold and it decodes to `x`. -/
theorem OneClaim.covers [Runnable v] {X : TermTable}
    {G : TermTable → (inp : SymInput L v lf senv.nT) → StepOut L v lf inp.stepKind → Tm .bool × SymState L v →
      Tm .bool → Prop} {S : SymState L v} {shown : List (Tm .bool × Tm (L.sort .id))} {i b : Nat}
    {f : Option (PickKind v)} {o : StepPart L v lf senv.nT}
    (h : OneClaim (P := P) X chk.callerStructureFree senv G S shown i b f o)
    {s : State v} {seen : List IdV} (hR : StateRel X M L lf S s)
    (hinv : Step.PendingInv P s) (h0 : i = 0 → s.pending = []) (hs : IdsExact (T := T) X M L shown seen)
    {x : Input v} (hvs : (unrollVals L chk.callerStructureFree x).isSome) (hxb : L.written.input x = true)
    (hfit : StepFits L P v s x) (hsh : x.Shown seen s)
    (hnu : ∀ w, (step v s x).outcome ≠ .halted (.notEnabled w))
    (hgoal : ∀ k ∈ o.step.kinds, X.Holds M k.picks → k.inp.decode M L chk.callerStructureFree = some x →
      ∀ a g, AfterMeans X chk.callerStructureFree S k.inp k.step.out a →
      G X k.inp k.step.out a g → k.step.out.Rel X M L lf s x (step v s x) → X.Holds M g)
    (hf : f.all (· == x.kind) = true)
    (hvars : ∀ q (h : q < (stepVals L v lf chk.callerStructureFree senv.nT i b x).length),
      M.vars (b + q) = (stepVals L v lf chk.callerStructureFree senv.nT i b x)[q]) :
    (∀ a ∈ o.asserts, X.Holds M a) ∧ o.step.decode X M L chk.callerStructureFree = some x := by
  have hc := chk.callerStructureFree
  obtain ⟨vs, hvs'⟩ := Option.isSome_iff_exists.1 hvs
  have hterms := unrollKinds_terms (L := L) (v := v) (lf := lf) (n := senv.nT) (ans := i != 0)
  have hsplit := placeKinds_split _ (b + 1) hterms
  have hat := placeKinds_at _ (b + 1) hterms
  have hmem := placeKinds_mem (unrollKinds (L := L) v lf senv.nT (i != 0)) (b + 1)
  have hkinds := h.kinds
  rcases hp : placeKinds (unrollKinds (L := L) v lf senv.nT (i != 0)) (b + 1) with ⟨inps, e⟩
  rw [hp] at hsplit hat hmem hkinds
  dsimp only at hsplit hat hmem hkinds
  simp only [stepVals, hp] at hvars
  have hb : M.vars b = .int (x.kind.pick : Int) := by simpa using hvars 0 (by simp)
  have hlen : ∀ y ∈ inps, (kindVals L hc x y).length = y.tys.length := fun y hy => by
    obtain ⟨⟨p, hpk, c, rfl⟩, -⟩ := hat.2 y hy
    exact (forall2_length (kindVals_sorted hc hpk c x)).symm
  have hplaced : ∀ y ∈ inps, ∃ p ∈ unrollKinds (L := L) v lf senv.nT (i != 0), ∃ c, y = p.2 c ∧
      ∀ q (h : q < (kindVals L hc x (p.2 c)).length), M.vars (c + q) = (kindVals L hc x (p.2 c))[q] := fun y hy => by
    obtain ⟨pre, post, c, hsp, hcb, p, hpk, rfl⟩ := hsplit y hy
    refine ⟨p, hpk, c, rfl, fun q hq => ?_⟩
    have hpre : (pre.flatMap (kindVals L hc x)).length = (pre.flatMap SymInput.tys).length :=
      length_flatMap_congr pre fun z hz => hlen z (by rw [hsp]; simp [hz])
    have hidx : (inps.flatMap (kindVals L hc x))[(pre.flatMap (kindVals L hc x)).length + q]? =
        some (kindVals L hc x (p.2 c))[q] := by
      rw [hsp, List.flatMap_append, List.flatMap_cons, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hq]
      exact List.getElem?_eq_getElem hq
    have h := hvars (1 + ((pre.flatMap (kindVals L hc x)).length + q)) (by
      have := (List.getElem?_eq_some_iff.1 hidx).1; rw [List.length_cons]; omega)
    rw [show b + (1 + ((pre.flatMap (kindVals L hc x)).length + q)) = c + q by omega] at h
    rw [h]
    have e1 : 1 + ((pre.flatMap (kindVals L hc x)).length + q) = ((pre.flatMap (kindVals L hc x)).length + q) + 1 := by
      omega
    simp only [e1, List.getElem_cons_succ]
    exact (List.getElem?_eq_some_iff.1 hidx).2
  have hinps : ∀ k ∈ o.step.kinds, k.inp ∈ inps := fun k hk => by
    have hm : k.inp ∈ o.step.kinds.map (·.inp) := List.mem_map_of_mem hk
    rw [hkinds] at hm
    exact (List.mem_filter.1 hm).1
  have hpicked : ∀ k ∈ o.step.kinds, X.Holds M k.picks → k.inp.decode M L hc = some x := by
    intro k hk hpk
    obtain ⟨hsel, hhit⟩ := (h.picks k hk M).1 hpk
    obtain ⟨p, hpk', c, he, hv⟩ := hplaced _ (hinps k hk)
    have hpe : (p.2 c).kind = x.kind := by
      rw [← he]; exact (PickKind.pick_inj (pick_of_eq hsel hb)).symm
    rw [he] at hhit ⊢
    exact decode_of_isOf hc hpk' c hvs' hv (isOf_of_picks hc senv hpk' c hR.pending (hnu _) hvs hv hpe hhit)
  have hfound : ∃ inp ∈ inps, inp.kind = x.kind ∧ inp.hits senv.toStepEnv M (X.den M S.pending.id) = true := by
    cases x with
    | command i' caller payload =>
      obtain ⟨c, hc'⟩ := hmem _ (mem_unrollKinds_of (.command i') (f := fun b => .command i' b (b + 1))
        (by simp [PickKind.inputs]))
      exact ⟨_, hc', rfl, rfl⟩
    | query i' caller payload =>
      obtain ⟨c, hc'⟩ := hmem _ (mem_unrollKinds_of (.query i') (f := fun b => .query i' b (b + 1))
        (by simp [PickKind.inputs]))
      exact ⟨_, hc', rfl, rfl⟩
    | event i' value =>
      obtain ⟨c, hc'⟩ := hmem _ (mem_unrollKinds_of (.event i') (f := fun b => .event i' b) (by simp [PickKind.inputs]))
      exact ⟨_, hc', rfl, rfl⟩
    | clock advance =>
      obtain ⟨c, hc'⟩ := hmem _ (mem_unrollKinds_of (.clock) (f := fun b => .clock b) (by simp [PickKind.inputs]))
      exact ⟨_, hc', rfl, rfl⟩
    | timer t =>
      have htm : (v.machines.get t.machine).timers.isSome = true := by
        cases hm : (v.machines.get t.machine).timers with
        | none => exact absurd (by rw [Step.step_untimed s t hm]) (hnu _)
        | some _ => rfl
      obtain ⟨c, hc'⟩ := hmem _ (mem_unrollKinds_of (.timer t.machine)
        (f := fun b => .timer t.machine b) (by simp only [PickKind.inputs, htm, ite_true, List.mem_singleton]))
      exact ⟨_, hc', rfl, rfl⟩
    | response to w =>
      obtain ⟨ty, value⟩ := w
      obtain ⟨p0, hf0, hty⟩ := response_found (hnu _)
      have hi0 : (i != 0) = true := by
        cases i with
        | zero => rw [h0 rfl] at hf0; cases hf0
        | succ => rfl
      obtain ⟨k, j, ⟨fx, rfl⟩, hhit⟩ := response_hit s to hR.pending senv.toStepEnv hf0
      obtain ⟨c, hc'⟩ := hmem _ (mem_unrollKinds_of .response (f := fun b => .response k j b (b + 1))
        (by simp only [PickKind.inputs, hi0, ite_true]
            exact List.mem_flatMap.2 ⟨k, List.mem_finRange k, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩))
      refine ⟨_, hc', rfl, ?_⟩
      obtain ⟨p', hp', c', heq, hv⟩ := hplaced _ hc'
      have heq' : SymInput.response k j c (c + 1) = p'.2 c' := heq
      have hcc : c = c' := by
        have hl := (hterms p' hp' c').1
        have ht' := (hterms p' hp' c').2
        rw [← heq'] at hl ht'
        simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.length_cons, List.length_nil] at hl
        rw [← hl] at ht'
        simpa [SymInput.terms, List.range_succ] using ht'
      subst hcc
      have hk0 := kindVals_response (k := k) (j := j) (toT := c) (valT := c + 1) hc hvs
      rw [heq'] at hk0
      have h0' := hv 0 (List.getElem?_eq_some_iff.1 hk0).1
      rw [(List.getElem?_eq_some_iff.1 hk0).2, Nat.add_zero] at h0'
      simpa [SymInput.hits, h0'] using hhit
  obtain ⟨inp0, hi0, hpe0, hhit0⟩ := hfound
  have hm0 : inp0 ∈ o.step.kinds.map (·.inp) := by
    rw [hkinds]; exact List.mem_filter.2 ⟨hi0, by rw [hpe0]; exact hf⟩
  obtain ⟨k0, hk0, rfl⟩ := List.mem_map.1 hm0
  have hpk0 : X.Holds M k0.picks := (h.picks k0 hk0 M).2 ⟨by rw [hb, hpe0], hhit0⟩
  exact h.cover M s seen x hR hinv hs ⟨k0, hk0, hpk0⟩ hpicked hxb hfit hsh hgoal

end

section
variable {M : SolverModel} {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {P : List (AnySite T)}

end

section
variable (L : Layout) (P : List (AnySite T)) (v : ServiceV T) (lf : LayoutFacts v) (hc : v.caller.isStructureFree T = true)

def RunFits [Runnable v] : List IdV → State v → List (Input v) → Prop
  | _, _, [] => True
  | seen, s, x :: xs => RunStep L P v hc seen s x ∧ RunFits (seen ++ (step v s x).shownIds x) (step v s x).state xs

def runSeen [Runnable v] : List IdV → State v → List (Input v) → List IdV
  | seen, _, [] => seen
  | seen, s, x :: xs => runSeen (seen ++ (step v s x).shownIds x) (step v s x).state xs

abbrev RunIn [Runnable v] : State v → List (Input v) → Prop :=
  Step.EachStep fun s x => (unrollVals L hc x).isSome ∧ L.written.input x = true ∧ StepFits L P v s x

theorem runFits_shown [Runnable v] : (seen : List IdV) → (s : State v) → (xs : List (Input v)) → RunIn L P v hc s xs →
    Step.ShownRun seen s xs → Step.TakenRun s xs → RunFits L P v hc seen s xs
  | _, _, [], _, _, _ => trivial
  | _, _, _ :: xs, ⟨hin, hins⟩, ⟨hx, hxs⟩, hn => ⟨⟨hin.1, hin.2.1, hin.2.2, hx, hn.1⟩, runFits_shown _ _ xs hins hxs hn.2⟩

theorem runFits_of [Runnable v] (s : State v) (xs : List (Input v)) (hin : RunIn L P v hc s xs)
    (hA : ∀ a ∈ Step.Assumption.ofRuns, a.Holds s xs) : RunFits L P v hc [] s xs :=
  runFits_shown L P v hc [] s xs hin (hA .idsShownBeforeUse (by simp [Step.Assumption.ofRuns]))
    (hA .stepsTaken (by simp [Step.Assumption.ofRuns]))

noncomputable def runVals (n : Nat) : Nat → Nat → List (Input v) → List Val
  | _, _, [] => []
  | i, b, x :: xs => stepVals L v lf hc n i b x ++
    runVals n (i + 1) (placeKinds (unrollKinds (L := L) v lf n (i != 0)) (b + 1)).2 xs

end

def PicksFit {v : ServiceV T} (fs : List (Option (PickKind v))) (xs : List (Input v)) : Prop :=
  Forall2 (fun f x => f.all (· == x.kind) = true) fs xs

theorem forall2_sorted_of {L : Layout} : {tys : List Ty} → {ws : List Val} → Forall2 (SortedIf L T) tys ws →
    (∀ t ∈ tys, ∃ w, Sorted L T t w) → Forall2 (fun t w => Sorted L T t w ∧ InTypeSort (T := T) L t w) tys ws
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩, he => ⟨h1 (he _ (by simp)), forall2_sorted_of h2 fun t ht => he t (by simp [ht])⟩

section
variable {M : SolverModel} {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {P : List (AnySite T)}
  (chk : Checked P v) (senv : ServiceEnv L P v lf)
open TermTable

theorem OneClaim.vals [Runnable v] {X : TermTable} {hc : v.caller.isStructureFree T = true}
    {G : TermTable → (inp : SymInput L v lf senv.nT) → StepOut L v lf inp.stepKind → Tm .bool × SymState L v →
      Tm .bool → Prop} {S : SymState L v} {shown : List (Tm .bool × Tm (L.sort .id))} {i b : Nat}
    {f : Option (PickKind v)} {o : StepPart L v lf senv.nT} (h : OneClaim (P := P) X hc senv G S shown i b f o)
    (x : Input v) :
    Forall2 (SortedIf L T) o.tys (stepVals L v lf hc senv.nT i b x) ∧ ∀ t ∈ o.tys, t.isStructureFree T = true := by
  have hat := placeKinds_at _ (b + 1) (unrollKinds_terms (L := L) (v := v) (lf := lf) (n := senv.nT) (ans := i != 0))
  have htys := h.tys
  rcases hp : placeKinds (unrollKinds (L := L) v lf senv.nT (i != 0)) (b + 1) with ⟨inps, e⟩
  rw [hp] at hat htys
  dsimp only at hat htys
  simp only [stepVals, hp, htys]
  refine ⟨⟨fun _ => ⟨Sorted_int _, inTypeSort_int (Sorted_int _)⟩, forall2_flatMap_same inps fun y hy => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨⟨p, hpk, c, rfl⟩, -⟩ := hat.2 y hy
    exact kindVals_sorted hc hpk c x
  · simp only [List.singleton_append, List.mem_cons, List.mem_flatMap] at ht
    rcases ht with rfl | ⟨y, hy, ht⟩
    · rfl
    · obtain ⟨⟨p, hpk, c, rfl⟩, -⟩ := hat.2 y hy
      exact unrollKinds_isStructureFree hc hpk c t ht

theorem OneClaim.next_vals [Runnable v] {X : TermTable} {hc : v.caller.isStructureFree T = true}
    {G : TermTable → (inp : SymInput L v lf senv.nT) → StepOut L v lf inp.stepKind → Tm .bool × SymState L v →
      Tm .bool → Prop} {S : SymState L v} {shown : List (Tm .bool × Tm (L.sort .id))} {i b : Nat}
    {f : Option (PickKind v)} {o : StepPart L v lf senv.nT} (h : OneClaim (P := P) X hc senv G S shown i b f o)
    (x : Input v) : o.next = b + (stepVals L v lf hc senv.nT i b x).length := by
  rw [h.next_eq, forall2_length (h.vals senv x).1]

theorem OneChain.vals [Runnable v] {X : TermTable} {hc : v.caller.isStructureFree T = true}
    {S : SymState L v} {shown : List (Tm .bool × Tm (L.sort .id))} {i b : Nat}
    {fs : List (Option (PickKind v))} {r : UnrollPart L v lf senv.nT} (h : OneChain (P := P) X hc senv S shown i b fs r) :
    ∀ {xs : List (Input v)}, fs.length = xs.length →
    Forall2 (SortedIf L T) r.tys (runVals L v lf hc senv.nT i b xs) ∧ ∀ t ∈ r.tys, t.isStructureFree T = true := by
  induction h with
  | nil => intro xs hl; cases xs with
    | nil => exact ⟨trivial, fun _ h => nomatch h⟩
    | cons => simp at hl
  | @cons S shown i b p fs o r ho _ ih =>
    intro xs hl
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      have h1 := ho.vals senv x
      have ih' := ih (xs := xs) (by simpa using hl)
      rw [ho.next] at ih'
      simp only [runVals]
      exact ⟨forall2_append h1.1 ih'.1, fun t ht => (List.mem_append.1 ht).elim (h1.2 t) (ih'.2 t)⟩

theorem OneClaim.within [Runnable v] {X : TermTable} {hc : v.caller.isStructureFree T = true}
    {G : TermTable → (inp : SymInput L v lf senv.nT) → StepOut L v lf inp.stepKind → Tm .bool × SymState L v →
      Tm .bool → Prop} {S : SymState L v} {shown : List (Tm .bool × Tm (L.sort .id))} {i b : Nat}
    {f : Option (PickKind v)} {o : StepPart L v lf senv.nT} (h : OneClaim (P := P) X hc senv G S shown i b f o) :
    ∀ t ∈ o.tys, t.within T.size = true := by
  have hat := placeKinds_at _ (b + 1) (unrollKinds_terms (L := L) (v := v) (lf := lf) (n := senv.nT) (ans := i != 0))
  intro t ht
  rw [h.tys] at ht
  simp only [List.singleton_append, List.mem_cons, List.mem_flatMap] at ht
  rcases ht with rfl | ⟨y, hy, ht⟩
  · rfl
  · obtain ⟨⟨p, hpk, c, rfl⟩, -⟩ := hat.2 y hy
    exact unrollKinds_within hpk c t ht

theorem OneChain.within [Runnable v] {X : TermTable} {hc : v.caller.isStructureFree T = true}
    {S : SymState L v} {shown : List (Tm .bool × Tm (L.sort .id))} {i b : Nat}
    {fs : List (Option (PickKind v))} {r : UnrollPart L v lf senv.nT} (h : OneChain (P := P) X hc senv S shown i b fs r) :
    ∀ t ∈ r.tys, t.within T.size = true := by
  induction h with
  | nil => exact fun _ h => nomatch h
  | cons ho _ ih => exact fun t ht => (List.mem_append.1 ht).elim (ho.within senv t) (ih t)

theorem OneChain.sorts [Runnable v] {X : TermTable} {hc : v.caller.isStructureFree T = true}
    {S : SymState L v} {shown : List (Tm .bool × Tm (L.sort .id))} {i b : Nat}
    {fs : List (Option (PickKind v))} {r : UnrollPart L v lf senv.nT} (h : OneChain (P := P) X hc senv S shown i b fs r) :
    r.tys.mapM L.sort? = some r.sorts := by
  induction h with
  | nil => rfl
  | cons ho _ ih =>
    rw [List.mapM_append, ih, ho.tys, ho.sorts, List.mapM_append, mapM_flatMap_some (SymInput.sorts_eq senv.inputs)]
    rfl

/-- Unrolled steps cover a run that fits: where their constants take the run's values (`runVals`), their assertions
hold, they are the run, their last state is the run's and the ids they show are the run's. -/
theorem OneChain.covers [Runnable v] {X : TermTable}
    {S : SymState L v} {shown : List (Tm .bool × Tm (L.sort .id))} {i b : Nat}
    {fs : List (Option (PickKind v))} {r : UnrollPart L v lf senv.nT}
    (h : OneChain (P := P) X chk.callerStructureFree senv S shown i b fs r) :
    ∀ {xs : List (Input v)} {s : State v} {seen : List IdV}, PicksFit fs xs → StateRel X M L lf S s →
    Step.PendingInv P s → (i = 0 → s.pending = []) → IdsExact (T := T) X M L shown seen →
    RunFits L P v chk.callerStructureFree seen s xs →
    (∀ q (h : q < (runVals L v lf chk.callerStructureFree senv.nT i b xs).length),
      M.vars (b + q) = (runVals L v lf chk.callerStructureFree senv.nT i b xs)[q]) →
    (∀ a ∈ r.asserts, X.Holds M a) ∧ UnrollRun L X M chk.callerStructureFree s r.steps xs ∧
      StateRel X M L lf r.last (run v s xs).1 ∧
      IdsExact (T := T) X M L (shown ++ r.steps.flatMap (·.shows)) (runSeen v seen s xs) := by
  induction h with
  | nil =>
    intro xs s seen hpk hR _ _ hs _ _
    cases xs with
    | nil =>
      simp only [UnrollRun, run, runSeen, List.flatMap_nil, List.append_nil]
      exact ⟨nofun, trivial, hR, hs⟩
    | cons => exact hpk.elim
  | @cons S shown i b p fs o r ho _ ih =>
    intro xs s seen hpk hR hinv h0 hs hfits hvars
    cases xs with
    | nil => exact hpk.elim
    | cons x xs =>
      obtain ⟨hf, hfs⟩ := hpk
      have hnext := ho.next_vals senv x
      simp only [runVals, ← ho.next] at hvars
      obtain ⟨hfit, hfits⟩ := hfits
      have hvars1 : ∀ q (h : q < (stepVals L v lf chk.callerStructureFree senv.nT i b x).length),
          M.vars (b + q) = (stepVals L v lf chk.callerStructureFree senv.nT i b x)[q] := fun q h => by
        rw [hvars q (by simp; omega)]
        exact List.getElem_append_left h
      obtain ⟨hvs, hxb, hfit1, hsh, hno⟩ := hfit
      have hc1 := ho.covers chk senv hR hinv h0 hs hvs hxb hfit1 hsh (fun _ h => by rw [h] at hno; cases hno)
        (fun _ _ _ hdec a g haf hg hrel => hg ▸ (haf.2.2 M s x hR hdec hrel).1.2 hno) hf hvars1
      obtain ⟨hat, -, hshows⟩ := ho.at_ hR hinv hs hc1.1 hc1.2
      have ih' := ih hfs hat.2.2.1 (step_inv chk.sites chk.reach s hinv x) (fun h => by omega) (hs.append hshows)
        hfits fun q h => by
          have e : o.next + q = b + ((stepVals L v lf chk.callerStructureFree senv.nT i b x).length + q) := by omega
          rw [e, hvars _ (by simp; omega), List.getElem_append_right (by omega)]
          simp
      refine ⟨fun a ha => (List.mem_append.1 ha).elim (hc1.1 a) (ih'.1 a), ⟨hc1.2, hat, ih'.2.1⟩, ?_, ?_⟩
      · have e : (run v s (x :: xs)).1 = (run v (step v s x).state xs).1 := by simp [run]
        rw [e]
        exact ih'.2.2.1
      · simpa [runSeen, List.append_assoc] using ih'.2.2.2

/-- The model of values `ws` of the constants `tys`, each in its type, has its constants in their sorts. -/
theorem coverModel_sorted {dts : List Datatype} (hd : L.datatypes? lf.table = some dts) {tys : List Ty} {ws : List Val}
    (hv : Forall2 (SortedIf L T) tys ws)
    (hsf : ∀ t ∈ tys, t.isStructureFree T = true) (hwi : ∀ t ∈ tys, t.within T.size = true)
    (hsrt : ∀ t ∈ tys, (L.sort? t).isSome = true) :
    (∀ n (h : n < tys.length), VarSorted L lf.table tys[n] ((coverModel L lf.table ws).vars n)) ∧
      LayoutSorted L lf.table tys (coverModel L lf.table ws) := by
  have hsorted := forall2_sorted_of hv fun t ht => by
    obtain ⟨w, hw⟩ := sorted_exists hd t (hsrt t ht) (lf.isStructureFree_push (hwi t ht) (hsf t ht))
    exact ⟨w, (lf.Sorted_push t (hwi t ht) w).1 hw⟩
  exact ⟨fun n h => varSorted_of_sorted ((lf.Sorted_push _ (hwi _ (List.getElem_mem h)) _).2
      (forall2_sorted_vars (forall2_imp (fun _ _ h => h.1) hsorted) n h)),
    layoutSorted_coverModel (forall2_imp_mem (fun t ht w _ h => lf.inTypeSort_push (hwi t ht) h.2) hsorted)
      (fun t ht => lf.isStructureFree_push (hwi t ht) (hsf t ht))⟩

/-- A run that fits and whose steps take the picks has a model of the unrolled steps from the initial state: its
constants are sorted and the steps are the run. -/
theorem runs_covered [Runnable v] {X : TermTable} (hX : senv.tab.Le X) {fs : List (Option (PickKind v))}
    {r : UnrollPart L v lf senv.nT} (h : OneChain (P := P) X chk.callerStructureFree senv senv.init [] 0 0 fs r)
    {xs : List (Input v)} (hpk : PicksFit fs xs)
    (hfits : RunFits L P v chk.callerStructureFree [] (Step.State.init v) xs) :
    ∃ M : SolverModel, (∀ n (h : n < r.tys.length), VarSorted L lf.table r.tys[n] (M.vars n)) ∧
      LayoutSorted L lf.table r.tys M ∧ UnrollRun L X M chk.callerStructureFree (Step.State.init v) r.steps xs ∧
      ∀ a ∈ r.asserts, X.Holds M a := by
  have hv := h.vals senv (forall2_length hpk)
  have hsrt : ∀ t ∈ r.tys, (L.sort? t).isSome = true := (mapM_isSome_iff _ _).1 (by rw [h.sorts senv]; rfl)
  have hc := h.covers (M := coverModel L lf.table (runVals L v lf chk.callerStructureFree senv.nT 0 0 xs))
    chk senv hpk ((senv.ok.init.2 _).le hX senv.ok.init.1) Step.init_inv (fun _ => rfl) IdsExact.nil hfits fun q h => by
      rw [Nat.zero_add]
      exact coverModel_vars (List.getElem?_eq_getElem h)
  obtain ⟨hM, hS⟩ := coverModel_sorted senv.hdatatypes hv.1 hv.2 (h.within senv) hsrt
  exact ⟨_, hM, hS, hc.2.1, hc.1⟩

end

end Tazuna.Smt
