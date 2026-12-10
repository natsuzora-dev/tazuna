import Tazuna.Smt.UnrollDecode

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {v : ServiceV}

/-- Whether the kind is the input's: the same command, query or subscription, a clock line, or an answer at a shape
whose answers have the answer's type. -/
def SymInput.isOf {L : Layout} {shs : List (PendingShape v.event)} {n : Nat} (x : Input v) : SymInput L v shs n → Bool
  | .command i _ _ => match x with | .command i' _ _ => i == i' | _ => false
  | .query i _ _ => match x with | .query i' _ _ => i == i' | _ => false
  | .answer k _ _ _ => match x with | .answer _ ⟨t, _⟩ => (Ty.same (answerTy shs[k].output shs[k].rejection) t).isSome | _ => false
  | .unmatched .. => false
  | .event i _ => match x with | .event i' _ => i == i' | _ => false
  | .clock _ none => match x with | .clock _ none => true | _ => false
  | .clock _ (some ⟨j, _⟩) => match x with | .clock _ (some t) => j == t.machine | _ => false

theorem SymInput.isOf_of_kind {L : Layout} {shs : List (PendingShape v.event)} {n : Nat} {x : Input v} {inp : SymInput L v shs n}
    (h : x.kind = inp.kind) (ha : inp.kind ≠ .answer) : inp.isOf x = true := by
  cases inp with
  | answer | unmatched => simp [SymInput.kind] at ha
  | clock _ tm =>
    cases x with
    | clock _ tx => cases tm <;> cases tx <;> simp_all [SymInput.isOf, Input.kind, SymInput.kind]
    | _ => cases tm <;> simp [Input.kind, SymInput.kind] at h
  | _ =>
    cases x with
    | clock _ tx => cases tx <;> simp [Input.kind, SymInput.kind] at h
    | _ => simp_all [SymInput.isOf, Input.kind, SymInput.kind]

variable (L : Layout) {P : List AnySite}

def unrollVals (hc : v.caller.isData = true) : Input v → Option (List Val)
  | .query i caller input => (embedV L v.caller (Ty.up _ hc caller)).bind fun c =>
    (embedV L _ (Ty.up _ (v.queries.get i).input_data input)).map fun x => [c, x]
  | x => inputVals L hc x

noncomputable def someVal (t : Ty) : Val :=
  open Classical in if h : ∃ w, Sorted L t w then intoSort L t h.choose else .bool false

/-- The values a kind's constants take in the model of a run whose step takes the input `x`: the input's where the
kind is the input's and they fit; for another answer kind, the answer's wire id and some value; else some value of each sort. -/
noncomputable def kindVals (hc : v.caller.isData = true) {n : Nat} (x : Input v) (inp : SymInput L v (shapes v) n) :
    List Val :=
  match inp.isOf x, unrollVals L hc x with
  | true, some vs => vs
  | _, _ =>
    match inp, x with
    | .answer .., .answer to _ => .int (Int.ofNat to) :: (inp.tys.drop 1).map (someVal L)
    | _, _ => inp.tys.map (someVal L)

end

section
variable {M : Model} {L : Layout} {P : List AnySite} {v : ServiceV}

theorem hit_find (s : State v) {shs : List (PendingShape v.event)} {to : Nat} {pending : Term (L.sort (pendingTable shs))}
    {toT : Term .int} (hpend : PendingRel L shs (pending.denote M) s.pending) (hto : toT.denote M = .int (Int.ofNat to))
    (senv : StepEnv L shs) (k : Fin shs.length) (j : Fin senv.nT)
    (hhit : Holds M (Term.and (pendingSlotAt L shs (L.dtOf (pendingTable shs)) senv.dtT j pending).flag
      (.and (.eq (pendingSlotAt L shs (L.dtOf (pendingTable shs)) senv.dtT j pending).id toT)
        (.is senv.dP k (Found.view ⟨senv.dP, senv.nP, senv.hPE⟩ (pendingSlotAt L shs (L.dtOf (pendingTable shs)) senv.dtT j pending).entry))))) :
    ∃ p, s.pending.find? (·.id == to) = some p ∧ p.request.output = shs[k].output ∧
      p.request.rejection = shs[k].rejection := by
  obtain ⟨tbl, htbl, hlist⟩ := hpend
  have h3' := pendingSlot_at L shs (d := L.dtOf (pendingTable shs)) (dt := senv.dtT) j.2 pending
  generalize pendingSlotAt L shs (L.dtOf (pendingTable shs)) senv.dtT j pending = sl at h3' hhit
  obtain ⟨f, tkT, teT⟩ := sl
  obtain ⟨hhf, hhrest⟩ := (holds_and _ _).1 hhit
  obtain ⟨hheq, hhis⟩ := (holds_and _ _).1 hhrest
  obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := table_view (M := M) htbl senv.hT
  obtain ⟨b, hbsv, hfb⟩ := slot_at hS j h3'
  have hb : b = true := by simpa [Holds, hfb, Val.toBool] using hhf
  subst hb
  obtain ⟨y, hy, zk, zv, hxs, hzk, hzv⟩ := forall2_mem_right hh _ (by
    simp only [occupied, List.mem_filterMap]; exact ⟨_, hbsv, rfl⟩)
  simp only [SlotItems.denotes, List.cons.injEq, and_true] at hxs
  obtain ⟨htk, hte⟩ := hxs
  have hkey : (y.1 : Nat) = to := by
    have e := Val.eq_of_beq _ _ (by simp only [Holds, Val.toBool] at hheq; exact hheq)
    change zk = Val.int (Int.ofNat y.1) at hzk
    rw [htk, hzk, hto] at e
    exact Int.ofNat.inj (Val.int.inj e)
  obtain ⟨d', n', hf', hra⟩ := hzv
  have hde := find_det hf' senv.hPE
  subst d'
  obtain ⟨j', sh', fx, vals, hj', hzv', -, hpo⟩ := relAlts_pending (L := L) to shs 0 y.2 zv hra
  have hjk : j' = k := by
    have := hhis
    simp only [Holds, Term.denote, Found.view, Term.denote_cast, hte, hzv', Val.toBool, beq_self_eq_true, Bool.true_and,
      beq_iff_eq] at this
    omega
  subst j'
  rw [List.getElem?_eq_getElem k.2] at hj'
  cases hj'
  refine ⟨shs[k].pending to fx, ?_, rfl, rfl⟩
  rw [find?_perm_ids hlist (pendingList_nodup _ tbl)]
  change _ = some (shs[(k : Nat)].pending to fx)
  rw [← hpo, ← hkey]
  exact find_pending shs tbl.1 tbl.2 y (hperm.mem_iff.1 hy)

end

section
variable {L : Layout} {P : List AnySite} {v : ServiceV} {shs : List (PendingShape v.event)} {n : Nat}

theorem placeKinds_split : (ks : List (Nat × (Nat → SymInput L v shs n))) → (b : Nat) →
    (∀ p ∈ ks, ∀ c, (p.2 c).tys.length = p.1 ∧ (p.2 c).terms.map (·.2.varNum?) = (List.range p.1).map (fun i => some (c + i))) →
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

theorem placeKinds_mem : (ks : List (Nat × (Nat → SymInput L v shs n))) → (b : Nat) →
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
variable {M : Model} {L : Layout} {P : List AnySite} {T : List TypeDecl} {v : ServiceV}

theorem answer_found [Runnable v] {s : State v} {to : Nat} {t : Ty} {value : t.den0}
    (hno : (step v s (.answer to ⟨t, value⟩)).outcome ≠ .halted (.notEnabled .unmatched)) :
    ∃ p, s.pending.find? (·.id == to) = some p ∧ t = answerTy p.request.output p.request.rejection := by
  refine Classical.byContradiction fun hn => hno ?_
  rw [Step.step_unmatched fun p hf => ?_]
  cases hsame : Ty.same t (answerTy p.request.output p.request.rejection) with
  | none => rfl
  | some e => exact absurd ⟨p, hf, e.down⟩ hn

theorem pick_of_eq {b : Nat} {m n : Nat} (h : Holds M (.eq (.var b) (.int (n : Int)))) (hb : M.vars b = .int (m : Int)) :
    m = n := by
  have e := Val.eq_of_beq _ _ (by simp only [Holds, Term.denote, Val.toBool] at h; exact h)
  rw [hb] at e
  exact Int.ofNat.inj (Val.int.inj e)

variable (hc : v.caller.isData = true)

theorem kindVals_of {n : Nat} {x : Input v} {inp : SymInput L v (shapes v) n} {vs : List Val} (hi : inp.isOf x = true)
    (hv : unrollVals L hc x = some vs) : kindVals L hc x inp = vs := by
  simp [kindVals, hi, hv]

theorem kindVals_answer {n : Nat} {k : Fin (shapes v).length} {j : Fin n} {toT : Term .int} {valT : Term (L.sort _)} {to : Nat} {w : WireVal}
    (hv : (unrollVals L hc (.answer to w)).isSome = true) :
    (kindVals L hc (.answer to w) (.answer k j toT valT))[0]? = some (.int (Int.ofNat to)) := by
  obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.1 hv
  obtain ⟨t, value⟩ := w
  cases hi : (SymInput.answer (v := v) (shs := shapes v) k j toT valT).isOf (.answer to ⟨t, value⟩)
  · simp [kindVals, hi]
  · rw [kindVals_of hc hi hvs]
    simp only [unrollVals, inputVals] at hvs
    split at hvs
    · obtain ⟨w, -, rfl⟩ := map_some.1 hvs; rfl
    · cases hvs

end

section
variable {M : Model} {L : Layout} {T : List TypeDecl} {P : List AnySite} {v : ServiceV} (hc : v.caller.isData = true)
  (senv : ServiceEnv L P v (shapes v))

theorem isOf_of_picks [Runnable v] {ans : Bool} {p : Nat × (Nat → SymInput L v (shapes v) senv.nT)}
    (hp : p ∈ unrollKinds (L := L) v (shapes v) senv.nT ans) (c : Nat) {S : SymState L v (shapes v)} {s : State v}
    (hR : StateRel M L (shapes v) S s) {x : Input v} (hno : (step v s x).outcome ≠ .halted (.notEnabled .unmatched))
    (hv : (unrollVals L hc x).isSome = true)
    (hvars : ∀ q (h : q < (kindVals L hc x (p.2 c)).length), M.vars (c + q) = (kindVals L hc x (p.2 c))[q])
    {b : Nat} (hb : M.vars b = .int (x.kind.pick : Int)) {t : EncodedStep L v (p.2 c).stepKind}
    (ht : encodeStep L P v senv S (p.2 c) = .ok t)
    (hpk : Holds M (selectsT (.var b) ⟨p.2 c, t⟩)) : (p.2 c).isOf x = true := by
  obtain ⟨hsel, hcase⟩ := (holds_andT _ _).1 hpk
  have he := PickKind.pick_inj (pick_of_eq hsel hb)
  replace hp := mem_unrollKinds hp
  rcases hp with (((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | hp) | ⟨i, -, rfl⟩) | hp
  · exact SymInput.isOf_of_kind he (by simp [SymInput.kind])
  · exact SymInput.isOf_of_kind he (by simp [SymInput.kind])
  · split at hp
    · simp only [List.mem_flatMap, List.mem_map] at hp
      obtain ⟨k, -, j, -, rfl⟩ := hp
      cases x with
      | answer to w =>
        obtain ⟨ty, value⟩ := w
        rw [encodeStep_answer_case ht] at hcase
        have hk0 := kindVals_answer (k := k) (j := j) (toT := .var c) (valT := .var (c + 1)) hc hv
        have h0 := hvars 0 (List.getElem?_eq_some_iff.1 hk0).1
        simp only at h0
        rw [(List.getElem?_eq_some_iff.1 hk0).2, Nat.add_zero] at h0
        obtain ⟨p', hf, hout, hrej⟩ := hit_find s (to := to) hR.pending (by simp [Term.denote, h0]) senv.toStepEnv k j hcase
        obtain ⟨p'', hf', hty⟩ := answer_found hno
        rw [hf] at hf'
        cases hf'
        simp only [SymInput.isOf]
        rw [hty, hout, hrej]
        exact Ty_same_self _
      | clock _ tm => cases tm <;> simp [Input.kind, SymInput.kind] at he
      | _ => simp [Input.kind, SymInput.kind] at he
    · cases hp
  · exact SymInput.isOf_of_kind he (by simp [SymInput.kind])
  · rcases hp with rfl | ⟨j, -, rfl⟩ <;> exact SymInput.isOf_of_kind he (by simp [SymInput.kind])

end

section
variable {M : Model} {L : Layout} {P : List AnySite} {v : ServiceV} (hc : v.caller.isData = true)

theorem decode_of_isOf {n : Nat} {ans : Bool} {p : Nat × (Nat → SymInput L v (shapes v) n)}
    (hp : p ∈ unrollKinds (L := L) v (shapes v) n ans) (c : Nat) {x : Input v} {vs : List Val}
    (hv : unrollVals L hc x = some vs)
    (hvars : ∀ q (h : q < (kindVals L hc x (p.2 c)).length), M.vars (c + q) = (kindVals L hc x (p.2 c))[q])
    (hi : (p.2 c).isOf x = true) : (p.2 c).decode M L hc = some x := by
  rw [kindVals_of hc hi hv] at hvars
  replace hp := mem_unrollKinds hp
  rcases hp with (((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | hp) | ⟨i, -, rfl⟩) | hp
  · cases x with
    | command i' caller input =>
      simp only [SymInput.isOf, beq_iff_eq] at hi
      subst hi
      obtain ⟨wc, hwc, h⟩ := bind_some.1 hv
      obtain ⟨wa, hwa, rfl⟩ := map_some.1 h
      have h0 := hvars 0 (by simp)
      have h1 := hvars 1 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1
      simp [SymInput.decode, Term.denote, h0, h1, decode_embed _ _ _ hwc, Ty.down_up]
      exact ⟨_, decode_embed _ _ _ hwa, Ty.down_up _ _ _⟩
    | _ => simp [SymInput.isOf] at hi
  · cases x with
    | query i' caller input =>
      simp only [SymInput.isOf, beq_iff_eq] at hi
      subst hi
      obtain ⟨wc, hwc, h⟩ := bind_some.1 hv
      obtain ⟨wa, hwa, rfl⟩ := map_some.1 h
      have h0 := hvars 0 (by simp)
      have h1 := hvars 1 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1
      simp [SymInput.decode, Term.denote, h0, h1, decode_embed _ _ _ hwc, Ty.down_up]
      exact ⟨_, decode_embed _ _ _ hwa, Ty.down_up _ _ _⟩
    | _ => simp [SymInput.isOf] at hi
  · split at hp
    · simp only [List.mem_flatMap, List.mem_map] at hp
      obtain ⟨k, -, j, -, rfl⟩ := hp
      cases x with
      | answer to w =>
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
          simp [SymInput.decode, Term.denote, decodeAnswer, h0, h1, natOf]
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
      simp [SymInput.decode, Term.denote, h0]
      exact ⟨_, decode_embed _ _ _ hw, Ty.down_up _ _ _⟩
    | _ => simp [SymInput.isOf] at hi
  · rcases hp with rfl | ⟨j, -, rfl⟩
    · cases x with
      | clock time tm =>
        cases tm with
        | none =>
          cases hv
          have h0 := hvars 0 (by simp)
          simp only [List.getElem_cons_zero, Nat.add_zero] at h0
          simp [SymInput.decode, Term.denote, h0, intOf]
        | some t => simp [SymInput.isOf] at hi
      | _ => simp [SymInput.isOf] at hi
    · cases x with
      | clock time tm =>
        cases tm with
        | none => simp [SymInput.isOf] at hi
        | some t =>
          simp only [SymInput.isOf, beq_iff_eq] at hi
          subst hi
          simp only [unrollVals, inputVals] at hv
          obtain ⟨w, hw, rfl⟩ := map_some.1 hv
          have h0 := hvars 0 (by simp)
          have h1 := hvars 1 (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1
          simp [SymInput.decode, Term.denote, h0, h1, intOf]
          exact ⟨_, decode_embed _ _ _ hw, by erw [Ty.down_up]⟩
      | _ => simp [SymInput.isOf] at hi

end

section
variable {L : Layout} {P : List AnySite} {v : ServiceV} (hc : v.caller.isData = true)

def SortedIf (L : Layout) (t : Ty) (w : Val) : Prop := (∃ w', Sorted L t w') → Sorted L t w ∧ InTypeSort L t w

theorem someVal_sorted (t : Ty) : SortedIf L t (someVal L t) := fun h => by
  simp only [someVal, h, dite_true]; exact ⟨intoSort_sorted t _ h.choose_spec, intoSort_inTypeSort t _⟩

theorem someVals_sorted : (ts : List Ty) → Forall2 (SortedIf L) ts (ts.map (someVal L))
  | [] => trivial
  | t :: ts => ⟨someVal_sorted t, someVals_sorted ts⟩

theorem kindVals_sorted {n : Nat} {ans : Bool} {p : Nat × (Nat → SymInput L v (shapes v) n)}
    (hp : p ∈ unrollKinds (L := L) v (shapes v) n ans) (c : Nat) (x : Input v) :
    Forall2 (SortedIf L) (p.2 c).tys (kindVals L hc x (p.2 c)) := by
  unfold kindVals
  split
  · rename_i vs hi hv
    replace hp := mem_unrollKinds hp
    rcases hp with (((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | hp) | ⟨i, -, rfl⟩) | hp
    · cases x with
      | command i' caller input =>
        simp only [SymInput.isOf, beq_iff_eq] at hi
        subst hi
        obtain ⟨wc, hwc, h⟩ := bind_some.1 hv
        obtain ⟨wa, hwa, rfl⟩ := map_some.1 h
        exact ⟨fun _ => ⟨sorted_of_embed hwc, embedV_inTypeSort hwc⟩, fun _ => ⟨sorted_of_embed hwa, embedV_inTypeSort hwa⟩, trivial⟩
      | _ => simp [SymInput.isOf] at hi
    · cases x with
      | query i' caller input =>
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
        | answer to w =>
          obtain ⟨t, value⟩ := w
          simp only [SymInput.isOf] at hi
          have heq := eq_of_same hi
          subst heq
          simp only [unrollVals, inputVals] at hv
          split at hv
          · obtain ⟨w, hw, rfl⟩ := map_some.1 hv
            exact ⟨fun _ => ⟨⟨_, rfl⟩, inTypeSort_int ⟨_, rfl⟩⟩, fun _ => ⟨sorted_of_embed hw, embedV_inTypeSort hw⟩, trivial⟩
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
        | clock time tm =>
          cases tm with
          | none => cases hv; exact ⟨fun _ => ⟨⟨_, rfl⟩, inTypeSort_int ⟨_, rfl⟩⟩, trivial⟩
          | some t => simp [SymInput.isOf] at hi
        | _ => simp [SymInput.isOf] at hi
      · cases x with
        | clock time tm =>
          cases tm with
          | none => simp [SymInput.isOf] at hi
          | some t =>
            simp only [SymInput.isOf, beq_iff_eq] at hi
            subst hi
            simp only [unrollVals, inputVals] at hv
            obtain ⟨w, hw, rfl⟩ := map_some.1 hv
            exact ⟨fun _ => ⟨⟨_, rfl⟩, inTypeSort_int ⟨_, rfl⟩⟩, fun _ => ⟨sorted_of_embed hw, embedV_inTypeSort hw⟩, trivial⟩
        | _ => simp [SymInput.isOf] at hi
  · generalize p.2 c = inp
    cases inp <;> cases x <;> first
      | exact someVals_sorted _
      | exact ⟨fun _ => ⟨⟨_, rfl⟩, inTypeSort_int ⟨_, rfl⟩⟩, someVals_sorted _⟩

end

section
variable {M : Model} {L : Layout} {P : List AnySite} {v : ServiceV} (hc : v.caller.isData = true)

theorem names_holds (hL : SortedLayout L) {fresh : Term .int} {N : Nat} (hn : fresh.denote M = .int (N : Int)) {t : Ty}
    (hs : (L.sort? t).isSome = true) (hd : t.isData = true) {x : Term (L.sort t)} {c : Term .bool} (h : atomsT L (.names fresh) t x = some c) {y : t.den0}
    {w : Val} (hw : embedV L t (Ty.up t hd y) = some w) (hx : x.denote M = w)
    (hy : ∀ P : PartialBijection, P.Fixes N → Ty.rel0 P t y y) : Holds M c :=
  (names_rel0 hn (comparable_of_sort? hL hs hd) h (hx ▸ embed_rel _ _ _ hw)).2 (hy _ (PartialBijection.below_fixes N))

theorem valid_of_isOf (hL : SortedLayout L) {n : Nat} {ans : Bool} {p : Nat × (Nat → SymInput L v (shapes v) n)}
    (hp : p ∈ unrollKinds (L := L) v (shapes v) n ans) (c : Nat) {x : Input v} {vs : List Val}
    (hv : unrollVals L hc x = some vs)
    (hvars : ∀ q (h : q < (kindVals L hc x (p.2 c)).length), M.vars (c + q) = (kindVals L hc x (p.2 c))[q])
    (hi : (p.2 c).isOf x = true) (hsrt : ∀ t ∈ (p.2 c).tys, (L.sort? t).isSome = true) {s : State v}
    (hval : x.Valid s) {fresh : Term .int} (hn : fresh.denote M = .int (s.fresh : Int)) {valid : Term .bool}
    (hvt : (p.2 c).validT L fresh = .ok valid) : Holds M valid := by
  rw [kindVals_of hc hi hv] at hvars
  replace hp := mem_unrollKinds hp
  rcases hp with (((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | hp) | ⟨i, -, rfl⟩) | hp
  · cases x with
    | command i' caller input =>
      simp only [SymInput.isOf, beq_iff_eq] at hi
      subst hi
      obtain ⟨wc, hwc, h⟩ := bind_some.1 hv
      obtain ⟨wa, hwa, rfl⟩ := map_some.1 h
      have h0 := hvars 0 (by simp)
      have h1 := hvars 1 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1
      simp only [SymInput.validT] at hvt
      obtain ⟨cc, hcc, hvt⟩ := bind_ok.1 hvt
      obtain ⟨cx, hcx, hvt⟩ := bind_ok.1 hvt
      cases pure_ok.1 hvt
      simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsrt
      exact (holds_andT _ _).2
        ⟨names_holds hL hn hsrt.1 hc (need_ok.1 hcc) hwc (by simp [Term.denote, h0]) fun P hP => (hval P hP).1,
          names_holds hL hn hsrt.2 _ (need_ok.1 hcx) hwa (by simp [Term.denote, h1]) fun P hP => (hval P hP).2⟩
    | _ => simp [SymInput.isOf] at hi
  · cases pure_ok.1 hvt; exact holds_tt
  · split at hp
    · simp only [List.mem_flatMap, List.mem_map] at hp
      obtain ⟨k, -, j, -, rfl⟩ := hp
      cases x with
      | answer to w =>
        obtain ⟨t, value⟩ := w
        simp only [SymInput.isOf] at hi
        have heq := eq_of_same hi
        subst heq
        simp only [unrollVals, inputVals] at hv
        split at hv
        · rename_i htd
          obtain ⟨w, hw, rfl⟩ := map_some.1 hv
          have h1 := hvars 1 (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1
          simp only [SymInput.validT] at hvt
          simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsrt
          exact names_holds hL hn hsrt.2 htd (need_ok.1 hvt) hw (by simp [Term.denote, h1]) hval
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
      simp only [SymInput.validT] at hvt
      simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hsrt
      exact names_holds hL hn hsrt _ (need_ok.1 hvt) hw (by simp [Term.denote, h0]) hval
    | _ => simp [SymInput.isOf] at hi
  · rcases hp with rfl | ⟨j, -, rfl⟩ <;> (cases pure_ok.1 hvt; exact holds_tt)

theorem known_holds {shown : List (Term .bool × Term (L.sort .id))} {seen : List IdV} (hs : IdsExact M L shown seen)
    {t : Ty} (hd : t.isData = true) {x : Term (L.sort t)} {y : t.den0} {w : Val} (hw : embedV L t (Ty.up t hd y) = some w)
    (hx : x.denote M = w) (hy : ∀ i ∈ Ir.idsOf t y, i.Known seen) : Holds M (knownT L shown t x) :=
  (knownT_iff hs (hx ▸ embed_rel _ _ _ hw)).2 fun i hi => hy i ((idsOf_up t hd y i).2 hi)

theorem known_of_isOf {n : Nat} {ans : Bool} {p : Nat × (Nat → SymInput L v (shapes v) n)}
    (hp : p ∈ unrollKinds (L := L) v (shapes v) n ans) (c : Nat) {x : Input v} {vs : List Val}
    (hv : unrollVals L hc x = some vs)
    (hvars : ∀ q (h : q < (kindVals L hc x (p.2 c)).length), M.vars (c + q) = (kindVals L hc x (p.2 c))[q])
    (hi : (p.2 c).isOf x = true) {shown : List (Term .bool × Term (L.sort .id))} {seen : List IdV} (hs : IdsExact M L shown seen)
    (hk : ∀ i ∈ x.ids, i.Known seen) : Holds M ((p.2 c).knownT L shown) := by
  rw [kindVals_of hc hi hv] at hvars
  replace hp := mem_unrollKinds hp
  rcases hp with (((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | hp) | ⟨i, -, rfl⟩) | hp
  · cases x with
    | command i' caller input =>
      simp only [SymInput.isOf, beq_iff_eq] at hi
      subst hi
      obtain ⟨wc, hwc, h⟩ := bind_some.1 hv
      obtain ⟨wa, hwa, rfl⟩ := map_some.1 h
      have h0 := hvars 0 (by simp)
      have h1 := hvars 1 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1
      exact (holds_andT _ _).2
        ⟨known_holds hs hc hwc (by simp [Term.denote, h0]) fun j hj => hk j (List.mem_append_left _ hj),
          known_holds hs _ hwa (by simp [Term.denote, h1]) fun j hj => hk j (List.mem_append_right _ hj)⟩
    | _ => simp [SymInput.isOf] at hi
  · cases x with
    | query i' caller input =>
      simp only [SymInput.isOf, beq_iff_eq] at hi
      subst hi
      simp only [unrollVals] at hv
      obtain ⟨wc, hwc, h⟩ := bind_some.1 hv
      obtain ⟨wa, hwa, rfl⟩ := map_some.1 h
      have h0 := hvars 0 (by simp)
      have h1 := hvars 1 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1
      exact (holds_andT _ _).2
        ⟨known_holds hs hc hwc (by simp [Term.denote, h0]) fun j hj => hk j (List.mem_append_left _ hj),
          known_holds hs _ hwa (by simp [Term.denote, h1]) fun j hj => hk j (List.mem_append_right _ hj)⟩
    | _ => simp [SymInput.isOf] at hi
  · split at hp
    · simp only [List.mem_flatMap, List.mem_map] at hp
      obtain ⟨k, -, j, -, rfl⟩ := hp
      cases x with
      | answer to w =>
        obtain ⟨t, value⟩ := w
        simp only [SymInput.isOf] at hi
        have heq := eq_of_same hi
        subst heq
        simp only [unrollVals, inputVals] at hv
        split at hv
        · rename_i htd
          obtain ⟨w, hw, rfl⟩ := map_some.1 hv
          have h1 := hvars 1 (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1
          exact known_holds hs htd hw (by simp [Term.denote, h1]) hk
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
      exact known_holds hs _ hw (by simp [Term.denote, h0]) hk
    | _ => simp [SymInput.isOf] at hi
  · rcases hp with rfl | ⟨j, -, rfl⟩
    · exact holds_tt
    · cases x with
      | clock time tm =>
        cases tm with
        | none => simp [SymInput.isOf] at hi
        | some t =>
          simp only [SymInput.isOf, beq_iff_eq] at hi
          subst hi
          simp only [unrollVals, inputVals] at hv
          obtain ⟨w, hw, rfl⟩ := map_some.1 hv
          have h1 := hvars 1 (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h1
          exact known_holds hs _ hw (by simp [Term.denote, h1]) hk
      | _ => simp [SymInput.isOf] at hi

end

section
variable (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (hc : v.caller.isData = true)

noncomputable def stepVals (n i b : Nat) (x : Input v) : List Val :=
  .int (x.kind.pick : Int) :: (placeKinds (unrollKinds (L := L) v (shapes v) n (i != 0)) (b + 1)).1.flatMap (kindVals L hc x)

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
variable {M : Model} {L : Layout} {T : List TypeDecl} {v : ServiceV} {P : List AnySite}
  (chk : Checked P v) (senv : ServiceEnv L P v (shapes v))

theorem unrollOne_covers [Runnable v] (hL : SortedLayout L) (goal : StepGoal L v senv.nT) (S : SymState L v (shapes v)) (shown : List (Term .bool × Term (L.sort .id)))
    (i b : Nat) (f : Option (PickKind v)) {s : State v} {seen : List IdV} (hR : StateRel M L (shapes v) S s)
    (hinv : Step.PendingInv P s) (h0 : i = 0 → s.pending = []) (hs : IdsExact M L shown seen)
    (hsrt : ∀ t ∈ (unrollOne L P v senv goal S shown i b f).tys, (L.sort? t).isSome = true)
    (hnr : (unrollOne L P v senv goal S shown i b f).gaps = []) {x : Input v}
    (hvs : (unrollVals L chk.callerData x).isSome) (hxb : L.written.input x = true) (hfit : StepFits L P v s x)
    (hsh : x.Shown seen s)
    (hnu : ∀ w, (step v s x).outcome ≠ .halted (.notEnabled w))
    (hgoal : ∀ inp t, inp.decode M L chk.callerData = some x → encodeStep L P v senv S inp = .ok t →
      t.out.Rel M L (shapes v) s x (step v s x) → Holds M (goal S inp t.out))
    (hf : f.all (· == x.kind) = true)
    (hvars : ∀ q (h : q < (stepVals L v chk.callerData senv.nT i b x).length),
      M.vars (b + q) = (stepVals L v chk.callerData senv.nT i b x)[q]) :
    (∀ a ∈ (unrollOne L P v senv goal S shown i b f).asserts, Holds M a) ∧
      (unrollOne L P v senv goal S shown i b f).step.decode M L chk.callerData = some x := by
  have hc := chk.callerData
  obtain ⟨hval, hkn⟩ := hsh
  obtain ⟨vs, hvs'⟩ := Option.isSome_iff_exists.1 hvs
  obtain ⟨hcf, hsf, -, -, -, hstf⟩ := hfit
  have hterms := unrollKinds_terms (L := L) (v := v) (shs := shapes v) (n := senv.nT) (ans := i != 0)
  have hsplit := placeKinds_split _ (b + 1) hterms
  have hat := placeKinds_at _ (b + 1) hterms
  have hmem := placeKinds_mem (unrollKinds (L := L) v (shapes v) senv.nT (i != 0)) (b + 1)
  rcases hp : placeKinds (unrollKinds (L := L) v (shapes v) senv.nT (i != 0)) (b + 1) with ⟨inps, e⟩
  rw [hp] at hsplit hat hmem
  dsimp only at hsplit hat hmem
  simp only [unrollOne, hp] at hsrt hnr ⊢
  simp only [stepVals, hp] at hvars
  have hb : M.vars b = .int (x.kind.pick : Int) := by simpa using hvars 0 (by simp)
  have hlen : ∀ y ∈ inps, (kindVals L hc x y).length = y.tys.length := fun y hy => by
    obtain ⟨⟨p, hpk, c, rfl⟩, -⟩ := hat.2 y hy
    exact (forall2_length (kindVals_sorted hc hpk c x)).symm
  have hplaced : ∀ y ∈ inps, ∃ p ∈ unrollKinds (L := L) v (shapes v) senv.nT (i != 0), ∃ c, y = p.2 c ∧
      (∀ q (h : q < (kindVals L hc x (p.2 c)).length), M.vars (c + q) = (kindVals L hc x (p.2 c))[q]) ∧
      ∀ t ∈ (p.2 c).tys, (L.sort? t).isSome = true := fun y hy => by
    obtain ⟨pre, post, c, hsp, hcb, p, hpk, rfl⟩ := hsplit y hy
    refine ⟨p, hpk, c, rfl, fun q hq => ?_, fun t ht => hsrt t (by
      simp only [List.singleton_append, List.mem_cons, List.mem_flatMap]; exact .inr ⟨_, hy, ht⟩)⟩
    have hpre : (pre.flatMap (kindVals L hc x)).length = (pre.flatMap SymInput.tys).length :=
      length_flatMap_congr pre fun z hz => hlen z (by rw [hsp]; simp [hz])
    have hidx : (inps.flatMap (kindVals L hc x))[(pre.flatMap (kindVals L hc x)).length + q]? =
        some (kindVals L hc x (p.2 c))[q] := by
      rw [hsp, List.flatMap_append, List.flatMap_cons, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hq]
      exact List.getElem?_eq_getElem hq
    have hl := (List.getElem?_eq_some_iff.1 hidx).1
    have h := hvars (1 + ((pre.flatMap (kindVals L hc x)).length + q)) (by rw [List.length_cons]; omega)
    rw [show b + (1 + ((pre.flatMap (kindVals L hc x)).length + q)) = c + q by omega] at h
    rw [h]
    have e1 : 1 + ((pre.flatMap (kindVals L hc x)).length + q) = ((pre.flatMap (kindVals L hc x)).length + q) + 1 := by
      omega
    simp only [e1, List.getElem_cons_succ]
    exact (List.getElem?_eq_some_iff.1 hidx).2
  generalize hfil : inps.filter (fun inp => f.all (· == inp.kind)) = kept at hnr
  generalize hoks : (kept.map fun inp => unrollKind L P v senv goal S shown (.var b) inp).filterMap
    Except.toOption = oks
  have hok : ∀ y ∈ oks, ∃ inp ∈ inps, unrollKind L P v senv goal S shown (.var b) inp = .ok y := fun y hy => by
    rw [← hoks] at hy
    obtain ⟨r, hrm, hro⟩ := List.mem_filterMap.1 hy
    obtain ⟨inp, hi, rfl⟩ := List.mem_map.1 hrm
    refine ⟨inp, (List.mem_filter.1 (hfil ▸ hi)).1, ?_⟩
    cases hu : unrollKind L P v senv goal S shown (.var b) inp with
    | error _ => simp [hu, Except.toOption] at hro
    | ok x0 => simp only [hu, Except.toOption, Option.some.injEq] at hro; rw [hro]
  have hall : ∀ inp ∈ kept, ∃ y, unrollKind L P v senv goal S shown (.var b) inp = .ok y ∧ y ∈ oks := fun inp hi => by
    cases hu : unrollKind L P v senv goal S shown (.var b) inp with
    | error r =>
      have := (List.filterMap_eq_nil_iff.1 hnr) _ (List.mem_map_of_mem (f := fun inp =>
        unrollKind L P v senv goal S shown (.var b) inp) hi)
      simp [hu] at this
    | ok y => exact ⟨y, rfl, hoks ▸ List.mem_filterMap.2 ⟨_, List.mem_map_of_mem hi, by simp [hu, Except.toOption]⟩⟩
  have hpicked : ∀ inp ∈ inps, ∀ t, encodeStep L P v senv S inp = .ok t →
      Holds M (selectsT (.var b) ⟨inp, t⟩) → inp.decode M L hc = some x := by
    intro inp hi t ht hpk
    obtain ⟨p, hpk', c, rfl, hv, -⟩ := hplaced inp hi
    exact decode_of_isOf hc hpk' c hvs' hv (isOf_of_picks hc senv hpk' c hR (hnu _) hvs hv hb ht hpk)
  have hassert : ∀ y ∈ oks, Holds M y.assert := by
    intro y hy
    obtain ⟨inp, hi, hu⟩ := hok y hy
    obtain ⟨t, valid, wf, ht, hvt, hwf, rfl⟩ := unrollKind_ok senv hu
    simp only [holds_or, holds_not]
    by_cases hpk : Holds M (selectsT (.var b) ⟨inp, t⟩)
    · right
      obtain ⟨p, hpk', c, rfl, hv, hs'⟩ := hplaced inp hi
      have hio := isOf_of_picks hc senv hpk' c hR (hnu _) hvs hv hb ht hpk
      have hdec := decode_of_isOf hc hpk' c hvs' hv hio
      have ex := step_encode chk senv hR hinv hdec ht
      have hcodes := ex.1.2 (codesFit_of_decode hdec hcf)
      have hsites := sites_of_decode senv ht hdec hsf
      have hcase := ((holds_andT _ _).1 hpk).2
      have hcond := ((ex.2 hcodes hsites hcase).1).2 hstf
      have hrel := ((ex.2 hcodes hsites hcase).2.1) hcond
      have hokH := hgoal _ t hdec ht hrel
      have hvalid := valid_of_isOf hc hL hpk' c hvs' hv hio hs' hval hR.fresh hvt
      have hknown := known_of_isOf hc hpk' c hvs' hv hio hs hkn
      simp only [holds_andT]
      exact ⟨SymInput.wf_of_decode hwf hdec, (inputT_iff hdec).2 hxb, hcodes, hsites, hcond, hokH, hvalid, hknown⟩
    · exact .inl hpk
  have hpickEq : ∀ inp : SymInput L v (shapes v) senv.nT, inp.kind = x.kind →
      Holds M (.eq (.var b) (.int inp.kind.pick)) :=
    fun inp he => by
      simp only [Holds, Term.denote, hb, he, Val.toBool]
      show Val.beq (.int _) (.int _) = true
      simp [Val.beq]
  have hfound : ∃ inp ∈ inps, inp.kind = x.kind ∧ ∀ t, encodeStep L P v senv S inp = .ok t →
      Holds M (selectsT (.var b) ⟨inp, t⟩) := by
    have hone : ∀ inp : SymInput L v (shapes v) senv.nT, inp.kind = x.kind → (∀ k j to w, inp ≠ .answer k j to w) →
        (∀ ty to w, inp ≠ .unmatched ty to w) → ∀ t, encodeStep L P v senv S inp = .ok t →
        Holds M (selectsT (.var b) ⟨inp, t⟩) := fun inp he ha hu t ht => by
      rw [selectsT, holds_andT, encodeStep_case_tt ht ha hu]
      exact ⟨hpickEq inp he, holds_tt⟩
    cases x with
    | command i' caller input =>
      obtain ⟨c, hc'⟩ := hmem _ (mem_unrollKinds_of (.command i') (f := fun b => .command i' (.var b) (.var (b + 1))) (by simp [PickKind.inputs]))
      exact ⟨_, hc', rfl, hone _ rfl (by simp) (by simp)⟩
    | query i' caller input =>
      obtain ⟨c, hc'⟩ := hmem _ (mem_unrollKinds_of (.query i') (f := fun b => .query i' (.var b) (.var (b + 1))) (by simp [PickKind.inputs]))
      exact ⟨_, hc', rfl, hone _ rfl (by simp) (by simp)⟩
    | event i' value =>
      obtain ⟨c, hc'⟩ := hmem _ (mem_unrollKinds_of (.event i') (f := fun b => .event i' (.var b)) (by simp [PickKind.inputs]))
      exact ⟨_, hc', rfl, hone _ rfl (by simp) (by simp)⟩
    | clock time tm =>
      cases tm with
      | none =>
        obtain ⟨c, hc'⟩ := hmem _ (mem_unrollKinds_of (.clock) (f := fun b => .clock (.var b) none) (by simp [PickKind.inputs]))
        exact ⟨_, hc', rfl, hone _ rfl (by simp) (by simp)⟩
      | some t =>
        have htm : (v.machines.get t.machine).timers.isSome = true := by
          cases hm : (v.machines.get t.machine).timers with
          | none =>
            obtain ⟨w, hst⟩ := Step.step_untimed s time t hm
            exact absurd (by rw [hst]) (hnu w)
          | some _ => rfl
        obtain ⟨c, hc'⟩ := hmem _ (mem_unrollKinds_of (.timer t.machine)
          (f := fun b => .clock (.var b) (some ⟨t.machine, .var (b + 1)⟩)) (by simp only [PickKind.inputs, htm, ite_true, List.mem_singleton]))
        exact ⟨_, hc', rfl, hone _ rfl (by simp) (by simp)⟩
    | answer to w =>
      obtain ⟨ty, value⟩ := w
      obtain ⟨p0, hf, hty⟩ := answer_found (hnu _)
      have hi0 : (i != 0) = true := by
        cases i with
        | zero => rw [h0 rfl] at hf; cases hf
        | succ => rfl
      obtain ⟨k, j, ⟨fx, rfl⟩, hhit⟩ := answer_hit s to (toT := .int (Int.ofNat to)) hR.pending (by simp [Term.denote])
        senv.toStepEnv hf
      have htk : answerTy (shapes v)[k].output (shapes v)[k].rejection = ty := hty.symm
      have htd : ty.isData = true := by
        simp only [unrollVals, inputVals] at hvs
        split at hvs
        · assumption
        · cases hvs
      obtain ⟨c, hc'⟩ := hmem _ (mem_unrollKinds_of .answer (f := fun b => .answer k j (.var b) (.var (b + 1)))
        (by simp only [PickKind.inputs, hi0, ite_true]
            exact List.mem_flatMap.2 ⟨k, List.mem_finRange k, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩))
      refine ⟨_, hc', rfl, fun t ht => ?_⟩
      obtain ⟨p', hp', c', heq, hv, -⟩ := hplaced _ hc'
      have heq' : SymInput.answer k j (.var c) (.var (c + 1)) = p'.2 c' := heq
      have hcc : c = c' := by
        have hl := (hterms p' hp' c').1
        have ht' := (hterms p' hp' c').2
        rw [← heq'] at hl ht'
        simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.length_cons, List.length_nil] at hl
        rw [← hl] at ht'
        simpa [SymInput.terms, Term.varNum?, List.range_succ] using ht'
      subst hcc
      have hk0 := kindVals_answer (k := k) (j := j) (toT := .var c) (valT := .var (c + 1)) hc hvs
      rw [heq'] at hk0
      have h0' := hv 0 (List.getElem?_eq_some_iff.1 hk0).1
      rw [(List.getElem?_eq_some_iff.1 hk0).2, Nat.add_zero] at h0'
      rw [selectsT, holds_andT, encodeStep_answer_case ht]
      refine ⟨hpickEq _ rfl, ?_⟩
      simpa [Holds, Found.view, Term.denote, h0'] using hhit
  obtain ⟨inp0, hi0, hpe0, hpk0⟩ := hfound
  obtain ⟨y0, hu0, hy0⟩ := hall inp0 (hfil ▸ List.mem_filter.2 ⟨hi0, by rw [hpe0]; exact hf⟩)
  obtain ⟨t0, _, _, ht0, _, _, hy0e⟩ := unrollKind_ok senv hu0
  have hpick0 : Holds M y0.picks := by rw [hy0e]; exact hpk0 t0 ht0
  have hpick1 : Holds M (selectsT (.var b) y0.kind) := by
    rw [hy0e]; exact hpk0 t0 ht0
  refine ⟨fun a ha => ?_, ?_⟩
  · simp only [List.mem_append, List.mem_map, List.mem_singleton] at ha
    rcases ha with ⟨y, hy, rfl⟩ | rfl
    · exact hassert y hy
    · exact (holds_anyT _).2 ⟨_, List.mem_map_of_mem hy0, hpick0⟩
  · simp only [UnrollStep.decode, UnrollStep.taken, UnrollStep.picks, Option.bind_eq_bind]
    obtain ⟨k', hk'⟩ : ∃ k', (oks.map (·.kind)).find? (fun k =>
        ((selectsT (.var b) k).denote M).toBool) = some k' :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, List.mem_map_of_mem hy0, hpick1⟩)
    rw [hk']
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hk')
    obtain ⟨inp, hi, hu⟩ := hok y hy
    obtain ⟨t, _, _, ht, _, _, hye⟩ := unrollKind_ok senv hu
    have hf := List.find?_some hk'
    rw [hye] at hf ⊢
    exact hpicked inp hi t ht hf

end

section
variable (L : Layout) (T : List TypeDecl) (P : List AnySite) (v : ServiceV) (hc : v.caller.isData = true)

def RunFits [Runnable v] : List IdV → State v → List (Input v) → Prop
  | _, _, [] => True
  | seen, s, x :: xs => RunStep L P v hc seen s x ∧ RunFits (seen ++ (step v s x).shownIds) (step v s x).state xs

def runSeen [Runnable v] : List IdV → State v → List (Input v) → List IdV
  | seen, _, [] => seen
  | seen, s, x :: xs => runSeen (seen ++ (step v s x).shownIds) (step v s x).state xs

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
  | i, b, x :: xs => stepVals L v hc n i b x ++
    runVals n (i + 1) (placeKinds (unrollKinds (L := L) v (shapes v) n (i != 0)) (b + 1)).2 xs

end

def PicksFit {v : ServiceV} (fs : List (Option (PickKind v))) (xs : List (Input v)) : Prop :=
  Forall2 (fun f x => f.all (· == x.kind) = true) fs xs

theorem forall2_sorted_of {L : Layout} : {tys : List Ty} → {ws : List Val} → Forall2 (SortedIf L) tys ws →
    (∀ t ∈ tys, ∃ w, Sorted L t w) → Forall2 (fun t w => Sorted L t w ∧ InTypeSort L t w) tys ws
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩, he => ⟨h1 (he _ (by simp)), forall2_sorted_of h2 fun t ht => he t (by simp [ht])⟩

section
variable {M : Model} {L : Layout} {T : List TypeDecl} {v : ServiceV} {P : List AnySite}
  (chk : Checked P v) (senv : ServiceEnv L P v (shapes v))

theorem unrollOne_vals (goal : StepGoal L v senv.nT) (S : SymState L v (shapes v)) (shown : List (Term .bool × Term (L.sort .id))) (i b : Nat)
    (f : Option (PickKind v)) (x : Input v) :
    Forall2 (SortedIf L) (unrollOne L P v senv goal S shown i b f).tys (stepVals L v chk.callerData senv.nT i b x) ∧
      ∀ t ∈ (unrollOne L P v senv goal S shown i b f).tys, t.isData = true := by
  have hat := placeKinds_at _ (b + 1) (unrollKinds_terms (L := L) (v := v) (shs := shapes v) (n := senv.nT) (ans := i != 0))
  rcases hp : placeKinds (unrollKinds (L := L) v (shapes v) senv.nT (i != 0)) (b + 1) with ⟨inps, e⟩
  rw [hp] at hat
  dsimp only at hat
  simp only [unrollOne, stepVals, hp]
  refine ⟨⟨fun _ => ⟨⟨_, rfl⟩, inTypeSort_int ⟨_, rfl⟩⟩, forall2_flatMap_same inps fun y hy => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨⟨p, hpk, c, rfl⟩, -⟩ := hat.2 y hy
    exact kindVals_sorted chk.callerData hpk c x
  · simp only [List.singleton_append, List.mem_cons, List.mem_flatMap] at ht
    rcases ht with rfl | ⟨y, hy, ht⟩
    · rfl
    · obtain ⟨⟨p, hpk, c, rfl⟩, -⟩ := hat.2 y hy
      exact unrollKinds_data chk.callerData hpk c t ht

theorem unrollOne_next_vals (S : SymState L v (shapes v)) (shown : List (Term .bool × Term (L.sort .id))) (i b : Nat) (f : Option (PickKind v)) (x : Input v) :
    (unrollOne L P v senv .taken S shown i b f).next = b + (stepVals L v chk.callerData senv.nT i b x).length := by
  rw [unrollOne_next senv S shown i b f, forall2_length (unrollOne_vals chk senv .taken S shown i b f x).1]

theorem unrollSteps_vals : (xs : List (Input v)) → (fs : List (Option (PickKind v))) → fs.length = xs.length →
    (S : SymState L v (shapes v)) → (shown : List (Term .bool × Term (L.sort .id))) → (i b : Nat) →
    Forall2 (SortedIf L) (unrollSteps L P v senv S shown i b fs).tys (runVals L v chk.callerData senv.nT i b xs) ∧
      ∀ t ∈ (unrollSteps L P v senv S shown i b fs).tys, t.isData = true
  | [], [], _, _, _, _, _ => by simp [unrollSteps, runVals, Forall2]
  | [], _ :: _, h, _, _, _, _ | _ :: _, [], h, _, _, _, _ => by simp at h
  | x :: xs, f :: fs, hl, S, shown, i, b => by
    have h1 := unrollOne_vals chk senv .taken S shown i b f x
    rcases ho : unrollOne L P v senv .taken S shown i b f with ⟨tys, asserts, st, gaps, b'⟩
    have hb' : b' = (placeKinds (unrollKinds (L := L) v (shapes v) senv.nT (i != 0)) (b + 1)).2 := by
      have : (unrollOne L P v senv .taken S shown i b f).next = b' := by rw [ho]
      rw [← this]; rfl
    have ih := unrollSteps_vals xs fs (by simpa using hl) st.after (shown ++ st.shows) (i + 1) b'
    rw [ho] at h1
    simp only [unrollSteps, ho, runVals, ← hb'] at ih ⊢
    exact ⟨forall2_append h1.1 ih.1, fun t ht => (List.mem_append.1 ht).elim (h1.2 t) (ih.2 t)⟩

theorem unrollSteps_covers [Runnable v] (hL : SortedLayout L) : (xs : List (Input v)) → (fs : List (Option (PickKind v))) →
    PicksFit fs xs → (S : SymState L v (shapes v)) →
    (shown : List (Term .bool × Term (L.sort .id))) → (i b : Nat) → {s : State v} → {seen : List IdV} → StateRel M L (shapes v) S s →
    Step.PendingInv P s → (i = 0 → s.pending = []) → IdsExact M L shown seen →
    (∀ t ∈ (unrollSteps L P v senv S shown i b fs).tys, (L.sort? t).isSome = true) →
    (unrollSteps L P v senv S shown i b fs).gaps = [] → RunFits L P v chk.callerData seen s xs →
    (∀ q (h : q < (runVals L v chk.callerData senv.nT i b xs).length),
      M.vars (b + q) = (runVals L v chk.callerData senv.nT i b xs)[q]) →
    (∀ a ∈ (unrollSteps L P v senv S shown i b fs).asserts, Holds M a) ∧
      UnrollRun L M chk.callerData s (unrollSteps L P v senv S shown i b fs).steps xs ∧
      StateRel M L (shapes v) (unrollSteps L P v senv S shown i b fs).last (run v s xs).1 ∧
      IdsExact M L (shown ++ (unrollSteps L P v senv S shown i b fs).steps.flatMap (·.shows))
        (runSeen v seen s xs)
  | [], [], _, S, _, _, _, s, seen, hR, _, _, hs, _, _, _, _ => by
    simp only [unrollSteps, UnrollRun, run, runSeen, List.flatMap_nil, List.append_nil]
    exact ⟨nofun, trivial, hR, hs⟩
  | [], _ :: _, h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    h.elim
  | x :: xs, f :: fs, ⟨hf, hfs⟩, S, shown, i, b, s, seen, hR, hinv, h0, hs, hsrt, hnr, hfits, hvars => by
    have hnext := unrollOne_next_vals chk senv S shown i b f x
    have hlen := forall2_length (unrollOne_vals chk senv .taken S shown i b f x).1
    rcases ho : unrollOne L P v senv .taken S shown i b f with ⟨tys, asserts, st, gaps, b'⟩
    have hb' : b' = (placeKinds (unrollKinds (L := L) v (shapes v) senv.nT (i != 0)) (b + 1)).2 := by
      have : (unrollOne L P v senv .taken S shown i b f).next = b' := by rw [ho]
      rw [← this]; rfl
    rw [ho] at hnext hlen
    dsimp only at hnext hlen
    simp only [unrollSteps, ho, runVals, ← hb'] at hsrt hnr hvars ⊢
    obtain ⟨hfit, hfits⟩ := hfits
    have hvars1 : ∀ q (h : q < (stepVals L v chk.callerData senv.nT i b x).length),
        M.vars (b + q) = (stepVals L v chk.callerData senv.nT i b x)[q] := fun q h => by
      rw [hvars q (by simp; omega)]
      exact List.getElem_append_left h
    have hsrt1 : ∀ t ∈ (unrollOne L P v senv .taken S shown i b f).tys, (L.sort? t).isSome = true := by
      rw [ho]; exact fun t ht => hsrt t (List.mem_append_left _ ht)
    obtain ⟨hvs, hxb, hfit1, hsh, hno⟩ := hfit
    have hc1 := unrollOne_covers chk senv hL .taken S shown i b f hR hinv h0 hs hsrt1
      (by rw [ho]; exact (List.append_eq_nil_iff.1 hnr).1) hvs hxb hfit1 hsh (fun _ h => by rw [h] at hno; cases hno)
      (fun _ _ hdec _ hrel => (after_rel hR hdec hrel).1.2 hno) hf hvars1
    have hat := unrollOne_at chk senv hL S shown i b f hR hinv hs hsrt1 hc1.1 hc1.2
    rw [ho] at hc1 hat
    dsimp only at hc1 hat
    obtain ⟨hat, -, hshows⟩ := hat
    have ih := unrollSteps_covers hL xs fs hfs st.after (shown ++ st.shows) (i + 1) b' hat.2.2.1
      (step_inv chk.sites chk.reach s hinv x)
      (fun h => by omega) (hs.append hshows) (fun t ht => hsrt t (List.mem_append_right _ ht))
      (List.append_eq_nil_iff.1 hnr).2 hfits fun q h => by
        have e : b' + q = b + ((stepVals L v chk.callerData senv.nT i b x).length + q) := by omega
        rw [e, hvars _ (by simp; omega), List.getElem_append_right (by omega)]
        simp
    refine ⟨fun a ha => (List.mem_append.1 ha).elim (hc1.1 a) (ih.1 a), ⟨hc1.2, hat, ih.2.1⟩, ?_, ?_⟩
    · have e : (run v s (x :: xs)).1 = (run v (step v s x).state xs).1 := by simp [run]
      rw [e]
      exact ih.2.2.1
    · simpa [runSeen, List.append_assoc] using ih.2.2.2
end

section
variable {L : Layout} {T : List TypeDecl} {v : ServiceV} {P : List AnySite}
  (chk : Checked P v) (senv : ServiceEnv L P v (shapes v))

theorem runs_covered [Runnable v] (hL : SortedLayout L) {fs : List (Option (PickKind v))} {B : UnrollBase L v senv.nT}
    (hB : unrollBase L P v senv fs = .ok B) (hnr : B.gaps = [])
    {xs : List (Input v)} (hpk : PicksFit fs xs) (hfits : RunFits L P v chk.callerData [] (Step.State.init v) xs) :
    ∃ M : Model, (∀ n (h : n < B.tys.length), VarSorted L B.tys[n] (M.vars n)) ∧ LayoutSorted L B.tys M ∧
      UnrollRun L M chk.callerData (Step.State.init v) B.steps xs ∧ ∀ a ∈ B.asserts, Holds M a := by
  simp only [unrollBase] at hB
  obtain ⟨B0, h0, hB⟩ := bind_ok.1 hB
  obtain ⟨hS0, hdts, ht0, hv0, ha0, hs0, hr0⟩ := initBase_ok L P v senv h0
  simp only [extendBase, ht0, hv0, ha0, hs0, hr0, List.flatMap_nil, List.length_nil, List.nil_append] at hB
  have hv := unrollSteps_vals chk senv xs fs (forall2_length hpk) B0.last [] 0 0
  have hcov := unrollSteps_covers (M := coverModel L (runVals L v chk.callerData senv.nT 0 0 xs)) chk senv hL xs fs hpk
    B0.last [] 0 0 (init_rel hS0) Step.init_inv (fun _ => rfl) IdsExact.nil
  rcases hr : unrollSteps L P v senv B0.last [] 0 0 fs with ⟨tys, asserts, steps, gaps, last⟩
  rw [hr] at hB hv hcov
  obtain ⟨vars, hvars, hB⟩ := bind_ok.1 hB
  cases pure_ok.1 hB
  have hsrt : ∀ t ∈ tys, (L.sort? t).isSome = true := (mapM_isSome_iff _ _).1 (by rw [mapM_need hvars]; rfl)
  have hsorted := forall2_sorted_of hv.1 fun t ht => sorted_exists hdts t (hsrt t ht) (hv.2 t ht)
  have hc := hcov hsrt hnr hfits fun q h => by
    rw [Nat.zero_add]
    exact coverModel_vars (List.getElem?_eq_getElem h)
  exact ⟨_, fun n h => varSorted_of_sorted (forall2_sorted_vars (forall2_imp (fun _ _ h => h.1) hsorted) n h),
    layoutSorted_coverModel (forall2_imp (fun _ _ h => h.2) hsorted) hv.2, hc.2.1, hc.1⟩

end

end Tazuna.Smt
