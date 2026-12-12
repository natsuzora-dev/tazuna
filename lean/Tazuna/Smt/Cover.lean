import Tazuna.Smt.FaultSound
import Tazuna.Smt.CheckedState
import Tazuna.Smt.InTypeSort
import Tazuna.Semantics.Front
import Tazuna.Semantics.StepShift
import Tazuna.Semantics.InputKind

namespace Tazuna.Smt

open Tazuna.Ir

section
variable (L : Layout) {P : List AnySite} {v : ServiceV}

def Within (shs : List (PendingShape v.event)) (s : State v) : Prop :=
  (∃ pv : PendingVal shs, pv.list = s.pending ∧ (embedState L s pv).isSome) ∧ L.written.state s = true

def inputVals (hc : v.caller.isStructureFree = true) : Input v → Option (List Val)
  | .command i caller payload => (embedV L v.caller (Ty.up _ hc caller)).bind fun c =>
    (embedV L _ (Ty.up _ (v.commands.get i).payload_isStructureFree payload)).map fun x => [c, x]
  | .query .. => some []
  | .response to ⟨t, value⟩ =>
    if h : t.isStructureFree = true then (embedV L t (Ty.up _ h value)).map fun w => [.int (Int.ofNat to), w] else none
  | .event i value => (embedV L _ (Ty.up _ (v.subscriptions.get i).event_isStructureFree value)).map fun w => [w]
  | .clock advance => some [.int (Int.ofNat advance)]
  | .timer t => (embedV L _ (Ty.up _ (v.machines.get t.machine).key_isStructureFree t.key)).map fun w => [w]

end

-- SMT-LIB keeps a selector's value only in its field's sort; where that sort holds no value, any value does.
noncomputable def layoutField (L : Layout) (d k j : Nat) : Val := by
  classical exact match L.datatypes? with
  | some dts => if h : ∃ s w, fieldSort? dts d k j = some s ∧ Val.InSort dts s w then h.choose_spec.choose else .bool false
  | none => .bool false

-- A model values every variable; one the script does not declare is unconstrained, so any value models it.
set_option linter.tazuna.silentDefault false in
noncomputable def coverModel (L : Layout) (ws : List Val) : SolverModel :=
  { vars := fun n => ws.getD n (.bool false), divZero := fun _ => 0, modZero := fun _ => 0,
    selOther := fun d k j _ => layoutField L d k j, defs := fun _ => .bool false, funs := fun _ _ => 0 }

theorem selectorSorted_coverModel (L : Layout) (ws : List Val) {dts : List Datatype} (hd : L.datatypes? = some dts) :
    SelectorSorted dts (coverModel L ws) := by
  intro e k j s v hf hinh
  have h : ∃ s w, fieldSort? dts e k j = some s ∧ Val.InSort dts s w := ⟨s, hinh.choose, hf, hinh.choose_spec⟩
  simp only [coverModel, layoutField, hd, h, dite_true]
  obtain ⟨hf', hw⟩ := h.choose_spec.choose_spec
  have hs : h.choose = s := Option.some.inj (hf'.symm.trans hf)
  exact hs ▸ hw

section
variable {M : SolverModel} {L : Layout} {P : List AnySite} {v : ServiceV}

theorem sorted_of_embed {t : Ty} {x : t.den} {w : Val} (h : embedV L t x = some w) : Sorted L t w :=
  decode_sorted _ _ _ (decode_embed _ _ _ h)

theorem embedMachines_sorted : {ms : List (MachineV v.data v.event)} → (sms : Step.Machines ms) → (ws : List Val) →
    embedMachines L sms = some ws → Forall2 (Sorted L) (ms.map (·.table)) ws
  | _, .nil, _, h => by simp only [embedMachines, Option.some.injEq] at h; subst h; trivial
  | _ :: _, .cons _ sms, _, h => by
    simp only [embedMachines] at h
    obtain ⟨w, hw, h⟩ := bind_some.1 h
    obtain ⟨ws', hws', rfl⟩ := map_some.1 h
    exact ⟨sorted_of_embed hw, embedMachines_sorted sms ws' hws'⟩

theorem embedState_sorted {shs : List (PendingShape v.event)} {s : State v} {pv : PendingVal shs} {vals : List Val}
    (h : embedState L s pv = some vals) : Forall2 (Sorted L) (stateTys v shs) vals := by
  obtain ⟨r, hdata, h⟩ := bind_some.1 h
  obtain ⟨p, hp, h⟩ := bind_some.1 h
  obtain ⟨ws, hws, rfl⟩ := map_some.1 h
  exact ⟨sorted_of_embed hdata, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, sorted_of_embed hp, embedMachines_sorted _ ws hws⟩

theorem coverModel_vars {ws : List Val} {j : Nat} {w : Val} (h : ws[j]? = some w) : (coverModel L ws).vars j = w := by
  simp [coverModel, h]

theorem layoutSorted_of {tys : List Ty} (hS : ∀ dts, L.datatypes? = some dts → SelectorSorted dts M)
    (hv : ∀ n t, tys[n]? = some t → ∀ dts σ, L.datatypes? = some dts → L.sort? t = some σ → Val.InSort dts σ (M.vars n)) :
    LayoutSorted L tys M := by
  intro dts vars hd hvars
  refine ⟨fun n σ hn => ?_, hS dts hd⟩
  rw [mapM_getElem? hvars n] at hn
  cases ht : tys[n]? with
  | none => simp [ht] at hn
  | some t => simp only [ht, Option.bind_some] at hn; exact hv n t ht dts σ hd hn

theorem layoutSorted_coverModel {tys : List Ty} {ws : List Val} (h : Forall2 (InTypeSort L) tys ws)
    (hd : ∀ t ∈ tys, t.isStructureFree = true) : LayoutSorted L tys (coverModel L ws) :=
  layoutSorted_of (fun _ h => selectorSorted_coverModel L ws h) fun n t ht dts σ hD hs => by
    obtain ⟨w, hw, hsw⟩ := forall2_getElem? h ht
    rw [coverModel_vars hw]
    exact hsw (hd t (List.mem_of_getElem? ht)) dts σ hD hs

theorem embedMachines_inTypeSort : {ms : List (MachineV v.data v.event)} → (sms : Step.Machines ms) → (ws : List Val) →
    embedMachines L sms = some ws → Forall2 (InTypeSort L) (ms.map (·.table)) ws
  | _, .nil, _, h => by simp only [embedMachines, Option.some.injEq] at h; subst h; trivial
  | _ :: _, .cons _ sms, _, h => by
    simp only [embedMachines] at h
    obtain ⟨w, hw, h⟩ := bind_some.1 h
    obtain ⟨ws', hws', rfl⟩ := map_some.1 h
    exact ⟨embedV_inTypeSort hw, embedMachines_inTypeSort sms ws' hws'⟩

theorem embedState_inTypeSort {shs : List (PendingShape v.event)} {s : State v} {pv : PendingVal shs} {vals : List Val}
    (h : embedState L s pv = some vals) : Forall2 (InTypeSort L) (stateTys v shs) vals := by
  obtain ⟨r, hdata, h⟩ := bind_some.1 h
  obtain ⟨p, hp, h⟩ := bind_some.1 h
  obtain ⟨ws, hws, rfl⟩ := map_some.1 h
  exact ⟨embedV_inTypeSort hdata, inTypeSort_int ⟨_, rfl⟩, inTypeSort_int ⟨_, rfl⟩, inTypeSort_int ⟨_, rfl⟩,
    embedV_inTypeSort hp, embedMachines_inTypeSort _ ws hws⟩

theorem embed_table_perm {k w : Ty} {x y : (Ty.table k w).den} (hp : x.1.Perm y.1)
    (h : (embedV L (.table k w) x).isSome) : (embedV L (.table k w) y).isSome := by
  revert h
  simp only [embedV]
  split
  · rw [bind_fill_isSome, bind_fill_isSome]
    exact fun ⟨a, b⟩ => ⟨fun e he => a e (hp.mem_iff.2 he), hp.length_eq ▸ b⟩
  · simp

theorem find_front {α γ : Type} (l : List α) (g : α → γ) (P : γ → Bool) {R : α → α → Prop} (hu : l.Pairwise R)
    (hR : ∀ a b, P (g a) = true → P (g b) = true → ¬ R a b) {c : γ} (hf : (l.map g).find? P = some c) :
    ∃ e, (e :: l.filter fun a => !P (g a)).Perm l ∧
      (e :: l.filter fun a => !P (g a)).map g = c :: (l.map g).filter fun c => !P c := by
  rw [List.find?_map] at hf
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hf
  have hem := List.mem_of_find?_eq_some he
  have hPe : P (g e) = true := by simpa using List.find?_some he
  have hone : l.filter (fun a => P (g a)) = [e] := by
    have hu' := hu.sublist (List.filter_sublist (p := fun a => P (g a)))
    have hm : e ∈ l.filter (fun a => P (g a)) := List.mem_filter.2 ⟨hem, hPe⟩
    have hall : ∀ a ∈ l.filter (fun a => P (g a)), P (g a) = true := fun a ha => (List.mem_filter.1 ha).2
    generalize l.filter (fun a => P (g a)) = l' at hu' hm hall ⊢
    match l', hu', hm, hall with
    | [a], _, hm, _ => rw [List.mem_singleton.1 hm]
    | a :: b :: _, hu', _, hall =>
      exact absurd (List.rel_of_pairwise_cons hu' List.mem_cons_self)
        (hR a b (hall a List.mem_cons_self) (hall b (List.mem_cons_of_mem _ List.mem_cons_self)))
  refine ⟨e, ?_, ?_⟩
  · have h := List.filter_append_perm (fun a => P (g a)) l
    rw [hone] at h
    exact h
  · rw [List.map_cons, List.filter_map]
    rfl

theorem pendingFront {shs : List (PendingShape v.event)} (pv : PendingVal shs) {to : Nat} {p : Step.Pending v.event}
    (hf : pv.list.find? (·.id == to) = some p) (hemb : (embedPending L shs pv).isSome) :
    ∃ pv' : PendingVal shs, pv'.list = p :: pv.list.filter (·.id != to) ∧ (embedPending L shs pv').isSome := by
  obtain ⟨l, hu⟩ := pv
  obtain ⟨e, hperm, hmap⟩ := find_front l (fun e => pendingOf shs e.1 e.2) (·.id == to) hu
    (fun a b ha hb hab => by
      have ha' : (pendingOf shs a.1 a.2).id = to := by simpa using ha
      have hb' : (pendingOf shs b.1 b.2).id = to := by simpa using hb
      have h1 : @BEq.beq Nat _ a.1 b.1 = false := hab.1
      rw [(pendingOf_id shs a.1 a.2).symm.trans ha', (pendingOf_id shs b.1 b.2).symm.trans hb'] at h1
      simp at h1) hf
  exact ⟨⟨_, keysUnique_perm hperm.symm hu⟩, hmap, embed_table_perm (x := ⟨l, hu⟩) hperm.symm hemb⟩

theorem within_front {shs : List (PendingShape v.event)} {s : State v} (h : Within L shs s) (x : Input v) :
    Within L shs (s.front x) := by
  obtain ⟨h, hb⟩ := h
  refine ⟨?_, by simpa [Written.state, (Step.front_fields s x).1, (Step.front_fields s x).2.1] using hb⟩
  obtain ⟨pv, hpv, hsome⟩ := h
  simp only [show ∀ pv', embedState L (s.front x) pv' = embedState L s pv' from fun _ => rfl]
  show ∃ pv' : PendingVal shs, pv'.list = s.frontPending x ∧ _
  unfold State.frontPending
  split
  · rename_i to _
    split
    · rename_i p hf
      revert hsome
      simp only [embedState]
      cases hr : embedV L v.data (Ty.up _ v.data_isStructureFree s.data) <;>
        cases hp : embedPending L shs pv <;> cases hm : embedMachines L s.machines <;> simp
      obtain ⟨pv', hl, hemb⟩ := pendingFront pv (hpv ▸ hf) (by rw [hp]; rfl)
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hemb
      refine ⟨pv', by rw [hl, hpv], ?_⟩
      simp only [hw, Option.bind_some, Option.isSome_some]
    · exact ⟨pv, hpv, hsome⟩
  · exact ⟨pv, hpv, hsome⟩

theorem stateTys_isStructureFree (v : ServiceV) : ∀ t ∈ stateTys v (shapes v), t.isStructureFree = true := by
  intro t ht
  simp only [stateTys, List.mem_append, List.mem_map] at ht
  rcases ht with ⟨f, -, rfl⟩ | ⟨m, -, rfl⟩
  · cases f
    · exact v.data_isStructureFree
    · rfl
    · rfl
    · rfl
    · simp [StateField.ty, pendingTable, Ty.isStructureFree, pendingEntry_isStructureFree]
  · exact m.table_isStructureFree

theorem stepInputs_isStructureFree {v : ServiceV} {shs : List (PendingShape v.event)} {n b : Nat} (hc : v.caller.isStructureFree = true)
    {inp : SymInput L v shs n} (h : inp ∈ stepInputs (L := L) v shs n b) :
    ∀ t ∈ inp.tys, t.isStructureFree = true := by
  rw [mem_stepInputs] at h
  rcases h with ((⟨i, -, rfl⟩ | ⟨k, hk, j, -, rfl⟩) | ⟨i, -, rfl⟩) | (rfl | ⟨j, -, rfl⟩) <;>
    simp only [SymInput.tys, SymInput.slots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
  · rintro t (rfl | rfl)
    · exact hc
    · exact CommandEntry.payload_isStructureFree _
  · rintro t (rfl | rfl)
    · rfl
    · exact shs[k].response_isStructureFree
  · rintro t rfl; exact SubscriptionV.event_isStructureFree _
  · rintro t rfl; rfl
  · rintro t rfl; exact MachineV.key_isStructureFree _

theorem forall2_sorted_vars {tys : List Ty} {ws : List Val} (h : Forall2 (Sorted L) tys ws) :
    ∀ j (hj : j < tys.length), Sorted L tys[j] ((coverModel L ws).vars j) := by
  intro j hj
  obtain ⟨w, hw, hs⟩ := forall2_getElem? h (List.getElem?_eq_getElem hj)
  rw [coverModel_vars hw]; exact hs

theorem response_hit (s : State v) {shs : List (PendingShape v.event)} (to : Nat) {pending : Term (L.sort (pendingTable shs))}
    {toT : Term .int} (hpend : PendingRel L shs (pending.denote M) s.pending) (hto : toT.denote M = .int (Int.ofNat to))
    (senv : StepEnv L shs) {p : Step.Pending v.event} (hf : s.pending.find? (·.id == to) = some p) :
    ∃ (k : Fin shs.length) (j : Fin senv.nT), (∃ fx : Ty.dens shs[k].fields, p = shs[k].pending to fx) ∧
      Holds M (Term.and (pendingSlotAt L shs (L.dtOf (pendingTable shs)) senv.dtT j pending).flag
        (.and (.eq (pendingSlotAt L shs (L.dtOf (pendingTable shs)) senv.dtT j pending).id toT)
          (.is senv.dP k ((⟨senv.dP, senv.nP, senv.hPE⟩ : Found L (pendingEntry shs)).view
            (pendingSlotAt L shs (L.dtOf (pendingTable shs)) senv.dtT j pending).entry)))) := by
  obtain ⟨tbl, htbl, hlist⟩ := hpend
  have hp := List.mem_of_find?_eq_some hf
  have hpid : p.id = to := by simpa using List.find?_some hf
  replace hp := hlist.mem_iff.2 hp
  obtain ⟨⟨y1, y2⟩, hy, rfl⟩ := List.mem_map.1 hp
  obtain ⟨sv, ys, hS, -, -, hperm, hh⟩ := table_view (M := M) htbl senv.hT
  obtain ⟨vs, hvs, zk, zv, hxs, hzk, hzv⟩ := forall2_mem_left hh (y1, y2) (hperm.mem_iff.2 hy)
  have hocc : (true, vs) ∈ sv := by
    simp only [occupied, List.mem_filterMap] at hvs
    obtain ⟨⟨b, vs'⟩, hm, he⟩ := hvs
    cases b <;> simp at he
    exact he ▸ hm
  change SlotsDen M (slotsOf (L.dtOf (pendingTable shs)) _ _ _ pending) sv at hS
  erw [← pendingSlotsOf_slot L shs] at hS
  obtain ⟨q, hq0, hf1, hxs2⟩ := slot_mem hS _ hocc
  obtain ⟨sl, hq, rfl⟩ := List.mem_map.1 hq0
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
  rw [hxs] at hxs2
  simp only [PendingSlot.slot, SlotItems.denotes, List.cons.injEq, and_true] at hxs2 hf1
  obtain ⟨htk, hte⟩ := hxs2
  obtain ⟨d', n', hf', hra⟩ := hzv
  have hde := find_det hf' senv.hPE
  subst d'
  obtain ⟨j', sh', fx, vals, hj', hzv', -, hpo⟩ := relAlts_pending (L := L) y1 shs 0 y2 zv hra
  have hlt : j' < shs.length := (List.getElem?_eq_some_iff.1 hj').1
  have hsh : shs[j'] = sh' := (List.getElem?_eq_some_iff.1 hj').2
  have hkey : (y1 : Nat) = to := (pendingOf_id _ _ _).symm.trans hpid
  change zk = Val.int (Int.ofNat y1) at hzk
  refine ⟨⟨j', hlt⟩, ⟨i, by simpa using hi⟩, ⟨hsh ▸ fx, ?_⟩, ?_⟩
  · simp only [hpo, Fin.getElem_fin, ← hkey]
    subst hsh; rfl
  · rw [holds_and, holds_and]
    refine ⟨by simp [Holds, hf1, Val.toBool], ?_, ?_⟩
    · simp only [Holds, Term.denote, htk, hzk, hto, hkey, Val.toBool]
      show Val.beq (.int _) (.int _) = true
      simp [Val.beq]
    · rw [Nat.zero_add] at hzv'
      simp [Holds, Found.view, Term.denote, hte, hzv', Val.toBool]

theorem response_hit_front {shs : List (PendingShape v.event)} (senv : StepEnv L shs) {pv : PendingVal shs} {e rest}
    (hl : pv.1 = e :: rest) {w : Val} (hw : embedPending L shs pv = some w) {pending : Term (L.sort (pendingTable shs))}
    {toT : Term .int} (hden : pending.denote M = w) (hto : toT.denote M = .int (Int.ofNat e.1)) :
    ∃ (k : Fin shs.length) (j : Fin senv.nT), j.1 = 0 ∧
      (∃ fx : Ty.dens shs[k].fields, pendingOf shs e.1 e.2 = shs[k].pending e.1 fx) ∧
      Holds M (Term.and (pendingSlotAt L shs (L.dtOf (pendingTable shs)) senv.dtT j pending).flag
        (.and (.eq (pendingSlotAt L shs (L.dtOf (pendingTable shs)) senv.dtT j pending).id toT)
          (.is senv.dP k ((⟨senv.dP, senv.nP, senv.hPE⟩ : Found L (pendingEntry shs)).view
            (pendingSlotAt L shs (L.dtOf (pendingTable shs)) senv.dtT j pending).entry)))) := by
  have hco := collD_coll senv.hT
  simp only [embedPending, pendingTable, embedV] at hw
  rw [pendingTable] at hco
  rw [hco, hl] at hw
  obtain ⟨sv, hsv, rfl⟩ := map_some.1 hw
  obtain ⟨zs, hzs, hfill⟩ := bind_some.1 hsv
  rw [List.mapM_cons] at hzs
  obtain ⟨z, hz, hzs⟩ := bind_some.1 hzs
  obtain ⟨zs', -, hzz⟩ := bind_some.1 hzs
  cases hzz
  obtain ⟨a, ha, hz⟩ := bind_some.1 hz
  obtain ⟨b, hb, rfl⟩ := map_some.1 hz
  cases ha
  unfold fillSlots at hfill
  split at hfill
  · rename_i hlen
    cases hfill
    have hn : 0 < senv.nT := by simp at hlen; omega
    have h0 : (Term.sel (s := .dt senv.dtT) (L.dtOf (pendingTable shs)) 0 0 pending.share).denote M =
        .ctor senv.dtT 0 [.bool true, .int (Int.ofNat e.1), b] := by
      rw [sel_ctorT (x := pending.share) (d := L.dtOf (pendingTable shs)) 0
        (by erw [Term.denote_share, hden, collD_dtOf senv.hT]; rfl)]
      simp
    have hre := embed_rel _ _ _ hb
    obtain ⟨d', n', hf', hra⟩ := hre
    have hde := find_det hf' senv.hPE
    subst d'
    obtain ⟨j', sh', fx, vals, hj', hb', -, hpo⟩ := relAlts_pending (L := L) e.1 shs 0 e.2 b hra
    have hlt : j' < shs.length := (List.getElem?_eq_some_iff.1 hj').1
    have hsh : shs[j'] = sh' := (List.getElem?_eq_some_iff.1 hj').2
    refine ⟨⟨j', hlt⟩, ⟨0, hn⟩, rfl, ⟨hsh ▸ fx, ?_⟩, ?_⟩
    · simp only [hpo, Fin.getElem_fin]
      subst hsh; rfl
    · have hf0 : (pendingSlotAt L shs (L.dtOf (pendingTable shs)) senv.dtT 0 pending).flag.denote M = .bool true := by simp only [pendingSlotAt]; exact sel_ctorT 0 h0 rfl
      have hi0 : (pendingSlotAt L shs (L.dtOf (pendingTable shs)) senv.dtT 0 pending).id.denote M = .int (Int.ofNat e.1) := by simp only [pendingSlotAt]; exact sel_ctorT 1 h0 rfl
      have he0 : (pendingSlotAt L shs (L.dtOf (pendingTable shs)) senv.dtT 0 pending).entry.denote M = b := by simp only [pendingSlotAt]; exact sel_ctorT 2 h0 rfl
      rw [holds_and, holds_and]
      refine ⟨by simp [Holds, hf0, Val.toBool], ?_, ?_⟩
      · simp only [Holds, Term.denote, hi0, hto, Val.toBool]
        show Val.beq (.int _) (.int _) = true
        simp [Val.beq]
      · rw [Nat.zero_add] at hb'
        simp [Holds, Found.view, Term.denote, he0, hb', Val.toBool]
  · cases hfill

end


section
variable {L : Layout} {T : List TypeDecl} {P : List AnySite} {v : ServiceV} {senv : ServiceEnv L P v (shapes v)}
  {coded : StateCoded L v}
  {S : SymState L v (shapes v)}

theorem encodeStep_response_case {k : Fin (shapes v).length} {j : Fin senv.nT} {toT : Term .int} {valT : Term (L.sort _)}
    {t : EncodedStep L v (SymInput.response (v := v) (shs := shapes v) (slots := senv.nT) k j toT valT).stepKind}
    (h : encodeStep L P v senv S (.response k j toT valT) = .ok t) :
    t.out.case = Term.and (pendingSlotAt L (shapes v) (L.dtOf (pendingTable (shapes v))) senv.dtT j S.pending).flag
      (.and (.eq (pendingSlotAt L (shapes v) (L.dtOf (pendingTable (shapes v))) senv.dtT j S.pending).id toT)
        (.is senv.dP k (Found.view ⟨senv.dP, senv.nP, senv.hPE⟩ (pendingSlotAt L (shapes v) (L.dtOf (pendingTable (shapes v))) senv.dtT j S.pending).entry))) := by
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  obtain ⟨⟨o, c⟩, hans, h⟩ := bind_ok.1 h
  obtain ⟨_, -, h⟩ := bind_ok.1 h
  cases pure_ok.1 h
  unfold encodeResponse at hans
  repeat (obtain ⟨_, -, hans⟩ := bind_ok.1 hans)
  cases pure_ok.1 hans
  rfl

theorem encodeStep_case_tt {inp : SymInput L v (shapes v) senv.nT} {t : EncodedStep L v inp.stepKind}
    (h : encodeStep L P v senv S inp = .ok t) (ha : ∀ k j to w, inp ≠ .response k j to w)
    (hu : ∀ ty to w, inp ≠ .unmatched ty to w) : t.out.case = tt := by
  cases inp with
  | response k j to w => exact absurd rfl (ha k j to w)
  | unmatched ty to w => exact absurd rfl (hu ty to w)
  | _ =>
    simp only [encodeStep] at h
    repeat (obtain ⟨_, -, h⟩ := bind_ok.1 h)
    cases pure_ok.1 h
    rfl

theorem query_no_fault [Runnable v] (s : State v) (i : Fin v.queries.length) (caller payload) (f : Fault) :
    (step v s (.query i caller payload)).outcome ≠ .halted (.fault f) := by
  obtain ⟨hl, hb, hs⟩ := Step.query_done s i caller payload
  rw [hs]
  obtain ⟨w, rfl, -⟩ | ⟨o, rfl, -⟩ := Step.done_inv hb <;> nofun

def SymInput.OfKind {shs : List (PendingShape v.event)} {n : Nat} (s : State v) (x : Input v) :
    SymInput L v shs n → Prop
  | .command i .. => ∃ c y, x = .command i c y
  | .query i .. => ∃ c y, x = .query i c y
  | .response k .. => ∃ to a, ∃ fx : Ty.dens shs[k].fields, x = .response to a ∧
      s.pending.find? (·.id == to) = some (shs[k].pending to fx)
  | .unmatched t .. => ∃ to y, x = .response to ⟨t, y⟩
  | .event i _ => ∃ y, x = .event i y
  | .clock _ => ∃ advance, x = .clock advance
  | .timer j _ => ∃ r, x = .timer r ∧ r.machine = j

/-- The input kind, variant left out (`InputKind.unsplit`), of every input the step can take that has a kind: none for
a response that matches no pending request, and for an event of a topic no one declares, which check refuses. -/
def SymInput.unsplitKind {shs : List (PendingShape v.event)} {n : Nat} : SymInput L v shs n → Option InputKind
  | .command i .. => some (.command (v.commands.get i).name none)
  | .query i .. => some (.query (v.queries.get i).name none)
  | .response k .. => some (.response shs[k].external shs[k].name none)
  | .unmatched .. => none
  | .event i _ => (v.subscriptions.get i).declaredBy.map fun o => .event o (v.subscriptions.get i).name none
  | .clock _ => some .clock
  | .timer j _ => some (.timer (v.machines.get j).name)

theorem inputKind_front (s : State v) (x : Input v) : inputKind v (s.front x) x = inputKind v s x := by
  cases x with
  | response to a =>
    cases hf : s.pending.find? (·.id == to) with
    | none => rw [Step.front_none hf]
    | some p => simp only [inputKind, hf, (Step.front_find (a := a) hf).1]
  | _ => rfl

theorem mem_proveInputs {shs : List (PendingShape v.event)} {n b : Nat} {inp : SymInput L v shs n}
    (h : inp ∈ proveInputs v shs n b) :
    (∃ i, inp = .command i (.var b) (.var (b + 1))) ∨
      (∃ (k : Fin shs.length) (j : Fin n), j.1 = 0 ∧ inp = .response k j (.var b) (.var (b + 1))) ∨
      (∃ i, inp = .event i (.var b)) ∨
      inp = .clock (.var b) ∨ ∃ j, inp = .timer j (.var b) := by
  simp only [proveInputs, mem_stepInputs, List.mem_filter, List.mem_finRange, true_and] at h
  obtain ⟨(((⟨i, rfl⟩ | ⟨k, j, rfl⟩) | ⟨i, rfl⟩) | rfl | ⟨j, -, rfl⟩), hat⟩ := h
  · exact .inl ⟨i, rfl⟩
  · exact .inr (.inl ⟨k, j, by simp [SymInput.atFirst] at hat; exact hat.1, rfl⟩)
  · exact .inr (.inr (.inl ⟨i, rfl⟩))
  · exact .inr (.inr (.inr (.inl rfl)))
  · exact .inr (.inr (.inr (.inr ⟨j, rfl⟩)))

/-- An input a prove step takes is of a kind the step's `unsplitKind` names. -/
theorem ofKind_unsplit {shs : List (PendingShape v.event)} {n b : Nat} {s : State v} {x : Input v} {K : InputKind}
    {inp : SymInput L v shs n} (hm : inp ∈ proveInputs v shs n b) (h : inp.OfKind s x) (hk : inputKind v s x = some K) :
    inp.unsplitKind = some K.unsplit := by
  rcases mem_proveInputs hm with ⟨i, rfl⟩ | ⟨k, j, -, rfl⟩ | ⟨i, rfl⟩ | rfl | ⟨j, rfl⟩
  · obtain ⟨_, _, rfl⟩ := h; cases hk; rfl
  · obtain ⟨_, _, _, rfl, hf⟩ := h
    simp only [inputKind, hf, Option.map_some, Option.some.injEq] at hk; subst hk; rfl
  · obtain ⟨_, rfl⟩ := h
    obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 hk
    simp only [SymInput.unsplitKind, ho, Option.map_some, InputKind.unsplit]
  · obtain ⟨_, rfl⟩ := h; cases hk; rfl
  · obtain ⟨_, rfl, hj⟩ := h; cases hk; simp [SymInput.unsplitKind, InputKind.unsplit, hj]

/-- Every input kind but a query's has a prove step that takes its inputs, where the layout holds a pending request
(`0 < n`) for a response's: prove asks no question of a query, whose step changes no state. -/
theorem inputKinds_covered {n b : Nat} {K : InputKind} (hK : K ∈ inputKinds v) (hq : ∀ q k, K ≠ .query q k)
    (hn : ∀ x a k, K = .response x a k → 0 < n) :
    ∃ inp ∈ proveInputs (L := L) v (shapes v) n b, inp.unsplitKind = some K.unsplit := by
  have mem (inp : SymInput L v (shapes v) n) (h : inp ∈ stepInputs v (shapes v) n b) (ha : inp.atFirst = true)
      (hr : inp.routed = true := by rfl) : inp ∈ proveInputs v (shapes v) n b := List.mem_filter.2 ⟨h, by simp [ha, hr]⟩
  simp only [inputKinds, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map] at hK
  rcases hK with ((((⟨x, hx, hk⟩ | ⟨q, -, hk⟩) | hk) | ⟨sb, hsb, o, ho, kv, -, rfl⟩) | rfl | ⟨j, hj, rfl⟩)
  · split at hk
    · rename_i ho
      obtain ⟨kv, -, rfl⟩ := List.mem_map.1 hk
      obtain ⟨i, rfl⟩ := List.get_of_mem hx
      exact ⟨.command i (.var b) (.var (b + 1)), mem _ (mem_stepInputs.2 (.inl (.inl (.inl ⟨i, List.mem_finRange i, rfl⟩))))
        rfl ho, rfl⟩
    · cases hk
  · split at hk
    · obtain ⟨kv, -, rfl⟩ := List.mem_map.1 hk; exact absurd rfl (hq _ _)
    · cases hk
  · obtain ⟨sh, hsh, kv, -, rfl⟩ := List.mem_flatMap.1 (mem_of_mem_dedupBy _ _ hk) |>.imp fun _ h => h.imp_right List.mem_map.1
    obtain ⟨k, rfl⟩ := List.get_of_mem hsh
    have h0 := hn _ _ _ rfl
    exact ⟨.response k ⟨0, h0⟩ (.var b) (.var (b + 1)), mem _ (mem_stepInputs.2 (.inl (.inl (.inr
      ⟨k, List.mem_finRange k, ⟨0, h0⟩, List.mem_finRange _, rfl⟩)))) rfl, rfl⟩
  · obtain ⟨i, rfl⟩ := List.get_of_mem hsb
    exact ⟨.event i (.var b), mem _ (mem_stepInputs.2 (.inl (.inr ⟨i, List.mem_finRange i, rfl⟩))) rfl,
      by simp only [SymInput.unsplitKind, Option.mem_toList.1 ho, Option.map_some, InputKind.unsplit]⟩
  · exact ⟨.clock (.var b), mem _ (mem_stepInputs.2 (.inr (.inl rfl))) rfl, rfl⟩
  · exact ⟨.timer j (.var b), mem _ (mem_stepInputs.2 (.inr (.inr ⟨j, hj, rfl⟩))) rfl, rfl⟩

theorem kindVariants_ne (t : Ty) : ∃ k, k ∈ kindVariants t := by
  unfold kindVariants
  split
  · rename_i h
    cases hv : variantsOf t with
    | nil => rw [hv] at h; simp at h
    | cons k _ => exact ⟨k, List.mem_cons_self⟩
  · exact ⟨none, List.mem_singleton_self _⟩

theorem responseKindVariants_ne (result : Ty) (rejection : Option Ty) : ∃ k, k ∈ responseKindVariants result rejection := by
  unfold responseKindVariants
  split
  · rename_i h
    obtain rfl : rejection = some Ty.never := by simpa using h
    exact ⟨some "Ok", by simp [kindVariants, variantsOf, responseTy, Ty.result, variantName]; exact ⟨0, by decide, _, rfl, rfl⟩⟩
  · exact kindVariants_ne _

/-- Every prove step takes inputs of a listed input kind, so a line per input kind leaves no step's answer out: prove
asks only about inputs an outside caller can send (`SymInput.routed`), and check lets no subscription go without a
declared topic. -/
theorem proveInputs_kinds (chk : Checked P v) {n b : Nat} {inp : SymInput L v (shapes v) n}
    (h : inp ∈ proveInputs v (shapes v) n b) : ∃ K ∈ inputKinds v, inp.unsplitKind = some K.unsplit := by
  have hr := (Bool.and_eq_true_iff.1 (List.mem_filter.1 h).2).2
  have hst := proveInputs_sub h
  simp only [inputKinds, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map]
  rcases mem_proveInputs h with ⟨i, rfl⟩ | ⟨k, j, -, rfl⟩ | ⟨i, rfl⟩ | rfl | ⟨j, rfl⟩
  · obtain ⟨kv, hkv⟩ := kindVariants_ne (v.commands.get i).payload
    simp only [SymInput.routed] at hr
    exact ⟨.command (v.commands.get i).name kv, .inl (.inl (.inl (.inl ⟨v.commands.get i, List.get_mem _ _,
      by simp only [hr, ite_true]; exact List.mem_map.2 ⟨kv, hkv, rfl⟩⟩))), rfl⟩
  · obtain ⟨kv, hkv⟩ := responseKindVariants_ne (shapes v)[k].result (shapes v)[k].rejection
    exact ⟨.response (shapes v)[k].external (shapes v)[k].name kv, .inl (.inl (.inr
      ((mem_dedupBy (fun _ _ => beq_iff_eq) _ _).2 (List.mem_flatMap.2 ⟨_, List.getElem_mem _, List.mem_map.2 ⟨kv, hkv, rfl⟩⟩)))), rfl⟩
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (chk.topicsDeclared _ (List.get_mem v.subscriptions i))
    obtain ⟨kv, hkv⟩ := kindVariants_ne (v.subscriptions.get i).event
    exact ⟨.event o (v.subscriptions.get i).name kv, .inl (.inr ⟨_, List.get_mem _ _, o, by simpa using ho, kv, hkv, rfl⟩),
      by simp only [SymInput.unsplitKind, ho, Option.map_some, InputKind.unsplit]⟩
  · exact ⟨.clock, .inr (.inl rfl), rfl⟩
  · have hj : j ∈ v.timed := by
      rcases mem_stepInputs.1 hst with (((⟨_, -, h⟩ | ⟨_, -, _, -, h⟩) | ⟨_, -, h⟩) | h | ⟨j', hj', h⟩) <;>
        first | (cases h; exact hj') | cases h
    exact ⟨.timer (v.machines.get j).name, .inr (.inr ⟨j, hj, rfl⟩), rfl⟩

def CoveredWith (L : Layout) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L P v (shapes v))
    (etys : List Ty) (ws : List Val) (inp : SymInput L v (shapes v) senv.nT) (s : State v) (x : Input v) : Prop :=
  ∃ (hc : v.caller.isStructureFree = true) (M : SolverModel),
    (∀ j (h : j < (stateTys v (shapes v) ++ inp.tys ++ etys).length),
      Sorted L (stateTys v (shapes v) ++ inp.tys ++ etys)[j] (M.vars j)) ∧
    LayoutSorted L (stateTys v (shapes v) ++ inp.tys ++ etys) M ∧
    (SymState.vars (L := L) (shs := shapes v) 0).decode M L = some s ∧ inp.decode M L hc = some x ∧
    (∀ t, encodeStep L P v senv (SymState.vars (L := L) 0) inp = .ok t → Holds M t.out.case) ∧
    ∀ j (h : j < ws.length), M.vars (stateWidth v + inp.tys.length + j) = ws[j]

abbrev Covered (L : Layout) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L P v (shapes v))
    (inp : SymInput L v (shapes v) senv.nT) (s : State v) (x : Input v) : Prop :=
  CoveredWith L P v senv [] [] inp s x

theorem covered_with [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v (shapes v)) {s : State v}
    (hkeys : Step.KeysOk s) (hs : Within L (shapes v) s) (x : Input v) {ivs : List Val}
    (hx : inputVals L chk.callerStructureFree x = some ivs) (etys : List Ty) (ws : List Val) (hws : Forall2 (Sorted L) etys ws)
    (hwv : Forall2 (InTypeSort L) etys ws) (hed : ∀ t ∈ etys, t.isStructureFree = true) :
    (∃ inp ∈ stepInputs (L := L) v (shapes v) senv.nT (stateWidth v), (s.front x = s → inp.atFirst = true) ∧
      inp.OfKind s x ∧ CoveredWith L P v senv etys ws inp s x) ∨
      (∀ f, (step v s x).outcome ≠ .halted (.fault f)) ∧ Step.begins s x = none ∧
        (step v s x).state = s ∧
        ((∃ i c y, x = .query i c y) ∨ ∃ w, step v s x = ⟨s, .halted (.notEnabled w), [], []⟩) := by
  obtain ⟨⟨pv, hpv, hsome⟩, -⟩ := hs
  obtain ⟨vals, hvals⟩ := Option.isSome_iff_exists.1 hsome
  have hlen : vals.length = stateWidth v := by
    obtain ⟨_, -, h⟩ := bind_some.1 hvals
    obtain ⟨_, -, h⟩ := bind_some.1 h
    obtain ⟨ws, hws, rfl⟩ := map_some.1 h
    rw [stateWidth_eq]; simp [embedMachines_length _ ws hws]
  let M := coverModel L ((vals ++ ivs) ++ ws)
  have hst : ∀ j (hj : j < vals.length), M.vars (0 + j) = vals[j] := fun j hj =>
    coverModel_vars (by rw [Nat.zero_add, List.getElem?_append_left (by simp; omega), List.getElem?_append_left hj,
      List.getElem?_eq_getElem hj])
  have hin : ∀ j (hj : j < ivs.length), M.vars (stateWidth v + j) = ivs[j] := fun j hj =>
    coverModel_vars (by rw [List.getElem?_append_left (by simp; omega), ← hlen, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj])
  have hext : ∀ j (hj : j < ws.length), M.vars (stateWidth v + ivs.length + j) = ws[j] := fun j hj =>
    coverModel_vars (by rw [List.getElem?_append_right (by simp; omega), List.length_append, hlen,
      Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj])
  have hS : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).decode M L = some s :=
    decode_embedState 0 s pv hpv (fun sm h => (hkeys sm h).2.1) vals hvals hst
  have hsorted := embedState_sorted hvals
  have hsrt := embedState_inTypeSort hvals
  have hc := chk.callerStructureFree
  have hStructureFree : ∀ inp ∈ stepInputs (L := L) v (shapes v) senv.nT (stateWidth v), ∀ t ∈ stateTys v (shapes v) ++ inp.tys ++ etys,
      t.isStructureFree = true := fun inp hin t ht => (List.mem_append.1 ht).elim
        (fun ht => (List.mem_append.1 ht).elim (stateTys_isStructureFree v t) (stepInputs_isStructureFree (L := L) hc hin t)) (hed t)
  cases x with
  | command i caller payload =>
    obtain ⟨c, hc', h⟩ := bind_some.1 hx
    obtain ⟨w, hw, rfl⟩ := map_some.1 h
    refine .inl ⟨.command i (.var (stateWidth v)) (.var (stateWidth v + 1)),
      by simp [mem_stepInputs], fun _ => rfl, ⟨_, _, rfl⟩, hc, M, forall2_sorted_vars (forall2_append (forall2_append hsorted ⟨sorted_of_embed hc', sorted_of_embed hw, trivial⟩) hws),
      layoutSorted_coverModel (forall2_append (forall2_append hsrt ⟨embedV_inTypeSort hc', embedV_inTypeSort hw, trivial⟩) hwv)
        (hStructureFree _ (by simp [mem_stepInputs])), hS, ?_, fun t ht => by rw [encodeStep_case_tt ht (by simp) (by simp)]; exact holds_tt,
      fun j hj => by simpa [SymInput.tys, SymInput.slots] using hext j hj⟩
    have h0 := hin 0 (by simp)
    have h1 := hin 1 (by simp)
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1
    simp [SymInput.decode, Term.denote, h0, h1, decode_embed _ _ _ hc', Ty.down_up]
    exact ⟨_, decode_embed _ _ _ hw, Ty.down_up _ _ _⟩
  | query i caller payload =>
    exact .inr ⟨fun f => query_no_fault s i caller payload f,
      Option.eq_none_iff_forall_ne_some.2 fun _ hb => (Step.begins_inv hb).elim,
      by obtain ⟨_, -, hs⟩ := Step.query_done s i caller payload; rw [hs], .inl ⟨_, _, _, rfl⟩⟩
  | event i value =>
    obtain ⟨w, hw, rfl⟩ := map_some.1 hx
    refine .inl ⟨.event i (.var (stateWidth v)), by simp [mem_stepInputs], fun _ => rfl, ⟨_, rfl⟩, hc, M,
      forall2_sorted_vars (forall2_append (forall2_append hsorted ⟨sorted_of_embed hw, trivial⟩) hws),
        layoutSorted_coverModel (forall2_append (forall2_append hsrt ⟨embedV_inTypeSort hw, trivial⟩) hwv) (hStructureFree _ (by simp [mem_stepInputs])), hS, ?_,
      fun t ht => by rw [encodeStep_case_tt ht (by simp) (by simp)]; exact holds_tt,
      fun j hj => by simpa [SymInput.tys, SymInput.slots] using hext j hj⟩
    have h0 := hin 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    simp [SymInput.decode, Term.denote, h0]
    exact ⟨_, decode_embed _ _ _ hw, Ty.down_up _ _ _⟩
  | clock advance =>
    cases hx
    refine .inl ⟨.clock (.var (stateWidth v)), by simp [mem_stepInputs], fun _ => rfl, ⟨_, rfl⟩, hc, M,
      forall2_sorted_vars (forall2_append (forall2_append hsorted ⟨⟨_, rfl⟩, trivial⟩) hws),
        layoutSorted_coverModel (forall2_append (forall2_append hsrt ⟨inTypeSort_int ⟨_, rfl⟩, trivial⟩) hwv)
          (hStructureFree _ (by simp [mem_stepInputs])), hS, ?_,
      fun t ht => by rw [encodeStep_case_tt ht (by simp) (by simp)]; exact holds_tt,
      fun j hj => by simpa [SymInput.tys, SymInput.slots] using hext j hj⟩
    have h0 := hin 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    simp [SymInput.decode, Term.denote, h0, natOf]
  | timer t =>
    obtain ⟨w, hw, rfl⟩ := map_some.1 hx
    by_cases htm : (v.machines.get t.machine).timers.isSome = false
    · have hm : (v.machines.get t.machine).timers = none := by simpa using htm
      have hst := Step.step_untimed s t hm
      refine .inr ⟨fun f => by rw [hst]; simp, Option.eq_none_iff_forall_ne_some.2 fun a hb => ?_, by rw [hst],
        .inr ⟨_, hst⟩⟩
      obtain ⟨_, _, -, hfire, -⟩ := Step.begins_inv hb
      rw [Step.fire_untimed _ t hm] at hfire; cases hfire
    have hmem : (SymInput.timer t.machine (.var (stateWidth v)) :
        SymInput L v (shapes v) senv.nT) ∈ stepInputs (L := L) v (shapes v) senv.nT (stateWidth v) := by
      simp only [mem_stepInputs, ServiceV.timed, List.mem_filter]
      exact .inr (.inr ⟨t.machine, by simpa [Option.isSome_iff_ne_none] using htm, rfl⟩)
    refine .inl ⟨.timer t.machine (.var (stateWidth v)), hmem, fun _ => rfl,
      ⟨_, rfl, rfl⟩, hc, M,
      forall2_sorted_vars (forall2_append (forall2_append hsorted ⟨sorted_of_embed hw, trivial⟩) hws),
        layoutSorted_coverModel (forall2_append (forall2_append hsrt ⟨embedV_inTypeSort hw, trivial⟩)
          hwv) (hStructureFree _ hmem), hS, ?_,
      fun t ht => by rw [encodeStep_case_tt ht (by simp) (by simp)]; exact holds_tt,
      fun j hj => by simpa [SymInput.tys, SymInput.slots] using hext j hj⟩
    have h0 := hin 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at h0
    simp [SymInput.decode, Term.denote, h0]
    exact ⟨_, decode_embed _ _ _ hw, by erw [Ty.down_up]⟩
  | response to a =>
    obtain ⟨t, value⟩ := a
    simp only [inputVals] at hx
    split at hx
    · rename_i htd
      obtain ⟨w, hw, rfl⟩ := map_some.1 hx
      cases hf : s.pending.find? (·.id == to) with
      | none =>
        have hst := Step.step_unmatched (value := value) fun p h => by rw [hf] at h; cases h
        refine .inr ⟨fun f => by rw [hst]; nofun, Option.eq_none_iff_forall_ne_some.2 fun _ hb => ?_, by rw [hst],
          .inr ⟨.unmatched, hst⟩⟩
        obtain ⟨p, _, hp, -, -⟩ := Step.begins_inv hb
        rw [hf] at hp; cases hp
      | some p =>
        cases hsame : Ty.same t (responseTy p.request.result p.request.rejection) with
        | none =>
          have hst := Step.step_unmatched (value := value) fun p' h => by rw [hf] at h; cases h; exact hsame
          refine .inr ⟨fun f => by rw [hst]; nofun, Option.eq_none_iff_forall_ne_some.2 fun _ hb => ?_, by rw [hst],
            .inr ⟨.unmatched, hst⟩⟩
          obtain ⟨p', h, hp, -, -⟩ := Step.begins_inv hb
          rw [hf] at hp
          cases hp
          subst h
          rw [Ty_same_rfl] at hsame
          cases hsame
        | some e =>
          obtain ⟨he⟩ := e
          have h0 := hin 0 (by simp)
          have h1 := hin 1 (by simp)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.add_zero] at h0 h1
          have hto : (Term.var (s := .int) (stateWidth v)).denote M = .int (Int.ofNat to) := by simp [Term.denote, h0]
          have hfirst : ∃ (k : Fin (shapes v).length) (j : Fin senv.nT),
              (s.front (.response to ⟨t, value⟩) = s → j.1 = 0) ∧
              (∃ fx : Ty.dens (shapes v)[k].fields, p = (shapes v)[k].pending to fx) ∧
              Holds M (Term.and (pendingSlotAt L (shapes v) (L.dtOf (pendingTable (shapes v))) senv.dtT j (SymState.vars (L := L) (v := v) (shs := shapes v) 0).pending).flag
                (.and (.eq (pendingSlotAt L (shapes v) (L.dtOf (pendingTable (shapes v))) senv.dtT j (SymState.vars (L := L) (v := v) (shs := shapes v) 0).pending).id
                  (.var (stateWidth v)))
                  (.is senv.dP k ((⟨senv.dP, senv.nP, senv.hPE⟩ : Found L (pendingEntry (shapes v))).view
                    (pendingSlotAt L (shapes v) (L.dtOf (pendingTable (shapes v))) senv.dtT j (SymState.vars (L := L) (v := v) (shs := shapes v) 0).pending).entry)))) := by
            by_cases hfr : s.front (.response to ⟨t, value⟩) = s
            · have hps : s.pending = p :: s.pending.filter (·.id != to) := by
                have := congrArg State.pending hfr
                simp only [State.front, State.frontPending, hf] at this
                exact this.symm
              rw [← hpv] at hps
              cases hl : pv.1 with
              | nil => simp [PendingVal.list, pendingList, hl] at hps
              | cons e rest =>
                simp only [PendingVal.list, pendingList, hl, List.map_cons, List.cons.injEq] at hps
                have hpe : pendingOf (shapes v) e.1 e.2 = p := hps.1
                have hid : e.1 = to := by
                  rw [← pendingOf_id (shapes v) e.1 e.2, hpe]; exact (by simpa using List.find?_some hf : p.id = to)
                obtain ⟨r, -, hv1⟩ := bind_some.1 hvals
                obtain ⟨pw, hpw, hv2⟩ := bind_some.1 hv1
                obtain ⟨ms, -, hv3⟩ := map_some.1 hv2
                have hden : (SymState.vars (L := L) (v := v) (shs := shapes v) 0).pending.denote M = pw := by
                  subst hv3
                  have := hst StateField.pending.index (by simpa using Nat.lt_add_right _ (StateField.index_lt .pending))
                  simp only [SymState.vars, Term.denote, Nat.zero_add] at this ⊢
                  rw [this]; rfl
                obtain ⟨k, j, hj, ⟨fx, hfx⟩, hhit⟩ :=
                  response_hit_front senv.toStepEnv hl hpw hden (by rw [hto, hid])
                rw [hpe, hid] at hfx
                exact ⟨k, j, fun _ => hj, ⟨fx, hfx⟩, hhit⟩
            · obtain ⟨k, j, hfx, hhit⟩ := response_hit s to (decode_state hS).pending hto senv.toStepEnv hf
              exact ⟨k, j, fun h => absurd h hfr, hfx, hhit⟩
          obtain ⟨k, j, hj0, ⟨fx, rfl⟩, hhit⟩ := hfirst
          change t = responseTy (shapes v)[k].result (shapes v)[k].rejection at he
          subst he
          refine .inl ⟨.response k j (.var (stateWidth v)) (.var (stateWidth v + 1)),
            by simp [mem_stepInputs], fun h => by simp [SymInput.atFirst, hj0 h], ⟨_, _, fx, rfl, hf⟩, hc, M,
            forall2_sorted_vars (forall2_append (forall2_append hsorted ⟨⟨_, rfl⟩, sorted_of_embed hw, trivial⟩) hws),
            layoutSorted_coverModel (forall2_append (forall2_append hsrt ⟨inTypeSort_int ⟨_, rfl⟩, embedV_inTypeSort hw, trivial⟩) hwv)
              (hStructureFree _ (by simp [mem_stepInputs])), hS, ?_,
            fun t ht => by rw [encodeStep_response_case ht]; exact hhit,
            fun j hj => by simpa [SymInput.tys, SymInput.slots] using hext j hj⟩
          simp [SymInput.decode, Term.denote, decodeResponse, h0, h1, natOf]
          exact ⟨htd, _, decode_embed _ _ _ hw, Ty.down_up _ _ _⟩
    · cases hx

theorem covered [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v (shapes v)) {s : State v}
    (hkeys : Step.KeysOk s) (hs : Within L (shapes v) s) (x : Input v) {ivs : List Val}
    (hx : inputVals L chk.callerStructureFree x = some ivs) :
    (∃ inp ∈ stepInputs (L := L) v (shapes v) senv.nT (stateWidth v), Covered L P v senv inp s x) ∨
      (∀ f, (step v s x).outcome ≠ .halted (.fault f)) ∧ Step.begins s x = none ∧
        (step v s x).state = s ∧
        ((∃ i c y, x = .query i c y) ∨ ∃ w, step v s x = ⟨s, .halted (.notEnabled w), [], []⟩) := by
  rcases covered_with chk senv hkeys hs x hx [] [] trivial trivial (by simp) with ⟨inp, hmem, -, -, hcov⟩ | h
  · exact .inl ⟨inp, hmem, hcov⟩
  · exact .inr h

theorem stepFits_front [Runnable v] {s : State v} {x : Input v} : StepFits L P v (s.front x) x ↔ StepFits L P v s x := by
  obtain ⟨hr, hm, hn, -, -⟩ := Step.front_fields s x
  unfold StepFits
  rw [hr, hm, hn]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  cases x with
  | response to a =>
    cases hf : s.pending.find? (·.id == to) with
    | none => rw [Step.front_none hf]
    | some p =>
      obtain ⟨hf', hfl⟩ := Step.front_find (a := a) hf
      have hs : (s.front (.response to a)).filterPending (·.id != to) = s.filterPending (·.id != to) := by
        obtain ⟨hr, hm, hn, hfr, hni⟩ := Step.front_fields s (.response to a)
        simp only [State.filterPending, hfl, hr, hm, hn, hfr, hni]
      simp only [stepFits, hf, hf', Option.some.injEq, forall_eq', responseFits, hs]
  | _ => rfl

theorem alt_front [Runnable v] {s : State v} {x : Input v} (hfr : s.front x ≠ s)
    (h : (∀ f, (step v (s.front x) x).outcome ≠ .halted (.fault f)) ∧ Step.begins (s.front x) x = none ∧
      (step v (s.front x) x).state = s.front x ∧
      ((∃ i c y, x = .query i c y) ∨ ∃ w, step v (s.front x) x = ⟨s.front x, .halted (.notEnabled w), [], []⟩)) :
    (∀ f, (step v s x).outcome ≠ .halted (.fault f)) ∧ Step.begins s x = none ∧ (step v s x).state = s ∧
      ((∃ i c y, x = .query i c y) ∨ ∃ w, step v s x = ⟨s, .halted (.notEnabled w), [], []⟩) := by
  obtain ⟨h1, h2, -, h4⟩ := h
  have ho := (Step.step_front s x).1
  rcases h4 with ⟨i, c, y, rfl⟩ | ⟨w, hw⟩
  · exact absurd rfl hfr
  · have hr := Step.step_notEnabled (ho.symm.trans (congrArg Stepped.outcome hw))
    exact ⟨fun f => ho ▸ h1 f, Step.begins_front.symm.trans h2, by rw [hr], .inr ⟨w, hr⟩⟩

theorem covered_front_with [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v (shapes v))
    {s : State v} (hkeys : Step.KeysOk s) (hs : Within L (shapes v) s) (x : Input v) {ivs : List Val}
    (hx : inputVals L chk.callerStructureFree x = some ivs) (etys : List Ty) (ws : List Val) (hws : Forall2 (Sorted L) etys ws)
    (hwv : Forall2 (InTypeSort L) etys ws) (hed : ∀ t ∈ etys, t.isStructureFree = true) :
    (∃ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v), inp.OfKind (s.front x) x ∧
      CoveredWith L P v senv etys ws inp (s.front x) x) ∨
      ((∀ f, (step v s x).outcome ≠ .halted (.fault f)) ∧ Step.begins s x = none ∧
        (step v s x).state = s ∧
        ((∃ i c y, x = .query i c y) ∨ ∃ w, step v s x = ⟨s, .halted (.notEnabled w), [], []⟩)) ∨
      ∃ i c y, x = .command i c y ∧ hasOutside (v.commands.get i).callers = false := by
  have own {inp : SymInput L v (shapes v) senv.nT} {s' : State v} (hk : inp.OfKind s' x) (hr : inp.routed = false) :
      ∃ i c y, x = .command i c y ∧ hasOutside (v.commands.get i).callers = false := by
    cases inp with
    | command i _ _ => obtain ⟨c, y, rfl⟩ := hk; exact ⟨i, c, y, rfl, hr⟩
    | _ => simp [SymInput.routed] at hr
  by_cases hfr : s.front x = s
  · rcases covered_with chk senv hkeys hs x hx etys ws hws hwv hed with ⟨inp, hmem, hat, hk, hcov⟩ | h
    · cases hr : inp.routed
      · exact .inr (.inr (own hk hr))
      · exact .inl ⟨inp, List.mem_filter.2 ⟨hmem, by simp [hat hfr, hr]⟩, by rw [hfr]; exact ⟨hk, hcov⟩⟩
    · exact .inr (.inl h)
  · obtain ⟨hr, hm, -⟩ := Step.front_fields s x
    rcases covered_with chk senv (Step.KeysOk.congr hkeys hm hr) (within_front hs x) x hx etys ws hws hwv hed with
      ⟨inp, hmem, hat, hk, hcov⟩ | h
    · cases hr : inp.routed
      · exact .inr (.inr (own hk hr))
      · exact .inl ⟨inp, List.mem_filter.2 ⟨hmem, by simp [hat (Step.front_front s x), hr]⟩, hk, hcov⟩
    · exact .inr (.inl (alt_front hfr h))

theorem covered_front [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v (shapes v)) {s : State v}
    (hkeys : Step.KeysOk s) (hs : Within L (shapes v) s) (x : Input v) {ivs : List Val}
    (hx : inputVals L chk.callerStructureFree x = some ivs) :
    (∃ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v), inp.OfKind (s.front x) x ∧
      Covered L P v senv inp (s.front x) x) ∨
      ((∀ f, (step v s x).outcome ≠ .halted (.fault f)) ∧ Step.begins s x = none ∧
        (step v s x).state = s ∧
        ((∃ i c y, x = .query i c y) ∨ ∃ w, step v s x = ⟨s, .halted (.notEnabled w), [], []⟩)) ∨
      ∃ i c y, x = .command i c y ∧ hasOutside (v.commands.get i).callers = false := by
  exact covered_front_with chk senv hkeys hs x hx [] [] trivial trivial (by simp)

structure ReachedAt (L : Layout) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L P v (shapes v))
    (inp : SymInput L v (shapes v) senv.nT) (M : SolverModel) (s : State v) (x : Input v) : Prop where
  caller : v.caller.isStructureFree = true
  state : (SymState.vars (L := L) (shs := shapes v) 0).decode M L = some s
  input : inp.decode M L caller = some x
  case : ∀ t, encodeStep L P v senv (SymState.vars (L := L) 0) inp = .ok t → Holds M t.out.case
  inv : Step.PendingInv P s
  supp : Step.StateBelowCounter s
  keys : Step.KeysOk s
  held : Step.invariants s = []
  bounded : L.written.state s = true
  inBounds : L.written.input x = true
  unsat : ∀ q : TypedScript, q.tys = stateTys v (shapes v) ++ inp.tys → L.datatypes? = some q.datatypes →
    q.tys.mapM L.sort? = some q.vars → Unsat L q → ∃ c ∈ q.script.asserts, ¬ Holds M c

theorem ReachedAt.ask {inp : SymInput L v (shapes v) senv.nT} {M : SolverModel} {s : State v} {x : Input v}
    (r : ReachedAt L P v senv inp M s x) {a : StepAsk L v inp.stepKind} (ha : stepAsk L P v senv coded inp = .ok a)
    {X : List (Term .bool)} (hu : Unsat L (a.script X)) : ∃ c ∈ (a.script X).script.asserts, ¬ Holds M c :=
  r.unsat _ (stepAsk_ok ha).tys (stepAsk_ok ha).dts (stepAsk_ok ha).vars hu

theorem reached_kind [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v (shapes v)) {s : State v}
    (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hheld : Step.invariants s = []) (hkeys : Step.KeysOk s)
    (hs : Within L (shapes v) s) (x : Input v) {ivs : List Val} (hx : inputVals L chk.callerStructureFree x = some ivs)
    (hxb : L.written.input x = true) :
    (∃ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v), ∃ M, ReachedAt L P v senv inp M (s.front x) x) ∨
      ((∀ f, (step v s x).outcome ≠ .halted (.fault f)) ∧ Step.begins s x = none ∧
        (step v s x).state = s ∧
        ((∃ i c y, x = .query i c y) ∨ ∃ w, step v s x = ⟨s, .halted (.notEnabled w), [], []⟩)) ∨
      ∃ i c y, x = .command i c y ∧ hasOutside (v.commands.get i).callers = false := by
  refine (covered_front chk senv hkeys hs x hx).imp_left fun ⟨inp, hmem, _, hc, M, hM, hsel, hS, hxd, hcase, _⟩ => ?_
  simp only [List.append_nil] at hM hsel
  obtain ⟨hr, hm, -⟩ := Step.front_fields s x
  exact ⟨inp, hmem, M, hc, hS, hxd, hcase, Step.front_inv hinv x, Step.front_supp hsupp x, Step.KeysOk.congr hkeys hm hr,
    by rw [Step.front_invariants]; exact hheld, by simpa [Written.state, hr, hm] using hs.2, hxb,
    fun q ht hd hv hu => hu.noModel_at ht hd hv M (fun n h => varSorted_of_sorted (hM n h)) hsel⟩

def FaultLine (L : Layout) (P : List AnySite) (v : ServiceV) (senv : ServiceEnv L P v (shapes v))
    (coded : StateCoded L v) (g : FaultTarget) (F : Prop) (inp : SymInput L v (shapes v) senv.nT) : Prop :=
  (∃ gs qs, questions L P v senv coded inp = .ok (gs, qs) ∧
    ∀ q ∈ qs, (∃ g', q.target = some g' ∧ g' = g) → Unsat L q.ask ∨ q.goalFalse = true) ∧
    BoundLine L P v senv coded F inp

theorem kind_fault [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v (shapes v)) (g : FaultTarget) (f : Fault)
    (hf : g.covers f = true) {s : State v} (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hkeys : Step.KeysOk s)
    (hheld : Step.invariants s = []) (hsb : L.written.state s = true) (x : Input v) (hxb : L.written.input x = true)
    (inp : SymInput L v (shapes v) senv.nT)
    (hq : FaultLine L P v senv coded g (StepFits L P v s x) inp) (hcov : Covered L P v senv inp (s.front x) x) :
    (step v s x).outcome ≠ .halted (.fault f) := by
  obtain ⟨⟨gs, qs, hqs, htg⟩, a, ha, hor⟩ := hq
  obtain ⟨hc, M, hM, hsel, hS, hxd, hcase, -⟩ := hcov
  simp only [List.append_nil] at hM hsel
  have hno : ∀ q ∈ qs, Unsat L q.ask ∨ q.goalFalse = true → ∃ a ∈ q.script.asserts, ¬ Holds M a := fun q hq' hu =>
    hu.elim (fun hu => hu.noModel_at (questions_tys L P v senv hqs q hq') (questions_dts L P v senv hqs q hq')
      (questions_vars L P v senv hqs q hq') M (fun n h => varSorted_of_sorted (hM n h)) hsel)
      (fun hd => questions_goalFalse L P v senv hqs q hq' hd M)
  obtain ⟨hr, hm, -⟩ := Step.front_fields s x
  rw [← (Step.step_front _ x).1]
  refine question_fault chk senv inp hqs ha hS (Step.front_inv hinv x) (Step.front_supp hsupp x)
    (Step.KeysOk.congr hkeys hm hr) (by rw [Step.front_invariants]; exact hheld) hxd hcase
    (by simpa [Written.state, hr, hm] using hsb) hxb ?_ g f hf
    fun q hq' hg => hno q hq' (htg q hq' hg)
  rcases hor with hb | hfit
  · exact .inl (hb.noModel_at ((stepAsk_ok ha).tys) ((stepAsk_ok ha).dts)
      ((stepAsk_ok ha).vars) M (fun n h => varSorted_of_sorted (hM n h)) hsel)
  · exact .inr (stepFits_front.2 hfit)

theorem run_state [Runnable v] (chk : Checked P v) (he : v.Equivariant) (hinit : Step.invariants (Step.State.init v) = [])
    (is : List (Input v)) (hvalid : Step.ValidRun (Step.State.init v) is) :
    Step.PendingInv P (run v (Step.State.init v) is).1 ∧ Step.StateBelowCounter (run v (Step.State.init v) is).1 ∧
      Step.KeysOk (run v (Step.State.init v) is).1 ∧ Step.invariants (run v (Step.State.init v) is).1 = [] := by
  have hord : ∀ m ∈ v.machines, m.key.ordered = true := fun m hm => (chk.keys m hm).2
  exact ⟨run_inv chk.sites chk.reach _ Step.init_inv is,
    Step.run_supp he chk.sites chk.reach _ Step.init_inv (Step.init_supp he) is hvalid,
    run_keys _ (Step.init_keys hord chk.idle) is, Tazuna.Ir.run_invariants _ is hinit⟩

theorem fault_sound [Runnable v] (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L P v (shapes v))
    (g : FaultTarget) (f : Fault) (hf : g.covers f = true) (hinit : Step.invariants (Step.State.init v) = [])
    (is : List (Input v)) (hvalid : Step.ValidRun (Step.State.init v) is) (x : Input v)
    (hq : ∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v),
      FaultLine L P v senv coded g (StepFits L P v (run v (Step.State.init v) is).1 x) inp)
    (hs : Within L (shapes v) (run v (Step.State.init v) is).1) (hx : (inputVals L chk.callerStructureFree x).isSome)
    (hxb : L.written.input x = true) :
    (step v (run v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f) := by
  obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 hx
  obtain ⟨hinv, hsupp, hkeys, hheld⟩ := run_state chk he hinit is hvalid
  rcases covered_front chk senv hkeys hs x hivs with ⟨inp, hmem, -, hcov⟩ | h | ⟨i, c, y, rfl, ho⟩
  · exact kind_fault chk senv g f hf hinv hsupp hkeys hheld hs.2 x hxb inp (hq inp hmem) hcov
  · exact h.1 f
  · rw [step_command_own _ _ _ _ ho]; nofun

end

end Tazuna.Smt
