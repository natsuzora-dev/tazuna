import Tazuna.Smt.CheckedState
import Tazuna.Smt.PendingEntry
import Tazuna.Smt.Response

/-! The states whose collections stay within given item counts, and that a layout with those counts has their values. -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {T : Signatures} {L : Layout T}

theorem embedsMem_of_rel : (ts : List Ty) → (x : Ty.dens T ts) → (vals : List Val) →
    (f : (t : Ty) → t ∈ ts → t.den T → Option Val) → (∀ t (h : t ∈ ts) y z, RelV L t y z → (f t h y).isSome) →
    RelVs L ts x vals → (embedsMem ts x f).isSome
  | [], _, _, _, _, _ => rfl
  | t :: ts, (x, xs), _, f, hf, ⟨w, ws, _, hw, hws⟩ => by
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hf t List.mem_cons_self x w hw)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
      (embedsMem_of_rel ts xs ws _ (fun u h => hf u (List.mem_cons_of_mem _ h)) hws)
    simp [embedsMem, ha, hb]

theorem embedAltsMem_of_rel (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → (x : Ty.alts T vs) → (z : Val) →
    (f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → t.den T → Option Val) →
    (∀ a (ha : a ∈ vs) t (h : t ∈ a.tys) y w, RelV L t y w → (f a ha t h y).isSome) →
    RelAlts L d k vs x z → (embedAltsMem d k vs x f).isSome
  | _, [], x, _, _, _, _ => nomatch x
  | k, a :: _, .inl x, _, f, hf, ⟨vals, _, hr⟩ => by
    simp only [embedAltsMem, Option.isSome_map]
    exact embedsMem_of_rel a.tys x vals _ (hf a List.mem_cons_self) hr
  | k, _ :: vs, .inr y, z, f, hf, hr => by
    simp only [embedAltsMem]
    exact embedAltsMem_of_rel d (k + 1) vs y z _ (fun b hb => hf b (List.mem_cons_of_mem _ hb)) hr

theorem embed_of_relV : (t : Ty) → t.embeddable T = true → (x : t.den T) → (z : Val) → RelV L t x z →
    (embedV L t x).isSome
  | .int, _, _, _, _ | .str, _, _, _, _ | .point _, _, _, _, _ | .span, _, _, _, _ | .bool, _, _, _, _ => by simp [embedV]
  | .dsl k a, he, _, _, _ => by
    simp only [Ty.embeddable_dsl, beq_iff_eq] at he; subst he; simp [embedV]
  | .id, _, _, _, h => by
    obtain ⟨d, n, hf, _⟩ := (RelWith_id L).1 h
    simp [embedV, hf]
  | .adt i a, he, x, z, h => by
    obtain ⟨d, n, hf, hr⟩ := (RelWith_adt L).1 h
    simp only [embedV, hf]
    exact embedAltsMem_of_rel d 0 _ (Adt.toAlts x) z _
      (fun b hb t ht y w hw => embed_of_relV t (Ty.embeddable_adt.1 he b hb t ht) y w hw) hr
  | .tuple ts, he, x, _, h => by
    obtain ⟨d, n, vals, hf, _, hr⟩ := (RelWith_tuple L).1 h
    simp only [embedV, hf, Option.isSome_map]
    exact embedsMem_of_rel ts x vals _ (fun t ht y w hw => embed_of_relV t (Ty.embeddable_tuple.1 he t ht) y w hw) hr
  | .list t, he, xs, _, h => by
    obtain ⟨d, n, dt, sv, hl, hn, _, _, h2⟩ := (RelWith_list L).1 h
    have he' : t.embeddable T = true := by simpa [Ty.embeddable] using he
    simp only [embedV, hl]
    refine (bind_fill_isSome (fun x => (embedV L t x).map ([·])) xs n _ (slotsVal d dt)).2 ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨_, -, z, rfl, hz⟩ := forall2_mem_left h2 x hx
      simpa using embed_of_relV t he' x z hz
    · have := forall2_length h2; have := occupied_length_le sv; omega
  | .bag t, he, xs, _, h => by
    obtain ⟨d, n, dt, sv, hl, hn, _, _, ys, hys, h2⟩ := (RelWith_bag L).1 h
    have he' : t.embeddable T = true := by simpa [Ty.embeddable] using he
    simp only [embedV, hl]
    refine (bind_fill_isSome (fun x => (embedV L t x).map ([·])) xs n _ (slotsVal d dt)).2 ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨_, -, z, rfl, hz⟩ := forall2_mem_left h2 x (hys.mem_iff.2 hx)
      simpa using embed_of_relV t he' x z hz
    · have := forall2_length h2; have := occupied_length_le sv; have := hys.length_eq; omega
  | .table k w, he, x, _, h => by
    obtain ⟨d, n, dt, sv, hl, hn, _, _, ys, hys, h2⟩ := (RelWith_table L).1 h
    simp only [Ty.embeddable_table, Bool.and_eq_true] at he
    simp only [embedV, hl]
    refine (bind_fill_isSome (fun e => (embedV L k e.1).bind fun a => (embedV L w e.2).map fun b => [a, b]) x.1 n _
      (slotsVal d dt)).2 ⟨fun e hx => ?_, ?_⟩
    · obtain ⟨_, -, zk, zv, rfl, hzk, hzv⟩ := forall2_mem_left h2 e (hys.mem_iff.2 hx)
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (embed_of_relV k he.1 e.1 zk hzk)
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (embed_of_relV w he.2 e.2 zv hzv)
      simp [ha, hb]
    · have := forall2_length h2; have := occupied_length_le sv; have := hys.length_eq; omega
  | .fn .., he, _, _, _ | .param _, he, _, _, _ => by simp [Ty.embeddable] at he
termination_by t => t.size T

end

variable {T : Program}

def _root_.Tazuna.Ir.Ensures.Fits {T : Signatures} {i o : Ty} (S : Ty → Nat) : {j : Option Ty} → Ensures (Fun T) i o j → Prop
  | _, .command => True
  | _, .query f => FitsV S (.tuple f.Γ) f.env

/-- What the request captured, its payload and its requester's key fit the counts `S`. -/
def _root_.Tazuna.Ir.Step.Pending.Fits {T : Signatures} {e : Ty} (S : Ty → Nat) (p : Step.Pending T e) : Prop :=
  (match p.requester with
    | .machine _ k => FitsV S k.1 k.2
    | .reaction _ => True) ∧
  FitsV S p.request.payload p.request.value ∧
  p.request.ensures.Fits S ∧
  FitsV S (.tuple p.request.onResponse.Γ) p.request.onResponse.env

/-- Every collection the state holds has at most the items `S` gives its type, no more requests are pending than `S`
gives them, and what `w` bounds is within it. -/
structure Within {v : ServiceV T} (S : Ty → Nat) (w : Written) (s : State v) : Prop where
  data : FitsV S v.data s.data
  machines : MachinesFit S s.machines
  requests : ∀ p ∈ s.pending, p.Fits S
  slots : s.pending.length ≤ S pendingTable
  written : w.state s = true

/-- Every collection the input holds has at most the items `S` gives its type. A query's are not looked at, as prove asks nothing
about its step. -/
def _root_.Tazuna.Ir.Input.Fits {v : ServiceV T} (S : Ty → Nat) : Input v → Prop
  | .command i caller payload => FitsV S v.caller caller ∧ FitsV S (v.commands.get i).payload payload
  | .response _ ⟨t, value⟩ => FitsV S t value
  | .event i value => FitsV S (v.subscriptions.get i).event value
  | .timer t => FitsV S (v.machines.get t.machine).key t.key
  | .query .. | .clock _ => True

section
variable {S : Ty → Nat} {ds : List (String × ExternalHandle)} {e : Ty}

theorem pending_fits (sh : PendingShape T ds e) (id : Nat) (fx : Ty.dens T sh.fields) :
    (sh.pending id fx).Fits S ↔ FitsVs S sh.fields fx := by
  obtain ⟨y, rfl⟩ : ∃ y, fx = Ty.up (.tuple sh.fields) sh.fields_isStructureFree y := ⟨Ty.down (.tuple sh.fields) sh.fields_isStructureFree fx, (Ty.up_down (.tuple sh.fields) _ fx).symm⟩
  refine Iff.trans ?_ (FitsV_tuple.symm.trans ((FitsV_up _ _ y).trans FitsV_tuple)).symm
  obtain ⟨⟨⟨h, i, o, j, ens, f, hi⟩, x, hx⟩, r⟩ := sh
  simp only [PendingShape.pending]
  erw [Ty.down_up]
  obtain ⟨kv, value, ens', env, _⟩ := y
  refine and_congr ?_ (and_congr .rfl (and_congr ?_ (and_iff_left trivial).symm))
  · cases r with
    | machine => exact Iff.trans (and_iff_left trivial).symm (FitsV_tuple (ts := [_]) (x := kv)).symm
    | reaction => exact ⟨fun _ => FitsV_tuple.2 trivial, fun _ => trivial⟩
  · cases ens with
    | command => exact ⟨fun _ => FitsV_tuple.2 trivial, fun _ => trivial⟩
    | query => exact .rfl

theorem relVs_of_embeds {L : Layout T} : (ts : List Ty) → {x : Ty.dens T ts} → (embedVs L ts x).isSome → ∃ vals, RelVs L ts x vals
  | [], _, _ => ⟨[], rfl⟩
  | t :: ts, (x, xs), h => by
    simp only [embedVs, embedsMem] at h
    cases hx : embedV L t x with
    | none => simp [hx] at h
    | some w =>
      obtain ⟨ws, hws⟩ := relVs_of_embeds (L := L) ts (x := xs) (by simpa [embedVs, hx] using h)
      exact ⟨w :: ws, w, ws, rfl, embed_rel t x w hx, hws⟩

theorem fits_iff_rel {L : Layout T} {D : Dsl → List Ty → Prop} {ts : List Ty}
    (h : ∀ t ∈ ts, LayoutTypes.HasWith L D T t ∧ t.embeddable T = true) {fx : Ty.dens T ts} :
    FitsVs L.count ts fx ↔ ∃ vals, RelVs L ts fx vals :=
  (embedVs_iff (L := L.toLayoutTypes) ts fx fun t ht y => embed_iff t (h t ht).1 (h t ht).2 y).symm.trans
    ⟨relVs_of_embeds ts, fun ⟨vals, hr⟩ => embedsMem_of_rel ts fx vals _ (fun t ht y w hw => embed_of_relV t (h t ht).2 y w hw) hr⟩

theorem relAlts_of_fits {L : Layout T} {d id : Nat} : (shs : List (PendingShape T ds e)) → (k : Nat) →
    (∀ sh ∈ shs, ∀ fx, (sh.pending id fx).Fits L.count → ∃ vals, RelVs L sh.fields fx vals) →
    (x : Ty.alts T (pendingAlts k shs)) → (pendingOf shs id x).Fits L.count → ∃ w, RelAlts L d k (pendingAlts k shs) x w
  | _ :: _, _, h, .inl fx, hf => by
    obtain ⟨vals, hr⟩ := h _ List.mem_cons_self _ hf
    exact ⟨_, vals, rfl, hr⟩
  | _ :: shs, k, h, .inr y, hf => relAlts_of_fits shs (k + 1) (fun sh hsh => h sh (List.mem_cons_of_mem _ hsh)) y hf

variable {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v}

theorem pendingTys_embeddable (coded : StateCoded L lf) {sh : PendingShape T v.declared v.event} (hsh : sh ∈ lf.shapes) :
    ∀ t ∈ sh.fields, LayoutTypes.HasWith L (LayoutTypes.HasDsl L.requests.fields L lf.table) T t ∧ t.embeddable T = true := by
  intro t ht
  have hm : t ∈ pendingTys v := List.mem_flatMap.2 ⟨sh, lf.shapes_eq ▸ hsh, ht⟩
  refine ⟨?_, ((stateTysOk_iff.1 coded.ok).2.2.1 t hm).1⟩
  have he := (LayoutTypes.HasWith_adt.1 (LayoutTypes.HasWith_table.1 (coded.has pendingTable (by simp [stepTys]))).2.1).1
  obtain ⟨a, ha, hta⟩ := exists_pendingAlts (k := 0) hsh
  have h := he a (lf.altsAt ▸ ha) t (hta ▸ ht)
  exact (LayoutTypes.HasWith_push lf.decl t (lf.pending_within hm)).1
    (lf.toPush (motive := fun T' => LayoutTypes.HasWith L _ T'.toTypeTable t) h)

theorem entry_fits (coded : StateCoded L lf) (id : Nat) (y : pendingEntry.den lf.table) :
    (embedV L pendingEntry y).isSome ↔ (pendingOf lf.shapes id (lf.entry y)).Fits L.count := by
  have hf := fun sh (hsh : sh ∈ lf.shapes) fx => fits_iff_rel (fx := fx) (pendingTys_embeddable coded hsh)
  constructor
  · intro h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨d, n, -, hr⟩ := (lf.relV_entry y w).1 (embed_rel _ _ _ hw)
    obtain ⟨j, sh, fx, vals, hj, -, hr, hp⟩ := relAlts_pending id lf.shapes 0 (lf.entry y) w hr
    rw [hp, pending_fits]
    exact (hf sh (List.mem_of_getElem? hj) fx).2 ⟨vals, hr⟩
  · intro h
    obtain ⟨⟨d, n⟩, hd⟩ : ∃ x, L.find? pendingEntry = some x :=
      Option.isSome_iff_exists.1 (LayoutTypes.HasWith_adt.1 (LayoutTypes.HasWith_table.1 (coded.has pendingTable (by simp [stepTys]))).2.1).2
    obtain ⟨w, hw⟩ := relAlts_of_fits (d := d) lf.shapes 0 (fun sh hsh fx h => (hf sh hsh fx).1 ((pending_fits sh id fx).1 h)) _ h
    exact embed_of_relV _ (lf.entry_embeddable fun t ht => ((stateTysOk_iff.1 coded.ok).2.2.1 t ht).1) y w
      ((lf.relV_entry y w).2 ⟨d, n, hd, hw⟩)

theorem embedPending_iff (coded : StateCoded L lf) (pv : PendingVal lf) :
    (embedPending L pv).isSome ↔ (pendingList lf pv).length ≤ L.count pendingTable ∧ ∀ p ∈ pendingList lf pv, p.Fits L.count := by
  have hh := coded.has pendingTable (by simp [stepTys])
  have he := lf.entry_embeddable fun t ht => ((stateTysOk_iff.1 coded.ok).2.2.1 t ht).1
  refine (embed_iff pendingTable hh (embeddable_pending he) pv).trans (FitsV_table.trans ?_)
  unfold pendingList
  rw [List.length_map]
  refine and_congr_right fun _ => Iff.trans (forall_congr' fun e => imp_congr_right fun _ => ?_) List.forall_mem_map.symm
  exact (and_iff_right (by simp only [FitsV])).trans
    ((embed_iff pendingEntry (LayoutTypes.HasWith_table.1 hh).2.1 he e.2).symm.trans (entry_fits coded e.1 e.2))

/-- A state's values are in the layout where its collections fit the layout's counts. -/
theorem embedState_iff (coded : StateCoded L lf) {s : State v} {pv : PendingVal lf} (hpv : pendingList lf pv = s.pending) :
    (embedState L s pv).isSome ↔ FitsV L.count v.data s.data ∧ MachinesFit L.count s.machines ∧
      (∀ p ∈ s.pending, p.Fits L.count) ∧ s.pending.length ≤ L.count pendingTable := by
  obtain ⟨⟨her, -⟩, hms, -⟩ := stateTysOk_iff.1 coded.ok
  have e1 := (embed_iff (T := T) v.data (lf.has_state data_mem_stateTys (coded.has _ (by simp [stepTys]))) her
    (Ty.up _ v.data_isStructureFree s.data)).trans (FitsV_up ..)
  have e2 := embedPending_iff coded pv
  rw [hpv, and_comm] at e2
  have e3 := embedMachines_iff s.machines fun m hm =>
    ⟨lf.has_state (table_mem_stateTys hm) (coded.has _ (table_mem_stepTys hm)), (hms m hm).1⟩
  rw [← e1, ← e2, ← e3]
  simp only [embedState]
  cases embedV L v.data (Ty.up _ v.data_isStructureFree s.data) <;>
    cases embedPending L pv <;> cases embedMachines L s.machines <;> simp

end

end Tazuna.Smt
