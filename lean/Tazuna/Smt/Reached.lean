import Tazuna.Smt.Cover
import Tazuna.Semantics.Rename

/-! Each state a run reaches has terms in the layout. -/

namespace Tazuna.Smt

open Tazuna.Ir

variable {T : Program}

section
variable {L : Layout T} 

theorem instEntries_instOf {d e : Ty} (m : MachineV T d e) (l : List (m.key.den0 T × m.state.den0 T)) :
    instEntries m (l.map fun (k, x) => instOf m k x) = l := by
  simp only [instEntries, List.map_map]
  exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id l)

theorem machinesFit_of_rel {X : TermTable} {M : SolverModel} {D : Dsl → List Ty → Prop} {v : ServiceV T} :
    {ms : List (MachineV T v.data v.event)} → (xs : PerMachine (fun m => Tm (L.sort m.table)) ms) → (sms : Step.Machines ms) →
    (∀ m ∈ ms, LayoutTypes.HasWith L D T m.table ∧ m.table.embeddable T = true) → MachinesRel X M L ms xs sms → MachinesFit L.count sms
  | [], .nil, .nil, _, _ => trivial
  | m :: _, .cons _ xs, .cons _ sms, he, h => by
    simp only [MachinesRel] at h
    obtain ⟨⟨tbl, hr, rfl⟩, hrest⟩ := h
    have hm := he m List.mem_cons_self
    refine ⟨?_, machinesFit_of_rel xs sms (fun m' h => he m' (List.mem_cons_of_mem _ h)) hrest⟩
    obtain ⟨h1, h2⟩ := FitsV_table.1 ((FitsV_up m.table m.table_isStructureFree tbl).1
      ((embed_iff m.table hm.1 hm.2 _).1 (embed_of_relV _ hm.2 _ _ hr)))
    have hp : tbl.1.Perm (m.tableOf (instancesIn m tbl)).1 := by
      have hs := ((List.mergeSort_perm (tbl.1.map fun (k, x) => instOf m k x) (keyLE m)).map fun i => (i.key, i.state)).symm
      have hi := instEntries_instOf m tbl.1
      simp only [instEntries] at hi hs ⊢
      exact (List.Perm.of_eq hi.symm).trans hs
    exact FitsV_table.2 ⟨hp.length_eq ▸ h1, fun e he => h2 e (hp.mem_iff.2 he)⟩

variable {v : ServiceV T} {M : SolverModel}

theorem within_of_rel {X : TermTable} {v : ServiceV T} {lf : LayoutFacts v} (coded : StateCoded L lf) {s : State v} {wr wp : Val}
    {xs : PerMachine (fun m => Tm (L.sort m.table)) v.machines}
    (hr : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data) wr) (hp : PendingRel L lf wp s.pending)
    (hm : MachinesRel X M L v.machines xs s.machines) (hb : L.written.state s = true) : Within L.count L.written s := by
  obtain ⟨tbl, htbl, hperm⟩ := hp
  obtain ⟨⟨her, -⟩, hms, hep, -⟩ := stateTysOk_iff.1 coded.ok
  obtain ⟨hl, hf⟩ := (embedPending_iff coded tbl).1 (embed_of_relV _
    (embeddable_pending (lf.entry_embeddable fun t ht => (hep t ht).1)) _ _ htbl)
  exact {
    data := (FitsV_up ..).1 ((embed_iff v.data (lf.has_state data_mem_stateTys (coded.has _ (by simp [stepTys]))) her _).1
      (embed_of_relV _ her _ _ hr))
    machines := machinesFit_of_rel xs s.machines (fun m h =>
      ⟨lf.has_state (table_mem_stateTys h) (coded.has _ (table_mem_stepTys h)), (hms m h).1⟩) hm
    requests := fun p hp => hf p (hperm.mem_iff.2 hp)
    slots := hperm.length_eq ▸ hl
    written := hb }

theorem within_finished {X : TermTable} {v : ServiceV T} {lf : LayoutFacts v} (coded : StateCoded L lf) {fo : FinishOut L v lf} {s0 : State v}
    {a : Step.Acc v} {r : Stepped v} (h : Finished X M L lf fo s0 a r) (h0 : Within L.count L.written s0) :
    Within L.count L.written r.state := by
  obtain ⟨-, h⟩ := h
  split at h
  · subst h; exact h0
  · split at h
    · subst h; exact h0
    · obtain ⟨e, he'⟩ := h
      rw [he'.result]
      exact within_of_rel coded he'.data he'.pending he'.machines (by simpa [Written.state, EndVals.result] using he'.bounded)

theorem within_stepRel {X : TermTable} {v : ServiceV T} {lf : LayoutFacts v} (coded : StateCoded L lf) {k : StepKind v} {out : StepOut L v lf k} {s : State v}
    {x : Input v} {r : Stepped v} (h : out.Rel X M L lf s x r) (hs : Within L.count L.written s) : Within L.count L.written r.state := by
  have hf : ∀ k, Within L.count L.written ({ s with fresh := k } : State v) := fun _ => ⟨hs.data, hs.machines, hs.requests, hs.slots, hs.written⟩
  cases out <;> cases x <;> simp only [StepOut.Rel, CommandOut.Rel, ResponseOut.Rel, ClockOut.Rel] at h
  · obtain ⟨-, h⟩ := h
    split at h
    · split at h
      · subst h; exact hf _
      · split at h
        · split at h
          · subst h; exact hf _
          · exact within_finished coded h (hf _)
        · rw [h.1]; exact hf _
    · subst h; exact hf _
  · rw [h.1]; exact hs
  · split at h
    · exact within_finished coded h ⟨hs.data, hs.machines, hs.requests, hs.slots, hs.written⟩
    · subst h; exact hs
  · exact within_finished coded h.2 hs
  · split at h
    · split at h
      · exact within_finished coded h ⟨hs.data, hs.machines, hs.requests, hs.slots, hs.written⟩
      · subst h; exact hs
    · subst h; exact hs
  · split at h
    · split at h
      · exact within_finished coded h hs
      · subst h; exact hs
    · subst h; exact hs

theorem pending_shape {v : ServiceV T} {s : State v} (hs : Step.PendingInv s) {p : Step.Pending T v.event}
    (hp : p ∈ s.pending) : ∃ sh ∈ shapes v, p.request.result = sh.result ∧ p.request.rejection = sh.rejection := by
  obtain ⟨x, hx⟩ := hs p hp
  obtain ⟨sh, hsh, fx, h⟩ := pendingOf_mem (shapes v) p.id x
  exact ⟨sh, hsh, by rw [← hx, h]; exact ⟨rfl, rfl⟩⟩

end

def collAtLeast (L : LayoutTypes) (u : Ty) (items : List Ty) : Option Nat → Bool
  | some n => match L.coll? u items with
    | some (_, k, _) => decide (n ≤ k)
    | none => false
  | none => false

def fitsAll (L : LayoutTypes) (T : TypeTable) (n : Option Nat) : Ty → Bool
  | .int | .str | .point _ | .span | .bool => true
  | .id => (L.find? .id).isSome
  | .dsl k _ => k == .fresh
  | .adt i a => (L.find? (.adt i a)).isSome &&
      (TypeDecl.altsAt T i a).attach.all fun ⟨b, _⟩ => b.tys.attach.all fun ⟨t, _⟩ => fitsAll L T n t
  | .tuple ts => (L.find? (.tuple ts)).isSome && ts.attach.all fun ⟨t, _⟩ => fitsAll L T n t
  | .list t => collAtLeast L (.list t) [t] n && fitsAll L T n t
  | .bag t => collAtLeast L (.bag t) [t] n && fitsAll L T n t
  | .table k w => collAtLeast L (.table k w) [k, w] n && fitsAll L T n k && fitsAll L T n w
  | .fn .. | .param _ => false
termination_by t => t.size T

theorem fitsAll_adt {T : TypeTable} {L : LayoutTypes} {n : Option Nat} {m : TypeName} {a : List Ty} :
    fitsAll L T n (.adt m a) = ((L.find? (.adt m a)).isSome &&
      (TypeDecl.altsAt T m a).all fun b => b.tys.all (fitsAll L T n)) := by
  rw [fitsAll]; simp

theorem fitsAll_tuple {T : TypeTable} {L : LayoutTypes} {n : Option Nat} {ts : List Ty} :
    fitsAll L T n (.tuple ts) = ((L.find? (.tuple ts)).isSome && ts.all (fitsAll L T n)) := by
  rw [fitsAll]; simp

section
variable {T : Signatures} {L : Layout T}

theorem collAtLeast_some {u : Ty} {items : List Ty} {n : Option Nat} (h : collAtLeast L u items n = true) :
    ∃ m d k dt, n = some m ∧ L.coll? u items = some (d, k, dt) ∧ m ≤ k := by
  unfold collAtLeast at h
  split at h
  · split at h
    · rename_i m _ d k dt hc; exact ⟨m, d, k, dt, rfl, hc, of_decide_eq_true h⟩
    · cases h
  · cases h

theorem fill_of_items {α : Type} {g : α → Option (List Val)} {xs : List α} {n k : Nat} {item : List Val}
    {f : List (Bool × List Val) → Val} (hg : ∀ x ∈ xs, (g x).isSome) (hl : Written.le (some n) xs.length = true)
    (hk : n ≤ k) : (((xs.mapM g).bind (fillSlots k item)).map f).isSome := by
  simp only [Written.le, decide_eq_true_eq] at hl
  exact (bind_fill_isSome g xs k item f).2 ⟨hg, by omega⟩

theorem embedsMem_of_fits {n : Option Nat} : (ts : List Ty) → (h : (Ty.tuple ts).isStructureFree T = true) →
    (y : (Ty.tuple ts).den0 T) → (f : (t : Ty) → t ∈ ts → t.den T → Option Val) →
    (∀ t (m : t ∈ ts) (ht : t.isStructureFree T = true) (z : t.den0 T), Ty.maxItemsOk n t z = true →
      (f t m (Ty.up t ht z)).isSome) →
    Ty.maxItemsOks n ts y = true → (embedsMem ts (Ty.up (.tuple ts) h y) f).isSome
  | [], _, _, _, _, _ => rfl
  | t :: ts, h, (x, xs), f, hf, hy => by
    simp only [Dens.all, Bool.and_eq_true] at hy
    have ht : t.isStructureFree T = true := (Bool.and_eq_true _ _ ▸ h).1
    have hts : (Ty.tuple ts).isStructureFree T = true := (Bool.and_eq_true _ _ ▸ h).2
    erw [Ty.up_tuple t ts h ht hts]
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (hf t List.mem_cons_self ht x hy.1)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
      (embedsMem_of_fits ts hts xs _ (fun u m => hf u (List.mem_cons_of_mem _ m)) hy.2)
    simp [embedsMem, ha, hb]

theorem embedAltsMem_of_fits {n : Option Nat} (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) →
    (h : Ty.isStructureFreess T vs = true) → (y : (Ty.semAltsWith Dsl.base T vs).1) →
    (f : (a : Alt Ty) → a ∈ vs → (t : Ty) → t ∈ a.tys → t.den T → Option Val) →
    (∀ a (ha : a ∈ vs) t (m : t ∈ a.tys) (ht : t.isStructureFree T = true) (z : t.den0 T), Ty.maxItemsOk n t z = true →
      (f a ha t m (Ty.up t ht z)).isSome) →
    Ty.maxItemsOkAlts n vs y = true → (embedAltsMem d k vs (Ty.upAlts vs h y) f).isSome
  | _, [], _, y, _, _, _ => nomatch y
  | k, a :: vs, h, .inl x, f, hf, hy => by
    have ha : (Ty.tuple a.tys).isStructureFree T = true := by
      rw [Ty.isStructureFreess_cons, Bool.and_eq_true] at h; exact h.1
    rw [Ty.upAlts_inl a vs h ha x]
    simp only [embedAltsMem, Option.isSome_map]
    exact embedsMem_of_fits a.tys ha x _ (hf a List.mem_cons_self) hy
  | k, a :: vs, h, .inr y, f, hf, hy => by
    have hvs : Ty.isStructureFreess T vs = true := by
      rw [Ty.isStructureFreess_cons, Bool.and_eq_true] at h; exact h.2
    rw [Ty.upAlts_inr a vs h hvs y]
    simp only [embedAltsMem]
    exact embedAltsMem_of_fits d (k + 1) vs hvs y _ (fun b hb => hf b (List.mem_cons_of_mem _ hb)) hy

theorem embed_of_fitsAll (n : Option Nat) : (t : Ty) → fitsAll L T n t = true → (h : t.isStructureFree T = true) → (y : t.den0 T) →
    Ty.maxItemsOk n t y = true → (embedV (T := T) L t (Ty.up t h y)).isSome
  | .int, _, _, _, _ | .str, _, _, _, _ | .point _, _, _, _, _ | .span, _, _, _, _ | .bool, _, _, _, _ => by
    simp [embedV]
  | .id, hf, _, _, _ => by
    rw [fitsAll] at hf
    obtain ⟨⟨d, n⟩, hf⟩ := Option.isSome_iff_exists.1 hf
    simp [embedV, hf]
  | .dsl k a, hf, _, _, _ => by
    rw [fitsAll, beq_iff_eq] at hf; subst hf; simp [embedV]
  | .adt i a, hf, h, y, hy => by
    rw [fitsAll_adt, Bool.and_eq_true] at hf
    obtain ⟨⟨d, m⟩, hd⟩ := Option.isSome_iff_exists.1 hf.1
    rw [Ty.maxItemsOk_adt] at hy
    rw [Ty.up_adt i a h y]
    simp only [embedV, hd, Adt.toAlts_ofAlts]
    exact embedAltsMem_of_fits d 0 _ _ (Adt.toAlts y) _ (fun b hb t ht hs z hz => embed_of_fitsAll n t
      (List.all_eq_true.1 (List.all_eq_true.1 hf.2 b hb) t ht) hs z hz) hy
  | .tuple ts, hf, h, y, hy => by
    rw [fitsAll_tuple, Bool.and_eq_true] at hf
    obtain ⟨⟨d, m⟩, hd⟩ := Option.isSome_iff_exists.1 hf.1
    rw [Ty.maxItemsOk_tuple] at hy
    simp only [embedV, hd, Option.isSome_map]
    exact embedsMem_of_fits ts h y _ (fun t ht hs z hz => embed_of_fitsAll n t (List.all_eq_true.1 hf.2 t ht) hs z hz) hy
  | .list t, hf, h, xs, hy => by
    rw [fitsAll, Bool.and_eq_true] at hf
    obtain ⟨m, d, k, dt, rfl, hc, hmk⟩ := collAtLeast_some hf.1
    have ht : t.isStructureFree T = true := by simpa using h
    simp only [Ty.maxItemsOk, Bool.and_eq_true] at hy
    have hy2 : ∀ y ∈ (show List (t.den0 T) from xs), Ty.maxItemsOk (some m) t y = true := List.all_eq_true.1 hy.2
    simp only [embedV, hc]
    erw [Ty.up_list t h ht]
    exact fill_of_items (fun x hx => by
      obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hx
      simpa using embed_of_fitsAll (some m) t hf.2 ht y (hy2 y hy')) (by erw [List.length_map]; exact hy.1) hmk
  | .bag t, hf, h, xs, hy => by
    rw [fitsAll, Bool.and_eq_true] at hf
    obtain ⟨m, d, k, dt, rfl, hc, hmk⟩ := collAtLeast_some hf.1
    have ht : t.isStructureFree T = true := by simpa using h
    simp only [Ty.maxItemsOk, Bool.and_eq_true] at hy
    have hy2 : ∀ y ∈ (show List (t.den0 T) from xs), Ty.maxItemsOk (some m) t y = true := List.all_eq_true.1 hy.2
    simp only [embedV, hc]
    erw [Ty.up_bag t h ht]
    exact fill_of_items (fun x hx => by
      obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hx
      simpa using embed_of_fitsAll (some m) t hf.2 ht y (hy2 y hy')) (by erw [List.length_map]; exact hy.1) hmk
  | .table k w, hf, h, x, hy => by
    rw [fitsAll, Bool.and_eq_true, Bool.and_eq_true] at hf
    obtain ⟨m, d, k', dt, rfl, hc, hmk⟩ := collAtLeast_some hf.1.1
    have hkw : k.isStructureFree T = true ∧ w.isStructureFree T = true := by simpa using h
    simp only [Ty.maxItemsOk, Bool.and_eq_true, List.all_eq_true] at hy
    simp only [embedV, hc, Ty.up_table k w h hkw.1 hkw.2]
    exact fill_of_items (fun e he => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (embed_of_fitsAll (some m) k hf.1.2 hkw.1 p.1 (hy.2 p hp).1)
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (embed_of_fitsAll (some m) w hf.2 hkw.2 p.2 (hy.2 p hp).2)
      simp [ha, hb]) (by simpa using hy.1) hmk
  | .fn .., hf, _, _, _ | .param _, hf, _, _, _ => by rw [fitsAll] at hf; cases hf
termination_by t => t.size T


end

def inputsFit (L : Layout T) {v : ServiceV T} (lf : LayoutFacts v) : Bool :=
  (inputTys lf).all fun t => t.isStructureFree T && fitsAll L T L.written.maxItems t

def noPending {v : ServiceV T} (lf : LayoutFacts v) : PendingVal lf := ⟨[], List.Pairwise.nil⟩

def initFits (L : Layout T) {v : ServiceV T} (lf : LayoutFacts v) : Bool :=
  (embedState L (Step.State.init v) (noPending lf)).isSome && L.written.state (Step.State.init v)

section
variable {L : Layout T} {v : ServiceV T} {lf : LayoutFacts v}
    {coded : StateCoded L lf}

theorem within_init (coded : StateCoded L lf) (h : initFits L lf = true) : Within L.count L.written (Step.State.init v) := by
  simp only [initFits, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := (embedState_iff coded (s := Step.State.init v) rfl).1 h.1
  exact ⟨h1, h2, h3, h4, h.2⟩

theorem inputTy_fits (chk : Checked v) (coded : StateCoded L lf) {t : Ty} (ht : t ∈ inputTys lf) (h : t.isStructureFree T = true) (y : t.den0 T) :
    (embedV (T := T) L t (Ty.up t h y)).isSome ↔ FitsV L.count t y :=
  (embed_iff t (coded.inputs t ht) (inputTys_embeddable chk t ht) _).trans (FitsV_up ..)

theorem shape_inputTy {sh : PendingShape T v.declared v.event} (hsh : sh ∈ shapes v) : responseTy sh.result sh.rejection ∈ inputTys lf :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun sh => responseTy sh.result sh.rejection) (lf.shapes_eq ▸ hsh))))

/-- A response has the type a shape of the service's requests asks for, or it answers no request. -/
theorem response_shape [Runnable v] {s : State v} (hk : Step.Kept s) (to : Nat) (a : WireVal T) :
    (∃ sh ∈ shapes v, a.1 = responseTy sh.result sh.rejection) ∨ step v s (.response to a) = ⟨s, .halted (.notEnabled .unmatched), [], []⟩ := by
  obtain ⟨t, value⟩ := a
  cases hf : s.pending.find? (·.id == to) with
  | none => exact .inr (Step.step_unmatched fun p h => by rw [hf] at h; cases h)
  | some p =>
    cases hsame : Ty.same t (responseTy p.request.result p.request.rejection) with
    | none => exact .inr (Step.step_unmatched fun p' h => by rw [hf] at h; cases h; exact hsame)
    | some e =>
      obtain ⟨rfl⟩ := e
      obtain ⟨sh, hsh, ho, hr⟩ := pending_shape hk.pending (List.mem_of_find?_eq_some hf)
      exact .inl ⟨sh, hsh, congr (congrArg responseTy ho) hr⟩

theorem response_inputTy [Runnable v] {s : State v} (hk : Step.Kept s) (to : Nat) (a : WireVal T) :
    a.1 ∈ inputTys lf ∨ step v s (.response to a) = ⟨s, .halted (.notEnabled .unmatched), [], []⟩ :=
  (response_shape hk to a).imp_left fun ⟨_, hsh, e⟩ => e ▸ shape_inputTy hsh

/-- An input whose collections are within the layout's counts has its values in the layout, or answers no request. -/
theorem inputVals_of_fits [Runnable v] (chk : Checked v) (coded : StateCoded L lf) {s : State v} (hk : Step.Kept s) {x : Input v}
    (hx : x.Fits L.count) : (inputVals L chk.callerStructureFree x).isSome ∨ step v s x = ⟨s, .halted (.notEnabled .unmatched), [], []⟩ := by
  have hfit : ∀ t ∈ inputTys lf, ∀ (h : t.isStructureFree T = true) (y : t.den0 T), FitsV L.count t y →
      ∃ w, embedV (T := T) L t (Ty.up t h y) = some w := fun t ht h y hy =>
    Option.isSome_iff_exists.1 ((inputTy_fits chk coded ht h y).2 hy)
  cases x with
  | command i caller payload =>
    obtain ⟨c, hc⟩ := hfit v.caller (by simp [inputTys]) chk.callerStructureFree caller hx.1
    obtain ⟨w, hw⟩ := hfit _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_iff_get.2 ⟨i, rfl⟩))))))
      (v.commands.get i).payload_isStructureFree payload hx.2
    exact .inl (by simp only [inputVals, hc, Option.bind_some, hw, Option.map_some, Option.isSome_some])
  | response to a =>
    refine (response_inputTy (lf := lf) hk to a).imp_left fun ht => ?_
    have hs := isStructureFree_of_embeddable _ (inputTys_embeddable chk a.1 ht)
    obtain ⟨w, hw⟩ := hfit a.1 ht hs a.2 hx
    simp [inputVals, hs, hw]
  | event i value =>
    obtain ⟨w, hw⟩ := hfit _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_iff_get.2 ⟨i, rfl⟩))))
      (v.subscriptions.get i).event_isStructureFree value hx
    exact .inl (by simp only [inputVals, hw, Option.map_some, Option.isSome_some])
  | timer t =>
    obtain ⟨w, hw⟩ := hfit _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_iff_get.2 ⟨t.machine, rfl⟩)))
      (v.machines.get t.machine).key_isStructureFree t.key hx
    exact .inl (by simp only [inputVals, hw, Option.map_some, Option.isSome_some])
  | query => exact .inl rfl
  | clock => exact .inl rfl

/-- The converse of `inputVals_of_fits`. -/
theorem fits_of_inputVals [Runnable v] (chk : Checked v) (coded : StateCoded L lf) {s : State v} (hk : Step.Kept s) {x : Input v}
    (hx : (inputVals L chk.callerStructureFree x).isSome) : x.Fits L.count ∨ step v s x = ⟨s, .halted (.notEnabled .unmatched), [], []⟩ := by
  have hfit : ∀ t ∈ inputTys lf, ∀ (h : t.isStructureFree T = true) (y : t.den0 T) w, embedV (T := T) L t (Ty.up t h y) = some w → FitsV L.count t y :=
    fun t ht h y w hw => (inputTy_fits chk coded ht h y).1 (Option.isSome_iff_exists.2 ⟨w, hw⟩)
  obtain ⟨_, hx⟩ := Option.isSome_iff_exists.1 hx
  cases x with
  | command i caller payload =>
    simp only [inputVals, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
    obtain ⟨_, hc, _, hw, -⟩ := hx
    exact .inl ⟨hfit v.caller (by simp [inputTys]) _ _ _ hc, hfit _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_iff_get.2 ⟨i, rfl⟩)))))) _ _ _ hw⟩
  | response to a =>
    refine (response_inputTy (lf := lf) hk to a).imp_left fun ht => ?_
    have hs := isStructureFree_of_embeddable _ (inputTys_embeddable chk a.1 ht)
    simp only [inputVals, hs, ↓reduceDIte, Option.map_eq_some_iff] at hx
    obtain ⟨_, hw, -⟩ := hx
    exact hfit a.1 ht hs a.2 _ hw
  | event i value =>
    obtain ⟨_, hw, -⟩ := Option.map_eq_some_iff.1 hx
    exact .inl (hfit _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_iff_get.2 ⟨i, rfl⟩)))) _ _ _ hw)
  | timer t =>
    obtain ⟨_, hw, -⟩ := Option.map_eq_some_iff.1 hx
    exact .inl (hfit _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_iff_get.2 ⟨t.machine, rfl⟩))) _ _ _ hw)
  | query => exact .inl trivial
  | clock => exact .inl trivial

theorem inputs_fit [Runnable v] (chk : Checked v) (coded : StateCoded L lf) (hin : inputsFit L lf = true) {s : State v}
    (hk : Step.Kept s) (x : Input v) (hxb : L.written.input x = true) :
    x.Fits L.count ∨ step v s x = ⟨s, .halted (.notEnabled .unmatched), [], []⟩ := by
  have hfit : ∀ t ∈ inputTys lf, ∀ y : t.den0 T, Ty.maxItemsOk L.written.maxItems t y = true → FitsV L.count t y := fun t ht y hy => by
    obtain ⟨h, hf⟩ : t.isStructureFree T = true ∧ fitsAll L T L.written.maxItems t = true := by
      simpa only [Bool.and_eq_true] using List.all_eq_true.1 hin t ht
    exact (inputTy_fits chk coded ht h y).1 (embed_of_fitsAll (T := T) _ t hf h y hy)
  cases x with
  | command i caller payload =>
    simp only [Written.input, Bool.and_eq_true] at hxb
    exact .inl ⟨hfit v.caller (by simp [inputTys]) caller hxb.1, hfit _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_iff_get.2 ⟨i, rfl⟩)))))) payload hxb.2⟩
  | response to a => exact (response_inputTy (lf := lf) hk to a).imp_left fun ht => hfit a.1 ht a.2 hxb
  | event i value => exact .inl (hfit _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_iff_get.2 ⟨i, rfl⟩)))) value hxb)
  | timer t => exact .inl (hfit _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_iff_get.2 ⟨t.machine, rfl⟩))) t.key hxb)
  | query | clock => exact .inl trivial

end

end Tazuna.Smt
