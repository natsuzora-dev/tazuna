import Tazuna.Smt.Cover
import Tazuna.Semantics.Rename

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

open Tazuna.Ir

section
variable {L : Layout} {P : List (AnySite T)}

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
    have he' : t.embeddable T = true := by simpa [Ty.embeddable, Ty.sorted] using he
    simp only [embedV, hl]
    refine (bind_fill_isSome (fun x => (embedV L t x).map ([·])) xs n _ (slotsVal d dt)).2 ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨_, -, z, rfl, hz⟩ := forall2_mem_left h2 x hx
      simpa using embed_of_relV t he' x z hz
    · have := forall2_length h2; have := occupied_length_le sv; omega
  | .bag t, he, xs, _, h => by
    obtain ⟨d, n, dt, sv, hl, hn, _, _, ys, hys, h2⟩ := (RelWith_bag L).1 h
    have he' : t.embeddable T = true := by simpa [Ty.embeddable, Ty.sorted] using he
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
  | .fn .., he, _, _, _ | .param _, he, _, _, _ => by simp [Ty.embeddable, Ty.sorted] at he
termination_by t => t.size T

theorem instEntries_instOf {d e : Ty} (m : MachineV T d e) (l : List (m.key.den0 T × m.state.den0 T)) :
    instEntries m (l.map fun (k, x) => instOf m k x) = l := by
  simp only [instEntries, List.map_map]
  exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id l)

theorem embedMachines_of_rel {M : SolverModel} {v : ServiceV T} :
    {ms : List (MachineV T v.data v.event)} → (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (sms : Step.Machines ms) →
    (∀ m ∈ ms, m.table.embeddable T = true) → MachinesRel M L ms xs sms → (embedMachines L sms).isSome
  | [], .nil, .nil, _, _ => rfl
  | m :: _, .cons _ xs, .cons _ sms, he, h => by
    simp only [MachinesRel] at h
    obtain ⟨⟨tbl, hr, rfl⟩, hrest⟩ := h
    simp only [embedMachines]
    have e1 : (Ty.up (T := T) _ m.table_isStructureFree tbl).1 =
        tbl.1.map fun p => (Ty.up (T := T) _ m.key_isStructureFree p.1, Ty.up _ m.state_isStructureFree p.2) :=
      Ty.up_table (T := T) m.key m.state m.table_isStructureFree m.key_isStructureFree m.state_isStructureFree tbl
    have e2 : (Ty.up (T := T) _ m.table_isStructureFree (m.tableOf (instancesIn m tbl))).1 =
        (m.tableOf (instancesIn m tbl)).1.map fun p => (Ty.up (T := T) _ m.key_isStructureFree p.1, Ty.up _ m.state_isStructureFree p.2) :=
      Ty.up_table (T := T) m.key m.state m.table_isStructureFree m.key_isStructureFree m.state_isStructureFree _
    have h1 : (embedV (T := T) L m.table (Ty.up _ m.table_isStructureFree (m.tableOf (instancesIn m tbl)))).isSome := by
      refine embed_table_perm (k := m.key) (w := m.state) ?_ (embed_of_relV _ (he m (by simp)) _ _ hr)
      rw [e1, e2]
      refine List.Perm.map _ ?_
      simp only [MachineV.tableOf, instancesIn, instancesOf]
      have := ((List.mergeSort_perm (tbl.1.map fun (k, x) => instOf m k x) (keyLE m)).map
        fun i => (i.key, i.state)).symm
      have hi := instEntries_instOf m tbl.1
      simp only [instEntries] at hi this ⊢
      exact (List.Perm.of_eq hi.symm).trans this
    have h2 := embedMachines_of_rel xs sms (fun m' h => he m' (by simp [h])) hrest
    revert h1 h2
    cases embedV L m.table (Ty.up _ m.table_isStructureFree (m.tableOf (instancesIn m tbl))) <;>
      cases embedMachines L sms <;> simp

variable {v : ServiceV T} {M : SolverModel}

theorem within_congr {v : ServiceV T} {lf : LayoutFacts v} {s s' : State v} (h : Within L lf s)
    (hr : s'.data = s.data) (hp : s'.pending = s.pending) (hm : s'.machines = s.machines) : Within L lf s' := by
  obtain ⟨⟨pv, hpv, hsome⟩, hb⟩ := h
  refine ⟨⟨pv, hpv.trans hp.symm, ?_⟩, by simpa [Written.state, hr, hm] using hb⟩
  revert hsome
  simp only [embedState, hr, hm]
  cases embedV L v.data (Ty.up _ v.data_isStructureFree s.data) <;> cases embedPending L pv <;>
    cases embedMachines L s.machines <;> simp

structure Embeddable (v : ServiceV T) (lf : LayoutFacts v) : Prop where
  data : v.data.embeddable T = true
  pending : (pendingTable T).embeddable (layoutTable v) = true
  machines : ∀ m ∈ v.machines, m.table.embeddable T = true

theorem _root_.Tazuna.Ir.Checked.embeddable {lf : LayoutFacts v} {P : List (AnySite T)} (chk : Checked P v) :
    Embeddable v lf := by
  obtain ⟨⟨her, -⟩, hms, hep, -⟩ := stateTysOk_iff.1 chk.stateTysOk
  exact ⟨her, embeddable_pending (lf.entry_embeddable fun t ht => (hep t ht).1), fun m hm => (hms m hm).1⟩

theorem within_of_rel {v : ServiceV T} {lf : LayoutFacts v} (he : Embeddable v lf) {s : State v} {wr wp : Val}
    {xs : PerMachine (fun m => Term (L.sort m.table)) v.machines}
    (hr : RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree s.data) wr) (hp : PendingRel L lf wp s.pending)
    (hm : MachinesRel M L v.machines xs s.machines) (hb : L.written.state s = true) : Within L lf s := by
  obtain ⟨tbl, htbl, hperm⟩ := hp
  obtain ⟨l', hl', heq⟩ := perm_map_inv hperm.symm (l := tbl.1) rfl
  refine ⟨⟨⟨l', keysUnique_perm hl'.symm tbl.2⟩, heq.symm, ?_⟩, hb⟩
  have h1 := embed_of_relV _ he.data _ _ hr
  have h2 : (embedPending L ⟨l', keysUnique_perm hl'.symm tbl.2⟩).isSome :=
    embed_table_perm (k := .dsl .fresh []) (w := pendingEntry T) hl'.symm (embed_of_relV (T := layoutTable v) _ he.pending _ _ htbl)
  have h3 := embedMachines_of_rel xs s.machines he.machines hm
  revert h1 h2 h3
  simp only [embedState]
  cases embedV L v.data (Ty.up _ v.data_isStructureFree s.data) <;>
    cases embedPending L ⟨l', keysUnique_perm hl'.symm tbl.2⟩ <;> cases embedMachines L s.machines <;> simp

theorem within_finished {v : ServiceV T} {lf : LayoutFacts v} (he : Embeddable v lf) {fo : FinishOut L v lf} {s0 : State v}
    {a : Step.Acc v} {r : Stepped v} (h : Finished M L lf fo s0 a r) (h0 : Within L lf s0) :
    Within L lf r.state := by
  obtain ⟨-, h⟩ := h
  split at h
  · subst h; exact h0
  · split at h
    · subst h; exact h0
    · obtain ⟨e, he'⟩ := h
      rw [he'.result]
      exact within_of_rel he he'.data he'.pending he'.machines (by simpa [Written.state, EndVals.result] using he'.bounded)

theorem within_stepRel {v : ServiceV T} {lf : LayoutFacts v} (he : Embeddable v lf) {k : StepKind} {out : StepOut L v lf k} {s : State v}
    {x : Input v} {r : Stepped v} (h : out.Rel M L lf s x r) (hs : Within L lf s) : Within L lf r.state := by
  have hf : ∀ k, Within L lf ({ s with fresh := k } : State v) := fun _ => within_congr hs rfl rfl rfl
  cases out <;> cases x <;> simp only [StepOut.Rel, CommandOut.Rel, ResponseOut.Rel, ClockOut.Rel] at h
  · split at h
    · split at h
      · subst h; exact hf _
      · split at h
        · split at h
          · subst h; exact hf _
          · exact within_finished he h (hf _)
        · rw [h.1]; exact hf _
    · subst h; exact hf _
  · rw [h.1]; exact hs
  · split at h
    · exact within_finished he h (within_congr hs rfl rfl rfl)
    · subst h; exact hs
  · subst h; exact hs
  · exact within_finished he h.2 hs
  · split at h
    · split at h
      · exact within_finished he h (within_congr hs rfl rfl rfl)
      · subst h; exact hs
    · subst h; exact hs
  · split at h
    · split at h
      · exact within_finished he h hs
      · subst h; exact hs
    · subst h; exact hs

theorem pendingOf_shape {e : Ty} : (shs : List (PendingShape T e)) → (id : Nat) →
    (y : Ty.alts T (shs.map PendingShape.alt)) → ∃ sh ∈ shs,
      (pendingOf shs id y).request.result = sh.result ∧ (pendingOf shs id y).request.rejection = sh.rejection
  | sh :: _, _, .inl _ => ⟨sh, List.mem_cons_self .., rfl, rfl⟩
  | _ :: shs, id, .inr y =>
    let ⟨sh, h, ho, hr⟩ := pendingOf_shape shs id y
    ⟨sh, List.mem_cons_of_mem _ h, ho, hr⟩

theorem pending_shape {v : ServiceV T} {lf : LayoutFacts v} {s : State v} (hW : Within L lf s) {p : Step.Pending T v.event}
    (hp : p ∈ s.pending) : ∃ sh ∈ lf.shapes, p.request.result = sh.result ∧ p.request.rejection = sh.rejection := by
  obtain ⟨⟨pv, hpv, -⟩, -⟩ := hW
  rw [← hpv] at hp
  obtain ⟨⟨id, y⟩, -, rfl⟩ := List.mem_map.1 hp
  exact pendingOf_shape lf.shapes id (lf.entry y)

end

def inputTys (v : ServiceV T) : List Ty :=
  v.caller :: v.commands.map (·.payload) ++ (shapes v).map (fun sh => responseTy sh.result sh.rejection) ++
    v.subscriptions.map (·.event) ++ v.machines.map (·.key)

def collAtLeast (L : Layout) (u : Ty) (items : List Ty) : Option Nat → Bool
  | some n => match L.coll? u items with
    | some (_, k, _) => decide (n ≤ k)
    | none => false
  | none => false

def fitsAll (L : Layout) (T : List TypeDecl) (n : Option Nat) : Ty → Bool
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

theorem fitsAll_adt {L : Layout} {n : Option Nat} {i : Nat} {a : List Ty} :
    fitsAll L T n (.adt i a) = ((L.find? (.adt i a)).isSome &&
      (TypeDecl.altsAt T i a).all fun b => b.tys.all (fitsAll L T n)) := by
  rw [fitsAll]; simp

theorem fitsAll_tuple {L : Layout} {n : Option Nat} {ts : List Ty} :
    fitsAll L T n (.tuple ts) = ((L.find? (.tuple ts)).isSome && ts.all (fitsAll L T n)) := by
  rw [fitsAll]; simp

section
variable {L : Layout} {P : List (AnySite T)}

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

def inputsFit (L : Layout) (v : ServiceV T) : Bool := (inputTys v).all fun t => t.isStructureFree T && fitsAll L T L.written.maxItems t

/-- `inputsFit`, the service's pending shapes and each type's facts read from `lf`. -/
def inputsFitIn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) : Bool :=
  (v.caller :: v.commands.map (·.payload) ++ lf.shapes.map (fun sh => responseTy sh.result sh.rejection) ++
    v.subscriptions.map (·.event) ++ v.machines.map (·.key)).all fun t =>
      t.isStructureFreeBy lf.specFacts && fitsAll L T L.written.maxItems t

theorem inputsFitIn_eq (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) : inputsFitIn L v lf = inputsFit L v := by
  simp only [inputsFitIn, inputsFit, inputTys, lf.shapes_eq, Ty.isStructureFreeBy_eq]

def noPending (v : ServiceV T) : PendingVal v := ⟨[], List.Pairwise.nil⟩

def initFits (L : Layout) (v : ServiceV T) : Bool :=
  (embedState L (Step.State.init v) (noPending v)).isSome && L.written.state (Step.State.init v)

/-- `initFits` with the service's layout table `lt` built once. -/
def initFitsIn (L : Layout) (v : ServiceV T) (lt : List TypeDecl) (h : lt = layoutTable v) : Bool :=
  (embedV (T := T) L v.data (Ty.up _ v.data_isStructureFree (Step.State.init v).data)).isSome &&
    (embedV (T := lt) L (pendingTable T) (h ▸ noPending v)).isSome &&
    (embedMachines L (Step.State.init v).machines).isSome && L.written.state (Step.State.init v)

theorem initFitsIn_eq (L : Layout) (v : ServiceV T) {lt : List TypeDecl} (h : lt = layoutTable v) :
    initFitsIn L v lt h = initFits L v := by
  subst h; simp only [initFitsIn, initFits, embedState, embedPending]
  cases embedV (T := T) L v.data (Ty.up _ v.data_isStructureFree (Step.State.init v).data) <;>
    cases embedV (T := layoutTable v) L (pendingTable T) (noPending v) <;>
    cases embedMachines L (Step.State.init v).machines <;> simp

section
variable {L : Layout} {v : ServiceV T} {P : List (AnySite T)} {coded : StateCoded L v}

theorem within_init {lf : LayoutFacts v} (h : initFits L v = true) : Within L lf (Step.State.init v) := by
  simp only [initFits, Bool.and_eq_true] at h
  exact ⟨⟨noPending _, rfl, h.1⟩, h.2⟩

theorem inputs_fit {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (hin : inputsFit L v = true) {s : State v}
    (hW : Within L lf s) (x : Input v) (hxb : L.written.input x = true) :
    (inputVals L chk.callerStructureFree x).isSome ∨ step v s x = ⟨s, .halted (.notEnabled .unmatched), [], []⟩ := by
  have hall : ∀ t ∈ inputTys v, t.isStructureFree T = true ∧ fitsAll L T L.written.maxItems t = true := fun t ht => by
    simpa only [Bool.and_eq_true] using List.all_eq_true.1 hin t ht
  have hfit : ∀ t ∈ inputTys v, ∀ (h : t.isStructureFree T = true) (y : t.den0 T), Ty.maxItemsOk L.written.maxItems t y = true →
      (embedV (T := T) L t (Ty.up t h y)).isSome :=
    fun t ht h y hy => embed_of_fitsAll (T := T) _ t (hall t ht).2 h y hy
  cases x with
  | command i caller payload =>
    left
    simp only [Written.input, Bool.and_eq_true] at hxb
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hfit v.caller (by simp [inputTys]) chk.callerStructureFree caller hxb.1)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hfit _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_iff_get.2 ⟨i, rfl⟩))))))
      (v.commands.get i).payload_isStructureFree payload hxb.2)
    simp only [inputVals, hc, Option.bind_some, hw, Option.map_some, Option.isSome_some]
  | query => left; rfl
  | response to a =>
    obtain ⟨t, value⟩ := a
    cases hf : s.pending.find? (·.id == to) with
    | none => exact .inr (Step.step_unmatched fun p h => by rw [hf] at h; cases h)
    | some p =>
      cases hsame : Ty.same t (responseTy p.request.result p.request.rejection) with
      | none => exact .inr (Step.step_unmatched fun p' h => by rw [hf] at h; cases h; exact hsame)
      | some e =>
        obtain ⟨he⟩ := e
        left
        obtain ⟨sh, hsh, ho, hr⟩ := pending_shape hW (List.mem_of_find?_eq_some hf)
        subst he
        have ht : responseTy p.request.result p.request.rejection ∈ inputTys v := by
          rw [ho, hr]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (lf.shapes_eq ▸ hsh))))
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hfit _ ht (hall _ ht).1 value hxb)
        simp [inputVals, (hall _ ht).1, hw]
  | event i value =>
    left
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hfit _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_iff_get.2 ⟨i, rfl⟩))))
      (v.subscriptions.get i).event_isStructureFree value hxb)
    simp only [inputVals, hw, Option.map_some, Option.isSome_some]
  | clock advance => left; rfl
  | timer t =>
    left
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hfit _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_iff_get.2 ⟨t.machine, rfl⟩)))
      (v.machines.get t.machine).key_isStructureFree t.key hxb)
    simp only [inputVals, hw, Option.map_some, Option.isSome_some]

theorem within_step {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (senv : ServiceEnv L P v lf)
    (hin : inputsFit L v = true)
    (hb : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), BoundObligation L P v senv coded False inp)
    {s : State v} (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hheld : Step.invariants s = [])
    (hkeys : Step.KeysOk s) (hW : Within L lf s) (x : Input v) (hxb : L.written.input x = true) :
    Within L lf (step v s x).state := by
  rcases inputs_fit chk hin hW x hxb with hx | hu
  · obtain ⟨ivs, hivs⟩ := Option.isSome_iff_exists.1 hx
    rcases reached_kind chk senv hinv hsupp hheld hkeys hW x hivs hxb with ⟨inp, hmem, M, r⟩ | h
    · obtain ⟨a, ha, hun⟩ := hb inp hmem
      obtain ⟨t, ht, hcodes, hsites, hcond⟩ := bound_cond chk senv inp ha r.state r.inv r.supp r.keys r.held r.input
        r.case r.bounded r.inBounds (r.ask ha (hun.resolve_right id))
      have E := (step_encode chk senv (decode_state r.state) r.inv r.input ht).2 hcodes hsites (r.case t ht)
      have hW' := within_stepRel chk.embeddable (E.2.1 hcond) (within_front hW x)
      rcases (Step.step_front s x).2.2.2 with he | ⟨-, he⟩
      · rw [← he]; exact hW'
      · rw [he]; exact hW
    · rw [h.2.2.1]; exact hW
  · rw [hu]; exact hW

theorem run_within {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L P v lf)
    (hin : inputsFit L v = true)
    (hb : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), BoundObligation L P v senv coded False inp)
    (hinit : Step.invariants (Step.State.init v) = []) (h0 : initFits L v = true) (is : List (Input v))
    (hvalid : Step.ValidRun (Step.State.init v) is) (hib : ∀ y ∈ is, L.written.input y = true) :
    Within L lf (run v (Step.State.init v) is).1 := by
  have hord : ∀ m ∈ v.machines, m.key.ordered T = true := fun m hm => (chk.keys m hm).2
  suffices h : ∀ (xs : List (Input v)) (s : State v), Step.PendingInv P s → Step.StateBelowCounter s → Step.invariants s = [] →
      Step.KeysOk s → Step.ValidRun s xs → (∀ y ∈ xs, L.written.input y = true) → Within L lf s →
      Within L lf (run v s xs).1 from
    h is _ Step.init_inv (Step.init_supp he) hinit (Step.init_keys hord chk.idle) hvalid hib (within_init h0)
  intro xs
  induction xs with
  | nil => intro s _ _ _ _ _ _ hW; exact hW
  | cons x xs ih =>
    intro s hinv hsupp hheld hkeys ⟨hx, hxs⟩ hib hW
    exact ih _ (step_inv chk.sites chk.reach s hinv x) (Step.step_supp he hsupp x hx) (step_invariants s x hheld)
      (step_keys s hkeys x) hxs (fun y hy => hib y (List.mem_cons_of_mem _ hy))
      (within_step chk senv hin hb hinv hsupp hheld hkeys hW x (hib x List.mem_cons_self))

theorem proved_sound {lf : LayoutFacts v} [Runnable v] (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L P v lf)
    (g : FaultTarget) (f : Fault) (hf : g.covers f = true) (hinit : Step.invariants (Step.State.init v) = [])
    (h0 : initFits L v = true) (hin : inputsFit L v = true)
    (hq : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), FaultObligation L P v senv coded g False inp)
    (is : List (Input v)) (hvalid : Step.ValidRun (Step.State.init v) is) (hib : ∀ y ∈ is, L.written.input y = true)
    (x : Input v) (hxb : L.written.input x = true) :
    (step v (run v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f) := by
  have hb : ∀ inp ∈ proveInputs v lf senv.nT (stateWidth v), BoundObligation L P v senv coded False inp :=
    fun inp hm => (hq inp hm).2
  have hW := run_within chk he senv hin hb hinit h0 is hvalid hib
  rcases inputs_fit chk hin hW x hxb with hx | hu
  · exact fault_sound chk he senv g f hf hinit is hvalid x (fun inp hm => (hq inp hm).imp_right fun ⟨a, ha, h⟩ =>
      ⟨a, ha, h.imp_right False.elim⟩) hW hx hxb
  · rw [hu]; exact fun h => nomatch h

end

end Tazuna.Smt
