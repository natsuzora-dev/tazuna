import Tazuna.Smt.Cover
import Tazuna.Semantics.Rename

namespace Tazuna.Smt

open Tazuna.Ir

section
variable {L : Layout}

mutual
theorem embed_of_relV : (t : Ty) → t.embeddable = true → (x : t.den) → (z : Val) → RelV L t x z →
    (embedV L t x).isSome
  | .int, _, _, _, _ | .str, _, _, _, _ | .point _, _, _, _, _ | .span, _, _, _, _ | .bool, _, _, _, _ => by simp [embedV]
  | .dsl k a, he, _, _, _ => by
    simp only [Ty.embeddable, beq_iff_eq] at he; subst he; simp [embedV]
  | .id, _, _, _, ⟨d, n, hf, _⟩ => by simp [embedV, hf]
  | .adt i a vs, he, x, z, ⟨d, n, hf, hr⟩ => by
    simp only [embedV, hf]
    exact embedAlts_of_relAlts d 0 vs he x z hr
  | .tuple ts, he, x, _, ⟨d, n, vals, hf, _, hr⟩ => by
    simp only [embedV, hf, Option.isSome_map]
    exact embedVs_of_relVs ts he x vals hr
  | .list t, he, xs, _, ⟨d, n, dt, sv, hl, hn, _, _, h2⟩ => by
    simp only [embedV, hl]
    refine (bind_fill_isSome (fun x => (embedV L t x).map ([·])) xs n _ (slotsVal d dt)).2 ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨_, -, z, rfl, hz⟩ := forall2_mem_left h2 x hx
      simpa using embed_of_relV t he x z hz
    · have := forall2_length h2; have := occupied_length_le sv; omega
  | .bag t, he, xs, _, ⟨d, n, dt, sv, hl, hn, _, _, ys, hys, h2⟩ => by
    simp only [embedV, hl]
    refine (bind_fill_isSome (fun x => (embedV L t x).map ([·])) xs n _ (slotsVal d dt)).2 ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨_, -, z, rfl, hz⟩ := forall2_mem_left h2 x (hys.mem_iff.2 hx)
      simpa using embed_of_relV t he x z hz
    · have := forall2_length h2; have := occupied_length_le sv; have := hys.length_eq; omega
  | .table k w, he, x, _, ⟨d, n, dt, sv, hl, hn, _, _, ys, hys, h2⟩ => by
    simp only [Ty.embeddable, Bool.and_eq_true] at he
    simp only [embedV, hl]
    refine (bind_fill_isSome (fun e => (embedV L k e.1).bind fun a => (embedV L w e.2).map fun b => [a, b]) x.1 n _
      (slotsVal d dt)).2 ⟨fun e hx => ?_, ?_⟩
    · obtain ⟨_, -, zk, zv, rfl, hzk, hzv⟩ := forall2_mem_left h2 e (hys.mem_iff.2 hx)
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (embed_of_relV k he.1 e.1 zk hzk)
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (embed_of_relV w he.2 e.2 zv hzv)
      simp [ha, hb]
    · have := forall2_length h2; have := occupied_length_le sv; have := hys.length_eq; omega
  | .fn .., he, _, _, _ | .param _, he, _, _, _ => by simp [Ty.embeddable] at he
theorem embedVs_of_relVs : (ts : List Ty) → Ty.embeddables ts = true → (x : Ty.dens ts) → (vals : List Val) →
    RelVs L ts x vals → (embedVs L ts x).isSome
  | [], _, _, _, _ => by simp [embedVs]
  | t :: ts, he, (x, xs), _, ⟨w, ws, _, hw, hws⟩ => by
    simp only [Ty.embeddables, Bool.and_eq_true] at he
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (embed_of_relV t he.1 x w hw)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (embedVs_of_relVs ts he.2 xs ws hws)
    simp [embedVs, ha, hb]
theorem embedAlts_of_relAlts (d : Nat) : (k : Nat) → (vs : List (Alt Ty)) → Ty.embeddabless vs = true →
    (x : Ty.alts vs) → (z : Val) → RelAlts L d k vs x z → (embedAlts L d k vs x).isSome
  | _, [], _, x, _, _ => nomatch x
  | _, ⟨_, fs⟩ :: _, he, .inl x, _, ⟨vals, _, hr⟩ => by
    simp only [Ty.embeddabless, Bool.and_eq_true] at he
    simp only [embedAlts, Option.isSome_map]
    exact embedFields_of_relFieldVs fs he.1 x vals hr
  | k, _ :: vs, he, .inr y, z, hr => by
    simp only [Ty.embeddabless, Bool.and_eq_true] at he
    simp only [embedAlts]
    exact embedAlts_of_relAlts d (k + 1) vs he.2 y z hr
theorem embedFields_of_relFieldVs : (ts : List (Field Ty)) → Ty.embeddableFields ts = true → (x : Ty.fdens ts) → (vals : List Val) →
    RelFieldsV L ts x vals → (embedFields L ts x).isSome
  | [], _, _, _, _ => by simp [embedFields]
  | ⟨_, t⟩ :: ts, he, (x, xs), _, ⟨w, ws, _, hw, hws⟩ => by
    simp only [Ty.embeddableFields, Bool.and_eq_true] at he
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (embed_of_relV t he.1 x w hw)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (embedFields_of_relFieldVs ts he.2 xs ws hws)
    simp [embedFields, ha, hb]
end

theorem instEntries_instOf {r e : Ty} (m : MachineV r e) (l : List (m.key.den0 × m.state.den0)) :
    instEntries m (l.map fun (k, x) => instOf m k x) = l := by
  simp only [instEntries, List.map_map]
  exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id l)

theorem embedMachines_of_rel {M : Model} {v : ServiceV} :
    {ms : List (MachineV v.records v.event)} → (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (sms : Step.Machines ms) →
    (∀ m ∈ ms, m.table.embeddable = true) → MachinesRel M L ms xs sms → (embedMachines L sms).isSome
  | [], .nil, .nil, _, _ => rfl
  | m :: _, .cons _ xs, .cons _ sms, he, h => by
    simp only [MachinesRel] at h
    obtain ⟨⟨tbl, hr, rfl⟩, hrest⟩ := h
    simp only [embedMachines]
    have e1 : (Ty.up _ m.table_data tbl).1 =
        tbl.1.map fun p => (Ty.up _ m.key_data p.1, Ty.up _ m.state_data p.2) :=
      Ty.up_table m.key m.state m.table_data m.key_data m.state_data tbl
    have e2 : (Ty.up _ m.table_data (m.tableOf (instancesIn m tbl))).1 =
        (m.tableOf (instancesIn m tbl)).1.map fun p => (Ty.up _ m.key_data p.1, Ty.up _ m.state_data p.2) :=
      Ty.up_table m.key m.state m.table_data m.key_data m.state_data _
    have h1 : (embedV L m.table (Ty.up _ m.table_data (m.tableOf (instancesIn m tbl)))).isSome := by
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
    cases embedV L m.table (Ty.up _ m.table_data (m.tableOf (instancesIn m tbl))) <;>
      cases embedMachines L sms <;> simp

variable {v : ServiceV} {T : List TypeDecl} {M : Model}

theorem within_congr {shs : List (PendingShape v.event)} {s s' : State v} (h : Within L shs s)
    (hr : s'.records = s.records) (hp : s'.pending = s.pending) (hm : s'.machines = s.machines) : Within L shs s' := by
  obtain ⟨⟨pv, hpv, hsome⟩, hb⟩ := h
  refine ⟨⟨pv, hpv.trans hp.symm, ?_⟩, by simpa [Written.state, hr, hm] using hb⟩
  revert hsome
  simp only [embedState, hr, hm]
  cases embedV L v.records (Ty.up _ v.records_data s.records) <;> cases embedPending L shs pv <;>
    cases embedMachines L s.machines <;> simp

structure Embeddable (v : ServiceV) (shs : List (PendingShape v.event)) : Prop where
  records : v.records.embeddable = true
  pending : (pendingTable shs).embeddable = true
  machines : ∀ m ∈ v.machines, m.table.embeddable = true

theorem _root_.Tazuna.Ir.Checked.embeddable {P : List AnySite} (chk : Checked P v) :
    Embeddable v (shapes v) := by
  obtain ⟨⟨her, -⟩, hms, hep, -⟩ := stateTysOk_iff.1 chk.stateTysOk
  exact ⟨her, embeddable_pending hep, fun m hm => (hms m hm).1⟩

theorem within_of_rel {shs : List (PendingShape v.event)} (he : Embeddable v shs) {s : State v} {wr wp : Val}
    {xs : PerMachine (fun m => Term (L.sort m.table)) v.machines}
    (hr : RelV L v.records (Ty.up _ v.records_data s.records) wr) (hp : PendingRel L shs wp s.pending)
    (hm : MachinesRel M L v.machines xs s.machines) (hb : L.written.state s = true) : Within L shs s := by
  obtain ⟨tbl, htbl, hperm⟩ := hp
  obtain ⟨l', hl', heq⟩ := perm_map_inv hperm.symm (l := tbl.1) rfl
  refine ⟨⟨⟨l', keysUnique_perm hl'.symm tbl.2⟩, heq.symm, ?_⟩, hb⟩
  have h1 := embed_of_relV _ he.records _ _ hr
  have h2 : (embedPending L shs ⟨l', keysUnique_perm hl'.symm tbl.2⟩).isSome :=
    embed_table_perm (k := .dsl .fresh []) (w := pendingEntry shs) hl'.symm (embed_of_relV _ he.pending _ _ htbl)
  have h3 := embedMachines_of_rel xs s.machines he.machines hm
  revert h1 h2 h3
  simp only [embedState]
  cases embedV L v.records (Ty.up _ v.records_data s.records) <;>
    cases embedPending L shs ⟨l', keysUnique_perm hl'.symm tbl.2⟩ <;> cases embedMachines L s.machines <;> simp

theorem within_finished {shs : List (PendingShape v.event)} (he : Embeddable v shs) {fo : FinishOut L v shs} {s0 : State v}
    {a : Step.Acc v} {r : Result v} (h : Finished M L shs fo s0 a r) (h0 : Within L shs s0) :
    Within L shs r.state := by
  obtain ⟨-, h⟩ := h
  split at h
  · subst h; exact h0
  · split at h
    · subst h; exact h0
    · obtain ⟨e, he'⟩ := h
      rw [he'.result]
      exact within_of_rel he he'.records he'.pending he'.machines (by simpa [Written.state, EndVals.result] using he'.bounded)

theorem within_stepRel {shs : List (PendingShape v.event)} (he : Embeddable v shs) {k : StepKind} {out : StepOut L v shs k} {s : State v}
    {x : Input v} {r : Result v} (h : out.Rel M L shs s x r) (hs : Within L shs s) : Within L shs r.state := by
  have hf : ∀ k, Within L shs ({ s with fresh := k } : State v) := fun _ => within_congr hs rfl rfl rfl
  cases out <;> cases x <;> simp only [StepOut.Rel, CommandOut.Rel, AnswerOut.Rel, ClockOut.Rel] at h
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
  · exact within_finished he h hs
  · split at h
    · split at h
      · split at h
        · exact within_finished he h (within_congr hs rfl rfl rfl)
        · subst h; exact hs
      · subst h; exact hs
    · subst h; exact hs

theorem pendingOf_shape {e : Ty} : (shs : List (PendingShape e)) → (id : Nat) →
    (y : Ty.alts (shs.map PendingShape.alt)) → ∃ sh ∈ shs,
      (pendingOf shs id y).request.output = sh.output ∧ (pendingOf shs id y).request.rejection = sh.rejection
  | sh :: _, _, .inl _ => ⟨sh, List.mem_cons_self .., rfl, rfl⟩
  | _ :: shs, id, .inr y =>
    let ⟨sh, h, ho, hr⟩ := pendingOf_shape shs id y
    ⟨sh, List.mem_cons_of_mem _ h, ho, hr⟩

theorem pending_shape {shs : List (PendingShape v.event)} {s : State v} (hW : Within L shs s) {p : Step.Pending v.event}
    (hp : p ∈ s.pending) : ∃ sh ∈ shs, p.request.output = sh.output ∧ p.request.rejection = sh.rejection := by
  obtain ⟨⟨pv, hpv, -⟩, -⟩ := hW
  rw [← hpv] at hp
  obtain ⟨⟨id, y⟩, -, rfl⟩ := List.mem_map.1 hp
  exact pendingOf_shape shs id y

end

def inputTys (v : ServiceV) : List Ty :=
  v.caller :: v.commands.map (·.input) ++ (shapes v).map (fun sh => answerTy sh.output sh.rejection) ++
    v.subscriptions.map (·.event) ++ v.machines.map (·.key)

def collAtLeast (L : Layout) (u : Ty) (items : List Ty) : Option Nat → Bool
  | some n => match L.coll? u items with
    | some (_, k, _) => decide (n ≤ k)
    | none => false
  | none => false

mutual
def fitsAll (L : Layout) (n : Option Nat) : Ty → Bool
  | .int | .str | .point _ | .span | .bool => true
  | .id => (L.find? .id).isSome
  | .dsl k _ => k == .fresh
  | .adt i a vs => (L.find? (.adt i a vs)).isSome && fitsAllss L n vs
  | .tuple ts => (L.find? (.tuple ts)).isSome && fitsAlls L n ts
  | .list t => collAtLeast L (.list t) [t] n && fitsAll L n t
  | .bag t => collAtLeast L (.bag t) [t] n && fitsAll L n t
  | .table k w => collAtLeast L (.table k w) [k, w] n && fitsAll L n k && fitsAll L n w
  | .fn .. | .param _ => false
def fitsAlls (L : Layout) (n : Option Nat) : List Ty → Bool
  | [] => true
  | t :: ts => fitsAll L n t && fitsAlls L n ts
def fitsAllss (L : Layout) (n : Option Nat) : List (Alt Ty) → Bool
  | [] => true
  | ⟨_, ts⟩ :: vs => fitFields L n ts && fitsAllss L n vs
def fitFields (L : Layout) (n : Option Nat) : List (Field Ty) → Bool
  | [] => true
  | ⟨_, t⟩ :: ts => fitsAll L n t && fitFields L n ts
end

theorem fitFields_iff (L : Layout) (n : Option Nat) : (fs : List (Field Ty)) →
    fitFields L n fs = fitsAlls L n (fs.map Field.ty)
  | [] => rfl
  | ⟨_, _⟩ :: fs => by simp [fitFields, fitsAlls, fitFields_iff L n fs]

section
variable {L : Layout}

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

mutual
theorem embed_of_fitsAll (n : Option Nat) : (t : Ty) → fitsAll L n t = true → (h : t.isData = true) → (y : t.den0) →
    Ty.atMost n t y = true → (embedV L t (Ty.up t h y)).isSome
  | .int, _, _, _, _ | .str, _, _, _, _ | .point _, _, _, _, _ | .span, _, _, _, _ | .bool, _, _, _, _ => by
    simp [embedV]
  | .id, hf, _, _, _ => by
    obtain ⟨⟨d, n⟩, hf⟩ := Option.isSome_iff_exists.1 hf
    simp [embedV, hf]
  | .dsl k a, hf, _, _, _ => by
    simp only [fitsAll, beq_iff_eq] at hf; subst hf; simp [embedV]
  | .adt i a vs, hf, h, y, hy => by
    simp only [fitsAll, Bool.and_eq_true] at hf
    obtain ⟨⟨d, m⟩, hd⟩ := Option.isSome_iff_exists.1 hf.1
    simp only [embedV, hd]
    exact embedAlts_of_fitsAll n d 0 i a vs hf.2 h y hy
  | .tuple ts, hf, h, y, hy => by
    simp only [fitsAll, Bool.and_eq_true] at hf
    obtain ⟨⟨d, m⟩, hd⟩ := Option.isSome_iff_exists.1 hf.1
    simp only [embedV, hd, Option.isSome_map]
    exact embedVs_of_fitsAlls n ts hf.2 h y hy
  | .list t, hf, h, xs, hy => by
    simp only [fitsAll, Bool.and_eq_true] at hf
    obtain ⟨m, d, k, dt, rfl, hc, hmk⟩ := collAtLeast_some hf.1
    have ht : t.isData = true := by simpa [Ty.isData] using h
    simp only [Ty.atMost, Bool.and_eq_true] at hy
    have hy2 : ∀ y ∈ (show List t.den0 from xs), Ty.atMost (some m) t y = true := List.all_eq_true.1 hy.2
    rw [Ty.up_list t h ht]
    simp only [embedV, hc]
    exact fill_of_items (fun x hx => by
      obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hx
      simpa using embed_of_fitsAll (some m) t hf.2 ht y (hy2 y hy')) (by erw [List.length_map]; exact hy.1) hmk
  | .bag t, hf, h, xs, hy => by
    simp only [fitsAll, Bool.and_eq_true] at hf
    obtain ⟨m, d, k, dt, rfl, hc, hmk⟩ := collAtLeast_some hf.1
    have ht : t.isData = true := by simpa [Ty.isData] using h
    simp only [Ty.atMost, Bool.and_eq_true] at hy
    have hy2 : ∀ y ∈ (show List t.den0 from xs), Ty.atMost (some m) t y = true := List.all_eq_true.1 hy.2
    rw [Ty.up_bag t h ht]
    simp only [embedV, hc]
    exact fill_of_items (fun x hx => by
      obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hx
      simpa using embed_of_fitsAll (some m) t hf.2 ht y (hy2 y hy')) (by erw [List.length_map]; exact hy.1) hmk
  | .table k w, hf, h, x, hy => by
    simp only [fitsAll, Bool.and_eq_true] at hf
    obtain ⟨m, d, k', dt, rfl, hc, hmk⟩ := collAtLeast_some hf.1.1
    have hkw : k.isData = true ∧ w.isData = true := by simpa [Ty.isData] using h
    simp only [Ty.atMost, Bool.and_eq_true, List.all_eq_true] at hy
    simp only [embedV, hc, Ty.up_table k w h hkw.1 hkw.2]
    exact fill_of_items (fun e he => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (embed_of_fitsAll (some m) k hf.1.2 hkw.1 p.1 (hy.2 p hp).1)
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (embed_of_fitsAll (some m) w hf.2 hkw.2 p.2 (hy.2 p hp).2)
      simp [ha, hb]) (by simpa using hy.1) hmk
  | .fn .., hf, _, _, _ | .param _, hf, _, _, _ => by simp [fitsAll] at hf
termination_by t => sizeOf t
theorem embedVs_of_fitsAlls (n : Option Nat) : (ts : List Ty) → fitsAlls L n ts = true →
    (h : (Ty.tuple ts).isData = true) → (y : (Ty.tuple ts).den0) → Ty.atMosts n ts y = true →
    (embedVs L ts (Ty.up (.tuple ts) h y)).isSome
  | [], _, _, _, _ => by simp [embedVs]
  | t :: ts, hf, h, (x, xs), hy => by
    simp only [fitsAlls, Bool.and_eq_true] at hf
    simp only [Ty.atMosts, Bool.and_eq_true] at hy
    have h' : t.isData = true ∧ (Ty.tuple ts).isData = true := by
      simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true] at h ⊢; exact h
    erw [Ty.up_tuple t ts h h'.1 h'.2]
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (embed_of_fitsAll n t hf.1 h'.1 x hy.1)
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (embedVs_of_fitsAlls n ts hf.2 h'.2 xs hy.2)
    simp [embedVs, ha, hb]
termination_by ts => sizeOf ts
theorem embedAlts_of_fitsAll (n : Option Nat) (d : Nat) : (k i : Nat) → (a : List Ty) → (vs : List (Alt Ty)) →
    fitsAllss L n vs = true → (h : (Ty.adt i a vs).isData = true) → (y : (Ty.adt i a vs).den0) →
    Ty.atMostAlts n vs y = true → (embedAlts L d k vs (Ty.up (.adt i a vs) h y)).isSome
  | _, _, _, [], _, _, y, _ => nomatch y
  | k, i, a, ⟨_, fs⟩ :: vs, hf, h, .inl x, hy => by
    simp only [fitsAllss, Bool.and_eq_true] at hf
    have hfs : (Ty.tuple (fs.map Field.ty)).isData = true := by simp_all [← Ty.isDataFields_iff, Ty.isData, Ty.isDatass]
    erw [Ty.up_inl i a fs vs h hfs]
    simp only [embedAlts, Option.isSome_map]
    rw [embedFields_toDens]; erw [Fields.toDens_ofDens]
    exact embedVs_of_fitsAlls n _ (by rw [← fitFields_iff]; exact hf.1) hfs _
      (by rw [← Ty.atMostFields_toDens]; exact hy)
  | k, i, a, ⟨_, fs⟩ :: vs, hf, h, .inr y, hy => by
    simp only [fitsAllss, Bool.and_eq_true] at hf
    have hvs : (Ty.adt i a vs).isData = true := by simp_all [Ty.isData, Ty.isDatass]
    erw [Ty.up_inr i a fs vs h hvs]
    simp only [embedAlts]
    exact embedAlts_of_fitsAll n d (k + 1) i a vs hf.2 hvs y hy
termination_by _ _ _ vs => sizeOf vs
decreasing_by all_goals first
  | decreasing_tactic
  | (simp_wf; simp only [] at *; have := Field.sizeOf_map_ty fs; omega)
end

end

def inputsFit (L : Layout) (v : ServiceV) : Bool := (inputTys v).all fun t => t.isData && fitsAll L L.written.atMost t

def noPending {e : Ty} (shs : List (PendingShape e)) : PendingVal shs := ⟨[], List.Pairwise.nil⟩

def initFits (L : Layout) (v : ServiceV) : Bool :=
  (embedState L (Step.State.init v) (noPending (shapes v))).isSome && L.written.state (Step.State.init v)

section
variable {L : Layout} {v : ServiceV} {T : List TypeDecl} {P : List AnySite} {coded : StateCoded L v}

theorem within_init (h : initFits L v = true) : Within L (shapes v) (Step.State.init v) := by
  simp only [initFits, Bool.and_eq_true] at h
  exact ⟨⟨noPending _, rfl, h.1⟩, h.2⟩

theorem inputs_fit (chk : Checked P v) (hin : inputsFit L v = true) {s : State v}
    (hW : Within L (shapes v) s) (x : Input v) (hxb : L.written.input x = true) :
    (inputVals L chk.callerData x).isSome ∨ step v s x = ⟨s, .halted (.refused .unmatched), [], []⟩ := by
  have hall : ∀ t ∈ inputTys v, t.isData = true ∧ fitsAll L L.written.atMost t = true := fun t ht => by
    simpa only [Bool.and_eq_true] using List.all_eq_true.1 hin t ht
  have hfit : ∀ t ∈ inputTys v, ∀ (h : t.isData = true) (y : t.den0), Ty.atMost L.written.atMost t y = true →
      (embedV L t (Ty.up t h y)).isSome :=
    fun t ht h y hy => embed_of_fitsAll _ t (hall t ht).2 h y hy
  cases x with
  | command i caller input =>
    left
    simp only [Written.input, Bool.and_eq_true] at hxb
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hfit v.caller (by simp [inputTys]) chk.callerData caller hxb.1)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hfit _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_iff_get.2 ⟨i, rfl⟩))))))
      (v.commands.get i).input_data input hxb.2)
    simp only [inputVals, hc, Option.bind_some, hw, Option.map_some, Option.isSome_some]
  | query => left; rfl
  | answer to a =>
    obtain ⟨t, value⟩ := a
    cases hf : s.pending.find? (·.id == to) with
    | none => exact .inr (Step.step_unmatched fun p h => by rw [hf] at h; cases h)
    | some p =>
      cases hsame : Ty.same t (answerTy p.request.output p.request.rejection) with
      | none => exact .inr (Step.step_unmatched fun p' h => by rw [hf] at h; cases h; exact hsame)
      | some e =>
        obtain ⟨he⟩ := e
        left
        obtain ⟨sh, hsh, ho, hr⟩ := pending_shape hW (List.mem_of_find?_eq_some hf)
        subst he
        have ht : answerTy p.request.output p.request.rejection ∈ inputTys v := by
          rw [ho, hr]
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hsh)))
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hfit _ ht (hall _ ht).1 value hxb)
        simp [inputVals, (hall _ ht).1, hw]
  | event i value =>
    left
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hfit _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem (List.mem_iff_get.2 ⟨i, rfl⟩))))
      (v.subscriptions.get i).event_data value hxb)
    simp only [inputVals, hw, Option.map_some, Option.isSome_some]
  | clock time tm =>
    left
    cases tm with
    | none => rfl
    | some t =>
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hfit _
        (List.mem_append_right _ (List.mem_map_of_mem (List.mem_iff_get.2 ⟨t.machine, rfl⟩)))
        (v.machines.get t.machine).key_data t.key hxb)
      simp only [inputVals, hw, Option.map_some, Option.isSome_some]

theorem within_step (chk : Checked P v) (senv : ServiceEnv L v (shapes v))
    (hin : inputsFit L v = true)
    (hb : ∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v), BoundLine L P v senv coded False inp)
    {s : State v} (hinv : Step.PendingInv P s) (hsupp : Step.StateBelowCounter s) (hheld : Step.invariants s = [])
    (hkeys : Step.KeysOk s) (hW : Within L (shapes v) s) (x : Input v) (hxb : L.written.input x = true) :
    Within L (shapes v) (step v s x).state := by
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

theorem run_within (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L v (shapes v))
    (hin : inputsFit L v = true)
    (hb : ∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v), BoundLine L P v senv coded False inp)
    (hinit : Step.invariants (Step.State.init v) = []) (h0 : initFits L v = true) (is : List (Input v))
    (hvalid : Step.ValidRun (Step.State.init v) is) (hib : ∀ y ∈ is, L.written.input y = true) :
    Within L (shapes v) (run v (Step.State.init v) is).1 := by
  have hord : ∀ m ∈ v.machines, m.key.ordered = true := fun m hm => (chk.keys m hm).2
  suffices h : ∀ (xs : List (Input v)) (s : State v), Step.PendingInv P s → Step.StateBelowCounter s → Step.invariants s = [] →
      Step.KeysOk s → Step.ValidRun s xs → (∀ y ∈ xs, L.written.input y = true) → Within L (shapes v) s →
      Within L (shapes v) (run v s xs).1 from
    h is _ Step.init_inv (Step.init_supp he) hinit (Step.init_keys hord chk.idle) hvalid hib (within_init h0)
  intro xs
  induction xs with
  | nil => intro s _ _ _ _ _ _ hW; exact hW
  | cons x xs ih =>
    intro s hinv hsupp hheld hkeys ⟨hx, hxs⟩ hib hW
    exact ih _ (step_inv chk.sites chk.reach s hinv x) (Step.step_supp he hsupp x hx) (step_invariants s x hheld)
      (step_keys s hkeys x) hxs (fun y hy => hib y (List.mem_cons_of_mem _ hy))
      (within_step chk senv hin hb hinv hsupp hheld hkeys hW x (hib x List.mem_cons_self))

theorem line_proved (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L v (shapes v))
    (g : FaultTarget) (f : Fault) (hf : g.covers f = true) (hinit : Step.invariants (Step.State.init v) = [])
    (h0 : initFits L v = true) (hin : inputsFit L v = true)
    (hb : ∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v), BoundLine L P v senv coded False inp)
    (inp : SymInput L v (shapes v) senv.nT) (hq : FaultLine L P v senv coded g False inp)
    (is : List (Input v)) (hvalid : Step.ValidRun (Step.State.init v) is) (hib : ∀ y ∈ is, L.written.input y = true) :
    Within L (shapes v) (run v (Step.State.init v) is).1 ∧
      ∀ x, L.written.input x = true → Covered L P v senv inp ((run v (Step.State.init v) is).1.front x) x →
        (step v (run v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f) := by
  obtain ⟨hinv, hsupp, hkeys, hheld⟩ := run_state chk he hinit is hvalid
  have hW := run_within chk he senv hin hb hinit h0 is hvalid hib
  exact ⟨hW, fun x hxb hcov =>
    kind_fault chk senv g f hf hinv hsupp hkeys hheld hW.2 x hxb inp
      (hq.imp_right fun ⟨a, ha, h⟩ => ⟨a, ha, h.imp_right False.elim⟩) hcov⟩

theorem proved_sound (chk : Checked P v) (he : v.Equivariant) (senv : ServiceEnv L v (shapes v))
    (g : FaultTarget) (f : Fault) (hf : g.covers f = true) (hinit : Step.invariants (Step.State.init v) = [])
    (h0 : initFits L v = true) (hin : inputsFit L v = true)
    (hq : ∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v), FaultLine L P v senv coded g False inp)
    (is : List (Input v)) (hvalid : Step.ValidRun (Step.State.init v) is) (hib : ∀ y ∈ is, L.written.input y = true)
    (x : Input v) (hxb : L.written.input x = true) :
    (step v (run v (Step.State.init v) is).1 x).outcome ≠ .halted (.fault f) := by
  have hb : ∀ inp ∈ proveInputs v (shapes v) senv.nT (stateWidth v), BoundLine L P v senv coded False inp :=
    fun inp hm => (hq inp hm).2
  have hW := run_within chk he senv hin hb hinit h0 is hvalid hib
  rcases inputs_fit chk hin hW x hxb with hx | hu
  · exact fault_sound chk he senv g f hf hinit is hvalid x (fun inp hm => (hq inp hm).imp_right fun ⟨a, ha, h⟩ =>
      ⟨a, ha, h.imp_right False.elim⟩) hW hx hxb
  · rw [hu]; exact fun h => nomatch h

end

end Tazuna.Smt
