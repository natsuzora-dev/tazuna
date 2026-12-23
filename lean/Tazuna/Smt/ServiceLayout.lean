import Tazuna.Smt.LayoutHas
import Tazuna.Ir.Canonical
import Tazuna.Smt.PendingStarts
import Tazuna.Smt.Bounds

/-! The order puts each datatype after the ones its fields use, as SMT-LIB's declarations
need. -/

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

def _root_.Tazuna.Ir.AnySite.tys (s : AnySite T) : List Ty := s.1 ++ ExprAt.tys (T.code.site s.source).body

def _root_.Tazuna.Ir.Ensures.key {i o : Ty} : {j : Option Ty} →
    Ensures (fun t => (Γ : List Ty) × StructureFreeSite T Γ t) i o j → Ensures (fun _ => SiteKey) i o j
  | _, .command => .command
  | _, .query s => .query ⟨s.2.source.1, s.1⟩

def _root_.Tazuna.Ir.ExternalShape.key {e : Ty} (sh : ExternalShape T e) : ExternalKey :=
  ⟨e, sh.handle, sh.payload, sh.result, sh.rejection, sh.ensures.key, ⟨sh.onResponse.source.1, sh.responseΓ⟩⟩

def ownKeys (es : List Ty) (P : List (AnySite T)) (h : HandleSite) : List OwnKey :=
  match h with
  | .ownCommand n _ e i j =>
    (sitesOf P (Ty.fn [Ty.result Ty.nil j] (.list e))).map fun s => .command e n i j ⟨s.2.source.1, s.1⟩
  | .ownQuery n _ i o => es.flatMap fun e =>
    (sitesOf P (Ty.fn [o] (.list e))).map fun s => .query e n i o ⟨s.2.source.1, s.1⟩
  | _ => []
def stepTys (v : ServiceV T) : List Ty :=
  [v.data, v.event, v.caller, .dsl .request [v.event], pendingTable, .tuple []] ++
    v.machines.map (·.table) ++ v.machines.map (fun m => .tuple [m.key]) ++
    v.machines.map (fun _ => .list (.dsl .request [v.event]))

theorem table_mem_stepTys {v : ServiceV T} {m : MachineV T v.data v.event} (hm : m ∈ v.machines) : m.table ∈ stepTys v :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hm)))

theorem keyTuple_mem_stepTys {v : ServiceV T} {m : MachineV T v.data v.event} (hm : m ∈ v.machines) :
    .tuple [m.key] ∈ stepTys v :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (f := fun m => Ty.tuple [m.key]) hm))

theorem requests_mem_stepTys {v : ServiceV T} {m : MachineV T v.data v.event} (hm : m ∈ v.machines) :
    .list (.dsl .request [v.event]) ∈ stepTys v :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun _ => Ty.list (.dsl .request [v.event])) hm)

-- `reachSites`, `reachTys` and `reachLits` are irreducible: elaborating a type that holds the layout
-- (`CheckedService`) would otherwise unfold every function of the service.
@[irreducible] def reachSites (v : ServiceV T) : List (AnySite T) := 
  let S := T.code.uses sitesC
  (rootFuns v).flatMap (·.2.entry S)

def scopeFuns (v : ServiceV T) (b : BoundsV T Nat v.data) : List (AnyClosure T) :=
  rootFuns v ++ b.except.filterMap (·.of.fn?)

@[irreducible] def reachTys (v : ServiceV T) (b : BoundsV T Nat v.data) : List Ty :=
  let U := T.code.uses tysC
  (scopeFuns v b).flatMap fun r => r.2.Γ ++ r.2.entry U

@[irreducible] def reachLits (v : ServiceV T) : List (Ty × Nat) := 
  let U := T.code.uses litsC
  (rootFuns v).flatMap (·.2.entry U)

@[irreducible] def reachCaps (v : ServiceV T) : List (Ty × Nat) :=
  (rootFuns v).flatMap fun (r : AnyClosure T) => Ty.sizes (T := T) (.tuple r.2.Γ) (Ty.up (.tuple r.2.Γ) r.2.source.hΓ r.2.env)

/-- The event types of the service `v` whose functions reach the sites `S`. -/
abbrev eventTysIn (v : ServiceV T) (S : List (AnySite T)) : List Ty :=
  dedupBy (fun a b => (Ty.same a b).isSome)
    (v.event :: S.filterMap fun ⟨_, t, _⟩ => match t with | .fn [_] (.list e) => some e | _ => none)

def eventTys (v : ServiceV T) : List Ty := eventTysIn v (reachSites v)

def _root_.Tazuna.Ir.SendSite.sitesIn (w : SendSite T) (P : List (AnySite T)) : List (AnySite T) :=
  match w.site with
  | some s => P.filter (·.source.1 == s.source.1)
  | none => P

def _root_.Tazuna.Ir.SendSite.keys (es : List Ty) (P : List (AnySite T)) (H : List HandleSite) (w : SendSite T) : List OwnKey :=
  (w.handlesIn H).flatMap (ownKeys es (w.sitesIn P))

/-! Order keys. `D` reads the types, and `T`'s code the digest of a site: by its content, so two services that say the same
order alike. -/

def _root_.Tazuna.Ir.SiteKey.order (T : Program) (D : TypeTable) (a : SiteKey) : String :=
  Canonical.tys D a.Γ (Canonical.atom (toString a.site.ordinal) "") ++ T.digest a.site ++ " "

def _root_.Tazuna.Ir.Ensures.order (T : Program) (D : TypeTable) {i o : Ty} : {j : Option Ty} → Ensures (fun _ => SiteKey) i o j → String
  | _, .command => "-"
  | _, .query s => s.order T D

/-- A handle's name as an order key: its name first, so handles order as their names do. -/
def _root_.Tazuna.Ir.HandleName.order (n : HandleName) : String :=
  s!"{n.name.length}:{n.name} {n.module.length}:{n.module}"

def _root_.Tazuna.Smt.ExternalKey.order (T : Program) (D : TypeTable) (k : ExternalKey) : String :=
  s!"{k.name.order} " ++ Canonical.ty D k.event (Canonical.ty D k.payload
    (Canonical.ty D k.result (Canonical.tys D k.rejection.toList ""))) ++
    k.ensures.order T D ++ " " ++ k.response.order T D

def _root_.Tazuna.Ir.OwnKey.order (T : Program) (D : TypeTable) : OwnKey → String
  | .command e n i j a =>
    s!"command {n.order} " ++ Canonical.tys D [e, i, j] "" ++ a.order T D
  | .query e n i o a => s!"query {n.order} " ++ Canonical.tys D [e, i, o] "" ++ a.order T D

/-- The external keys of the service `v` with the event types `es`, whose functions reach the sites `S`, in the order
of their order keys under its layout's table; their fields read under that table, as every type of
its layout. -/
abbrev Layout.externalKeysIn {v : ServiceV T} (lf : LayoutFacts v) (es : List Ty)
    (S : List (AnySite T)) : List ExternalKey :=
  byName (ExternalKey.order T lf.table) (dedupBy (· == ·) ((es.flatMap fun e =>
    (externalShapesAt v.declared e S).map (·.key)).filter fun k =>
      Ty.sorteds lf.table k.fields && (Ty.tuple k.fields).isStructureFree lf.table))

abbrev Layout.externalKeys {v : ServiceV T} (lf : LayoutFacts v) : List ExternalKey :=
  Layout.externalKeysIn lf (eventTys v) (reachSites v)

/-- The own keys of the keys `keys` the service's functions send. -/
abbrev Layout.ownKeys {v : ServiceV T} (lf : LayoutFacts v) (keys : List OwnKey) : List OwnKey :=
  byName (OwnKey.order T lf.table) (dedupBy (· == ·) (keys.filter fun k =>
    Ty.sorteds lf.table k.fields && (Ty.tuple k.fields).isStructureFree lf.table))

/-- The kinds of the service `v`, read from the tables `U` of what its program's definitions use. -/
def Layout.kindsWith (U : ProgramUses T) {v : ServiceV T} (lf : LayoutFacts v) : Layout :=
  let S := (rootFuns v).flatMap (·.2.entry U.sites)
  let es := eventTysIn v S
  { externals := Layout.externalKeysIn lf es S,
    owns := Layout.ownKeys lf ((rootFuns v).flatMap fun r =>
        (r.2.entry U.sends).flatMap (SendSite.keys es (r.2.entry U.sites) (r.2.entry U.handles))) }

def Layout.kindsOf {v : ServiceV T} (lf : LayoutFacts v) : Layout :=
  { externals := Layout.externalKeys lf,
    owns := Layout.ownKeys lf ((rootFuns v).flatMap fun r =>
        (r.2.entry T.uses.sends).flatMap
          (SendSite.keys (eventTys v) (r.2.entry T.uses.sites) (r.2.entry T.uses.handles))) }

theorem Layout.kindsWith_eq (U : ProgramUses T) {v : ServiceV T} (lf : LayoutFacts v) :
    Layout.kindsWith U lf = Layout.kindsOf lf := by
  rw [U.eq]
  unfold Layout.kindsWith Layout.kindsOf Layout.externalKeys eventTys reachSites
  rfl

def useTys {v : ServiceV T} (lf : LayoutFacts v) (K : Layout) : List Ty :=
  [.list v.event, Ty.applyContext v.data, Ty.option (.point .ms)] ++
    v.reactions.flatMap (fun _ => [Ty.reactionContext v.data, .list (.dsl .request [v.event])]) ++
    v.machines.flatMap (fun m => [Ty.machineContext v.data m.key m.state, Ty.next m.state, Ty.option (Ty.timer m.state),
      .bag m.key, Ty.timerContext v.data m.key m.state]) ++
    v.commands.flatMap (fun x => [Ty.commandContext v.data v.caller x.payload, Ty.result (.list v.event) x.rejection, x.payload,
      Ty.after v.data v.caller x.payload]) ++
    v.queries.flatMap (fun q => [Ty.queryContext v.data v.caller q.payload, q.result, q.payload]) ++
    v.ownCommands.flatMap (fun x => [Ty.ownCommandContext v.data x.payload, Ty.result (.list v.event) x.rejection, x.payload,
      Ty.ownAfter v.data x.payload]) ++
    v.ownQueries.flatMap (fun q => [Ty.ownQueryContext v.data q.payload, q.result, q.payload]) ++
    v.subscriptions.map (·.event) ++
    lf.shapes.map (fun sh => responseTy sh.result sh.rejection) ++
    K.owns.flatMap OwnKey.stepTys

/-- The collection types a value of the type holds, the type's own first. -/
def Ty.collections (T : TypeTable) : Ty → List Ty
  | .list a => .list a :: Ty.collections T a
  | .bag a => .bag a :: Ty.collections T a
  | .table k w => .table k w :: Ty.collections T k ++ Ty.collections T w
  | .tuple ts => ts.flatMap fun t => Ty.collections T t
  | .adt i a => (TypeDecl.altsAt T i a).attach.flatMap fun ⟨a0, _⟩ => a0.tys.attach.flatMap fun ⟨t, _⟩ => Ty.collections T t
  | .int | .str | .bool | .fn .. | .param _ | .point _ | .span | .id | .dsl .. => []
termination_by t => t.size T

def heldTys {v : ServiceV T} (lf : LayoutFacts v) : List Ty :=
  v.data :: v.caller :: v.commands.map (·.payload) ++ v.queries.map (·.payload) ++
    lf.shapes.map (fun sh => responseTy sh.result sh.rejection) ++ v.subscriptions.map (·.event) ++
    v.machines.flatMap fun m => [m.key, m.state]

/-- The collection types a service's state, inputs and responses hold. -/
def heldColls {v : ServiceV T} (lf : LayoutFacts v) : List Ty := (heldTys lf).flatMap (Ty.collections T)

def stepSlots (v : ServiceV T) (b : BoundsV T Nat v.data) (held : List Ty) (lits caps : List (Ty × Nat)) (t : Ty) : Nat :=
  let written (t : Ty) : Nat := max (longestLit lits t) (longestCap caps t)
  let bound : Nat := match t with
    | .table k w =>
      let own := boundSlots b (.table k w)
      if v.machines.any (fun m => (Ty.same m.table (.table k w)).isSome) then
        max (max own (boundSlots b (.bag k))) (written (.bag k))
      else own
    | .list a =>
      if held.any (fun u => (Ty.same u (.list a)).isSome) || b.except.any (·.bounds (.list a)) then
        writtenSlots b (.list a)
      else 0
    | t => boundSlots b t
  max bound (written t)

/-- `Layout.ofService` with the service's kinds `K`. The types are read under the service's layout table, so the
pending entry's variants are the service's pending shapes. -/
def Layout.ofServiceWith (K : Layout) {v : ServiceV T} (lf : LayoutFacts v)
    (b : BoundsV T Nat v.data) : Layout :=
  Layout.addTys (stepSlots v b (heldColls lf) (reachLits v) (reachCaps v)) lf.table { K with written := b.written }
    ((stepTys v ++ reachTys v b ++ useTys lf K).filter (Ty.sortable lf.table))

/-- The layout of the service `v` in the bounds `b`, its kinds ordered under its layout's table. -/
def Layout.ofService {v : ServiceV T} (lf : LayoutFacts v) (b : BoundsV T Nat v.data) : Layout :=
  Layout.ofServiceWith (Layout.kindsOf lf) lf b

theorem Layout.ofServiceWith_eq (U : ProgramUses T) {v : ServiceV T} (lf : LayoutFacts v) (b : BoundsV T Nat v.data) :
    Layout.ofServiceWith (Layout.kindsWith U lf) lf b = Layout.ofService lf b := by
  rw [Layout.kindsWith_eq]
  rfl

theorem ofService_has {v : ServiceV T} (lf : LayoutFacts v) (b : BoundsV T Nat v.data) :
    ∀ t ∈ (stepTys v ++ reachTys v b ++ useTys lf (Layout.kindsOf lf)).filter (Ty.sortable lf.table),
      (Layout.ofService lf b).Has lf.table t :=
  Layout.addTys_has _ _ _ _

theorem collD_of_has_list {T : TypeTable} {L : Layout} {t : Ty} (h : L.Has T (.list t)) : ∃ x, collD L T (.list t) [t] = .ok x := by
  obtain ⟨-, ht, hc⟩ := Layout.HasWith_list.1 h
  obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hc
  obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
  exact ⟨(d, n, dt), by simp [collD, Layout.coll?_of hd hdt, need]⟩

theorem collD_of_has_table {T : TypeTable} {L : Layout} {k w : Ty} (h : L.Has T (.table k w)) : ∃ x, collD L T
    (.table k w) [k, w] = .ok x := by
  obtain ⟨-, -, ht, hc⟩ := Layout.HasWith_table.1 h
  obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hc
  obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
  exact ⟨(d, n, dt), by simp [collD, Layout.coll?_of hd hdt, need]⟩

def Slotted (S : Ty → Nat) (K L : Layout) : Prop := (∀ p ∈ L.types, p.2 = S p.1) ∧ L.externals = K.externals ∧ L.owns = K.owns

def NoSlots (S : Ty → Nat) : Prop := ∀ t, (∀ u, t ≠ .bag u) → (∀ u, t ≠ .list u) → (∀ k w, t ≠ .table k w) → S t = 0

theorem slotted_push {S : Ty → Nat} {K L : Layout} (h : Slotted S K L) (t : Ty) (n : Nat) (hn : n = S t) :
    Slotted S K (L.push t n) := by
  unfold Layout.push; split
  · exact h
  · refine ⟨fun p hp => ?_, h.2⟩
    rcases List.mem_append.1 hp with hp | hp
    · exact h.1 p hp
    · simp only [List.mem_singleton] at hp; subst hp; exact hn

section
variable {S : Ty → Nat} {K : Layout} {dsl : Layout → Dsl → List Ty → Layout} {T : TypeTable}

theorem slotted_addTyWith (hS : NoSlots S) (hd : ∀ L k a, Slotted S K L → Slotted S K (dsl L k a)) :
    (L : Layout) → Slotted S K L → (t : Ty) → Slotted S K (Layout.addTyWith S dsl T L t)
  | L, h, .tuple ts => by
    rw [Layout.addTyWith_tuple]
    exact slotted_push (foldlMem_inv ts L _ (fun u _ L h => slotted_addTyWith hS hd L h u) h) _ _
      (hS _ (by simp) (by simp) (by simp)).symm
  | L, h, .adt i a => by
    rw [Layout.addTyWith_adt]
    exact slotted_push (foldlMem_inv _ L _ (fun (v : Alt Ty) _ L h =>
      foldlMem_inv v.tys L _ (fun u _ L h => slotted_addTyWith hS hd L h u) h) h) _ _
      (hS _ (by simp) (by simp) (by simp)).symm
  | L, h, .id => by rw [Layout.addTyWith]; exact slotted_push h _ _ (hS _ (by simp) (by simp) (by simp)).symm
  | L, h, .list t => by
    rw [Layout.addTyWith]
    exact slotted_push (slotted_push (slotted_addTyWith hS hd L h t) _ _ (hS _ (by simp) (by simp) (by simp)).symm) _ _ rfl
  | L, h, .bag t => by
    rw [Layout.addTyWith]
    exact slotted_push (slotted_push (slotted_addTyWith hS hd L h t) _ _ (hS _ (by simp) (by simp) (by simp)).symm) _ _ rfl
  | L, h, .table k v => by
    rw [Layout.addTyWith]
    exact slotted_push (slotted_push (slotted_addTyWith hS hd _ (slotted_addTyWith hS hd L h k) v) _ _
      (hS _ (by simp) (by simp) (by simp)).symm) _ _ rfl
  | L, h, .fn ps r => by
    rw [Layout.addTyWith_fn]
    exact slotted_addTyWith hS hd _ (foldlMem_inv ps L _ (fun u _ L h => slotted_addTyWith hS hd L h u) h) r
  | L, h, .dsl k a => by rw [Layout.addTyWith]; exact hd L k a h
  | _, h, .int | _, h, .str | _, h, .point _ | _, h, .param _ | _, h, .span | _, h, .bool => by
    rw [Layout.addTyWith]; exact h
termination_by _ _ t => t.size T

theorem slotted_addTysWith (hS : NoSlots S) (hd : ∀ L k a, Slotted S K L → Slotted S K (dsl L k a))
    (L : Layout) (h : Slotted S K L) (ts : List Ty) : Slotted S K (Layout.addTysWith S dsl T L ts) :=
  foldlMem_inv ts L _ (fun u _ L h => slotted_addTyWith hS hd L h u) h

end

theorem slotted_fold {S : Ty → Nat} {K : Layout} {T : TypeTable} (hS : NoSlots S) : (fss : List (List Ty)) →
    (L : Layout) → Slotted S K L → Slotted S K (fss.foldl (fun L fs => Layout.addTysWith S (fun L _ _ => L) T L fs) L)
  | [], _, h => h
  | fs :: fss, L, h => slotted_fold hS fss _ (slotted_addTysWith hS (fun _ _ _ h => h) L h fs)

theorem requestSlots_kinds (S : Ty → Nat) {K L : Layout} (he : L.externals = K.externals) (ho : L.owns = K.owns) :
    Layout.requestSlots S L = Layout.requestSlots S K := by
  have : L.requestFields = K.requestFields := by
    funext e; simp [Layout.requestFields, Layout.externalsOf, Layout.ownsOf, he, ho]
  funext t
  unfold Layout.requestSlots
  split <;> simp [this]

theorem slotted_addTys {S : Ty → Nat} {L : Layout} {T : TypeTable} (hS : NoSlots (Layout.requestSlots S L))
    (h : Slotted (Layout.requestSlots S L) L L) (ts : List Ty) :
    Slotted (Layout.requestSlots S L) L (Layout.addTys S T L ts) := by
  unfold Layout.addTys
  refine slotted_addTysWith hS ?_ L h ts
  intro L' k a h'
  split
  · rename_i e
    show Slotted _ _ (Layout.addRequest (Layout.requestSlots S L') T L' e)
    rw [requestSlots_kinds S h'.2.1 h'.2.2]
    exact slotted_push (slotted_fold hS _ _ h') _ _ (hS (.dsl .request [e]) (by simp) (by simp) (by simp)).symm
  · exact h'

theorem count_of_slotted {S : Ty → Nat} {K L : Layout} (h : Slotted S K L) {t : Ty} (hf : (L.find? t).isSome = true) :
    L.count t = S t := by
  obtain ⟨⟨d, n⟩, hx⟩ := Option.isSome_iff_exists.1 hf
  simp only [Layout.count, hx]
  simp only [Layout.find?_eq, Option.map_eq_some_iff] at hx
  obtain ⟨⟨⟨u, m⟩, j⟩, hfind, he⟩ := hx
  cases he
  have hs := List.find?_some hfind
  simp only at hs
  have hu := eq_of_same hs
  subst hu
  exact h.1 _ (List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some hfind))

theorem stepSlots_noCollection (v : ServiceV T) (b : BoundsV T Nat v.data) (held : List Ty) (lits caps : List (Ty × Nat)) {t : Ty}
    (ht : ∀ k w, t ≠ .table k w) (hl : ∀ a, t ≠ .list a) (hb : ∀ a, t ≠ .bag a) : stepSlots v b held lits caps t = 0 := by
  cases t with
  | table k w => exact absurd rfl (ht k w)
  | list a => exact absurd rfl (hl a)
  | bag a => exact absurd rfl (hb a)
  | _ => rfl

theorem ofService_count {v : ServiceV T} (lf : LayoutFacts v) (b : BoundsV T Nat v.data) {t : Ty}
    (hf : ((Layout.ofService lf b).find? t).isSome = true) :
    (Layout.ofService lf b).count t =
      Layout.requestSlots (stepSlots v b (heldColls lf) (reachLits v) (reachCaps v)) (Layout.kindsOf lf) t := by
  have hS : NoSlots (Layout.requestSlots (stepSlots v b (heldColls lf) (reachLits v) (reachCaps v))
      { Layout.kindsOf lf with written := b.written }) := by
    intro t hb hl ht
    cases t with
    | bag u => exact absurd rfl (hb u)
    | list u => exact absurd rfl (hl u)
    | table k w => exact absurd rfl (ht k w)
    | _ => simp [Layout.requestSlots, stepSlots_noCollection v b (heldColls lf) (reachLits v) (reachCaps v) ht hl hb]
  exact count_of_slotted (slotted_addTys hS (And.intro (fun p hp => nomatch hp) ⟨rfl, rfl⟩) _) hf

theorem stepSlots_cap_ge (v : ServiceV T) (b : BoundsV T Nat v.data) (held : List Ty) (lits caps : List (Ty × Nat)) (t : Ty) :
    longestCap caps t ≤ stepSlots v b held lits caps t := by
  simp only [stepSlots]; omega

theorem caps_le_ofService {v : ServiceV T} (lf : LayoutFacts v) (b : BoundsV T Nat v.data) (u : Ty) (hd : u.isStructureFree T = true)
    (hf : ((Layout.ofService lf b).find? u).isSome = true) :
    longestCap (reachCaps v) u ≤ (Layout.ofService lf b).count u := by
  rw [ofService_count lf b hf]
  unfold Layout.requestSlots
  split
  · simp at hd
  · exact stepSlots_cap_ge v b _ _ _ u

theorem stepSlots_table_ge (v : ServiceV T) (b : BoundsV T Nat v.data) (held : List Ty) (lits caps : List (Ty × Nat)) (k w : Ty) :
    boundSlots b (.table k w) ≤ stepSlots v b held lits caps (.table k w) := by
  simp only [stepSlots]; split <;> omega

theorem stepSlots_instances (v : ServiceV T) (b : BoundsV T Nat v.data) (held : List Ty) (lits caps : List (Ty × Nat)) {k w : Ty}
    (h : v.machines.any (fun m => (Ty.same m.table (.table k w)).isSome) = true) :
    stepSlots v b held lits caps (.bag k) ≤ stepSlots v b held lits caps (.table k w) := by
  simp only [stepSlots, h, ↓reduceIte, boundSlots, Ty.itemList, longestLit]
  omega

theorem maxItems_le_count (v : ServiceV T) (b : BoundsV T Nat v.data) (held : List Ty) (lits caps : List (Ty × Nat)) {c : BoundV T Nat v.data}
    (hc : c ∈ b.except) : c.maxItems ≤ stepSlots v b held lits caps c.of.ty := by
  refine Nat.le_trans (maxItems_le_slots b c hc) ?_
  have hany : b.except.any (·.bounds c.of.ty) = true := List.any_eq_true.2 ⟨c, hc, by simp [BoundV.bounds, Ty_same_self]⟩
  rcases hty : c.of with ⟨k, w, f⟩ | ⟨a, f⟩ | ⟨a, f⟩ | ⟨m, k, w⟩ <;> rw [hty] at hany <;> simp only [CollectionV.ty] at hany ⊢
  · exact stepSlots_table_ge v b _ _ _ k w
  · simp only [stepSlots, boundSlots]; omega
  · simp only [stepSlots, hany, Bool.or_true, ↓reduceIte]; omega
  · exact stepSlots_table_ge v b _ _ _ k w

/-- Every machine table's atoms check has terms. -/
theorem atomsMachinesT_isSome {L : Layout} {D : Dsl → List Ty → Prop} {b : TermTable} {W : AtomCheck b} {d e : Ty} :
    (ms : List (MachineV T d e)) →
    (∀ m ∈ ms, Layout.HasWith L D T m.table ∧ m.table.embeddable T = true ∧ (W.keyed = true → m.table.keysKeyable T = true)) →
    (atomsMachinesT L W ms).isSome
  | [], _ => rfl
  | m :: ms, h => by
    have hm := h m (by simp)
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (atomsT_isSome (W := W) m.table hm.1 hm.2.1 hm.2.2)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (atomsMachinesT_isSome ms (fun m' h' => h m' (by simp [h'])))
    simp [atomsMachinesT, hf, hr]

end Tazuna.Smt
