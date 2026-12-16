import Tazuna.Smt.LayoutHas
import Tazuna.Ir.Canonical
import Tazuna.Ir.Content
import Tazuna.Smt.PendingStarts
import Tazuna.Smt.Bounds
import Tazuna.Semantics.UsesTable

/-! The order puts each datatype after the ones its fields use, as SMT-LIB's declarations
need. -/

namespace Tazuna.Smt

variable {T : List Ir.TypeDecl}

variable {ks : Array Ir.DeclKey}

open Tazuna.Ir

def _root_.Tazuna.Ir.AnySite.tys (s : AnySite T) : List Ty := s.1 ++ ExprAt.tys s.source.body

def _root_.Tazuna.Ir.Ensures.key {i o : Ty} : {j : Option Ty} →
    Ensures (fun t => (Γ : List Ty) × StructureFreeSite T Γ t) i o j → Ensures (fun _ => SiteKey) i o j
  | _, .command => .command
  | _, .query s => .query ⟨s.2.site, s.1⟩

def _root_.Tazuna.Ir.ExternalShape.key {e : Ty} (sh : ExternalShape T e) : ExternalKey :=
  ⟨e, sh.handle, sh.payload, sh.result, sh.rejection, sh.ensures.key, ⟨sh.onResponse.site, sh.responseΓ⟩⟩

def ownKeys (es : List Ty) (P : List (AnySite T)) (h : HandleSite) : List OwnKey :=
  match h with
  | .ownCommand n _ e i j =>
    (sitesOf P (Ty.fn [Ty.result Ty.nil j] (.list e))).map fun s => .command e n i j ⟨s.2.site, s.1⟩
  | .ownQuery n _ i o => es.flatMap fun e =>
    (sitesOf P (Ty.fn [o] (.list e))).map fun s => .query e n i o ⟨s.2.site, s.1⟩
  | _ => []

/-- `ownKeys`, each type read by `p` (`structureFreeSitesWith`). -/
def ownKeysWith (p : Ty → Bool) (hp : p = Ty.isStructureFree T) (es : List Ty) (P : List (AnySite T)) (h : HandleSite) :
    List OwnKey :=
  match h with
  | .ownCommand n _ e i j =>
    (sitesOfWith p hp P (Ty.fn [Ty.result Ty.nil j] (.list e))).map fun s => .command e n i j ⟨s.2.site, s.1⟩
  | .ownQuery n _ i o => es.flatMap fun e =>
    (sitesOfWith p hp P (Ty.fn [o] (.list e))).map fun s => .query e n i o ⟨s.2.site, s.1⟩
  | _ => []

def stepTys (v : ServiceV T) : List Ty :=
  [v.data, v.event, v.caller, .dsl .request [v.event], pendingTable T, .tuple []] ++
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
@[irreducible] def reachSites (v : ServiceV T) : List (AnySite T) := (rootFuns v).flatMap (·.2.uses sitesC)

def scopeFuns (v : ServiceV T) (b : BoundsV T Nat v.data) : List (AnyClosure T) :=
  rootFuns v ++ b.except.filterMap (·.of.fn?)

@[irreducible] def reachTys (v : ServiceV T) (b : BoundsV T Nat v.data) : List Ty :=
  (scopeFuns v b).flatMap fun r => r.2.Γ ++ r.2.uses tysC

@[irreducible] def reachLits (v : ServiceV T) : List (Ty × Nat) := (rootFuns v).flatMap (·.2.uses litsC)

@[irreducible] def reachCaps (v : ServiceV T) : List (Ty × Nat) :=
  (rootFuns v).flatMap fun (r : AnyClosure T) => Ty.sizes (T := T) (.tuple r.2.Γ) (Ty.up (.tuple r.2.Γ) r.2.source.hΓ r.2.env)

/-- The event types of the service `v` whose functions reach the sites `S`. -/
abbrev eventTysIn (v : ServiceV T) (S : List (AnySite T)) : List Ty :=
  dedupBy (fun a b => (Ty.same a b).isSome)
    (v.event :: S.filterMap fun ⟨_, t, _⟩ => match t with | .fn [_] (.list e) => some e | _ => none)

def eventTys (v : ServiceV T) : List Ty := eventTysIn v (reachSites v)

def _root_.Tazuna.Ir.SendSite.sitesIn (w : SendSite) (P : List (AnySite T)) : List (AnySite T) :=
  match w.site with
  | some s => P.filter (·.source.site == s)
  | none => P

def _root_.Tazuna.Ir.SendSite.keys (es : List Ty) (P : List (AnySite T)) (H : List HandleSite) (w : SendSite) : List OwnKey :=
  (w.handlesIn H).flatMap (ownKeys es (w.sitesIn P))

/-- `SendSite.keys`, each type read by `p` (`structureFreeSitesWith`). -/
def _root_.Tazuna.Ir.SendSite.keysWith (p : Ty → Bool) (hp : p = Ty.isStructureFree T) (es : List Ty)
    (P : List (AnySite T)) (H : List HandleSite) (w : SendSite) : List OwnKey :=
  (w.handlesIn H).flatMap (ownKeysWith p hp es (w.sitesIn P))

theorem _root_.Tazuna.Ir.SendSite.keysWith_eq {p : Ty → Bool} (hp : p = Ty.isStructureFree T) (es : List Ty)
    (P : List (AnySite T)) (H : List HandleSite) : SendSite.keysWith p hp es P H = SendSite.keys es P H := by
  subst hp; rfl

def _root_.Tazuna.Ir.SiteKey.order (ks : Array DeclKey) (a : SiteKey) : String :=
  Canonical.tys ks a.Γ (Canonical.siteId a.site "") ++ a.site.digest ++ " "

def _root_.Tazuna.Ir.Ensures.order (ks : Array DeclKey) {i o : Ty} : {j : Option Ty} → Ensures (fun _ => SiteKey) i o j → String
  | _, .command => "-"
  | _, .query s => s.order ks

/-- A handle's name as an order key: its name first, so handles order as their names do. -/
def _root_.Tazuna.Ir.HandleName.order (n : HandleName) : String :=
  s!"{n.name.length}:{n.name} {n.module.length}:{n.module}"

/-- An external key as an order key, its types read by the declarations' keys `ks`. -/
def _root_.Tazuna.Smt.ExternalKey.order (ks : Array DeclKey) (k : ExternalKey) : String :=
  s!"{k.name.order} " ++ Canonical.ty ks k.event (Canonical.ty ks k.payload
    (Canonical.ty ks k.result (Canonical.tys ks k.rejection.toList ""))) ++
    k.ensures.order ks ++ " " ++ k.response.order ks

/-- An own key as an order key, its types read by the declarations' keys `ks`. -/
def _root_.Tazuna.Ir.OwnKey.order (ks : Array DeclKey) : OwnKey → String
  | .command e n i j a =>
    s!"command {n.order} " ++ Canonical.tys ks [e, i, j] "" ++ a.order ks
  | .query e n i o a => s!"query {n.order} " ++ Canonical.tys ks [e, i, o] "" ++ a.order ks

/-- The external keys of the service `v` with the event types `es`, whose functions reach the sites `S`, in the order
of their order keys under the declarations' keys `ks`; their fields read under the service's layout table, as every
type of its layout. -/
abbrev Layout.externalKeysIn (ks : Array DeclKey) (v : ServiceV T) (es : List Ty) (S : List (AnySite T)) : List ExternalKey :=
  byName (ExternalKey.order ks) (dedupBy (· == ·) ((es.flatMap fun e =>
    (externalShapesAt v.declared e S).map (·.key)).filter fun k =>
      Ty.sorteds (layoutTable v) k.fields && (Ty.tuple k.fields).isStructureFree (layoutTable v)))

abbrev Layout.externalKeys (ks : Array DeclKey) (v : ServiceV T) : List ExternalKey :=
  Layout.externalKeysIn ks v (eventTys v) (reachSites v)

/-- The own keys of the keys `keys` the service's functions send. -/
abbrev Layout.ownKeys (T : List TypeDecl) (ks : Array DeclKey) (keys : List OwnKey) : List OwnKey :=
  byName (OwnKey.order ks) (dedupBy (· == ·) (keys.filter fun k => Ty.sorteds T k.fields && (Ty.tuple k.fields).isStructureFree T))

/-- `Layout.externalKeysIn` read from the service's layout facts `lf`. -/
abbrev Layout.externalKeysInBy {v : ServiceV T} (lf : LayoutFacts v) (ks : Array DeclKey) (es : List Ty)
    (S : List (AnySite T)) : List ExternalKey :=
  byName (ExternalKey.order ks) (dedupBy (· == ·) ((es.flatMap fun e =>
    (externalShapesAtBy lf.specFacts v.declared e S).map (·.key)).filter fun k =>
      Ty.sorteds lf.table k.fields && (Ty.tuple k.fields).isStructureFreeBy lf.facts))

theorem Layout.externalKeysInBy_eq {v : ServiceV T} (lf : LayoutFacts v) (ks : Array DeclKey) (es : List Ty)
    (S : List (AnySite T)) : Layout.externalKeysInBy lf ks es S = Layout.externalKeysIn ks v es S := by
  simp only [Layout.externalKeysInBy, Layout.externalKeysIn, externalShapesAtBy_eq, Ty.isStructureFreeBy_eq, lf.table_eq]

/-- `Layout.ownKeys` with the table `lt` and its facts `F`. -/
abbrev Layout.ownKeysBy {T' : List TypeDecl} (lt : List TypeDecl) (F : DeclFacts T') (ks : Array DeclKey)
    (keys : List OwnKey) : List OwnKey :=
  byName (OwnKey.order ks) (dedupBy (· == ·) (keys.filter fun k => Ty.sorteds lt k.fields && (Ty.tuple k.fields).isStructureFreeBy F))

theorem Layout.ownKeysBy_eq {T' lt : List TypeDecl} (F : DeclFacts T') (h : lt = T') (ks : Array DeclKey)
    (keys : List OwnKey) : Layout.ownKeysBy lt F ks keys = Layout.ownKeys T' ks keys := by
  subst h; simp only [Layout.ownKeysBy, Layout.ownKeys, Ty.isStructureFreeBy_eq]

def Layout.kindsOf (ks : Array DeclKey) (v : ServiceV T) : Layout :=
  { externals := Layout.externalKeys ks v,
    owns := Layout.ownKeys (layoutTable v) ks ((rootFuns v).flatMap fun r =>
        let ss := r.2.uses sitesC
        let hs := r.2.uses handlesC
        (rootSends r).flatMap (SendSite.keys (eventTys v) ss hs)) }

/-- `reachSites`, each function's sites read from `U`, the tables of definitions that extend the functions' (`h`). -/
def _root_.Tazuna.Ir.DefsUses.reachSites {G : List Ty} {D : Defs T G} (U : DefsUses D) (v : ServiceV T)
    (h : ∀ r ∈ rootFuns v, r.2.source.defs.IsPrefix D) : List (AnySite T) :=
  (rootFuns v).attach.flatMap fun r => U.sitesAt r.1.2.source (h r.1 r.2)

theorem _root_.Tazuna.Ir.DefsUses.reachSites_eq {G : List Ty} {D : Defs T G} (U : DefsUses D) (v : ServiceV T)
    (h : ∀ r ∈ rootFuns v, r.2.source.defs.IsPrefix D) : U.reachSites v h = reachSites v := by
  unfold DefsUses.reachSites reachSites
  exact flatMap_attach_eq fun r => U.sitesAt_eq _ _

/-- `Layout.kindsOf`, each function's sites, handles and sends read from `U`, the tables of definitions that extend
the functions' (`h`). -/
def _root_.Tazuna.Ir.DefsUses.kindsOf {G : List Ty} {D : Defs T G} (U : DefsUses D) (ks : Array DeclKey) (v : ServiceV T)
    (h : ∀ r ∈ rootFuns v, r.2.source.defs.IsPrefix D) : Layout :=
  let S := U.reachSites v h
  let es := eventTysIn v S
  { externals := Layout.externalKeysIn ks v es S,
    owns := Layout.ownKeys (layoutTable v) ks ((rootFuns v).attach.flatMap fun r =>
        let ss := U.sitesAt r.1.2.source (h r.1 r.2)
        let hs := U.handlesAt r.1.2.source (h r.1 r.2)
        (U.rootSends r.1 (h r.1 r.2)).flatMap (SendSite.keys es ss hs)) }

theorem _root_.Tazuna.Ir.DefsUses.kindsOf_eq {G : List Ty} {D : Defs T G} (U : DefsUses D) (ks : Array DeclKey) (v : ServiceV T)
    (h : ∀ r ∈ rootFuns v, r.2.source.defs.IsPrefix D) : U.kindsOf ks v h = Layout.kindsOf ks v := by
  unfold DefsUses.kindsOf Layout.kindsOf
  dsimp only
  rw [U.reachSites_eq, flatMap_attach_eq (g := fun r => (rootSends r).flatMap (SendSite.keys (eventTys v) (r.2.uses sitesC)
    (r.2.uses handlesC))) fun r => by rw [U.sitesAt_eq, U.handlesAt_eq, U.rootSends_eq]; rfl]
  rfl

/-- `DefsUses.kindsOf` read from the service's layout facts `lf`. -/
def _root_.Tazuna.Ir.DefsUses.kindsOfBy {G : List Ty} {D : Defs T G} (U : DefsUses D) {v : ServiceV T} (lf : LayoutFacts v)
    (ks : Array DeclKey) (h : ∀ r ∈ rootFuns v, r.2.source.defs.IsPrefix D) : Layout :=
  let S := U.reachSites v h
  let es := eventTysIn v S
  { externals := Layout.externalKeysInBy lf ks es S,
    owns := Layout.ownKeysBy lf.table lf.facts ks ((rootFuns v).attach.flatMap fun r =>
        let ss := U.sitesAt r.1.2.source (h r.1 r.2)
        let hs := U.handlesAt r.1.2.source (h r.1 r.2)
        (U.rootSends r.1 (h r.1 r.2)).flatMap
          (SendSite.keysWith (Ty.isStructureFreeBy lf.specFacts) (Ty.isStructureFreeBy_funext _) es ss hs)) }

theorem _root_.Tazuna.Ir.DefsUses.kindsOfBy_eq {G : List Ty} {D : Defs T G} (U : DefsUses D) {v : ServiceV T}
    (lf : LayoutFacts v) (ks : Array DeclKey) (h : ∀ r ∈ rootFuns v, r.2.source.defs.IsPrefix D) :
    U.kindsOfBy lf ks h = U.kindsOf ks v h := by
  unfold DefsUses.kindsOfBy DefsUses.kindsOf
  simp only [Layout.externalKeysInBy_eq, Layout.ownKeysBy_eq lf.facts lf.table_eq, SendSite.keysWith_eq]

def useTys (v : ServiceV T) (K : Layout) : List Ty :=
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
    (shapes v).map (fun sh => responseTy sh.result sh.rejection) ++
    K.owns.flatMap OwnKey.stepTys

/-- `useTys` with the service's shapes read from its layout facts `lf`. -/
def useTysBy {v : ServiceV T} (lf : LayoutFacts v) (K : Layout) : List Ty :=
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

theorem useTysBy_eq {v : ServiceV T} (lf : LayoutFacts v) (K : Layout) : useTysBy lf K = useTys v K := by
  rw [useTysBy, useTys, lf.shapes_eq]

/-- The collection types a value of the type holds, the type's own first. -/
def Ty.collections (T : List TypeDecl) : Ty → List Ty
  | .list a => .list a :: Ty.collections T a
  | .bag a => .bag a :: Ty.collections T a
  | .table k w => .table k w :: Ty.collections T k ++ Ty.collections T w
  | .tuple ts => ts.flatMap fun t => Ty.collections T t
  | .adt i a => (TypeDecl.altsAt T i a).attach.flatMap fun ⟨a0, _⟩ => a0.tys.attach.flatMap fun ⟨t, _⟩ => Ty.collections T t
  | .int | .str | .bool | .fn .. | .param _ | .point _ | .span | .id | .dsl .. => []
termination_by t => t.size T

def heldTys (v : ServiceV T) : List Ty :=
  v.data :: v.caller :: v.commands.map (·.payload) ++ v.queries.map (·.payload) ++
    (shapes v).map (fun sh => responseTy sh.result sh.rejection) ++ v.subscriptions.map (·.event) ++
    v.machines.flatMap fun m => [m.key, m.state]

/-- The collection types a service's state, inputs and responses hold. -/
def heldColls (v : ServiceV T) : List Ty := (heldTys v).flatMap (Ty.collections T)

/-- `heldColls` with the service's shapes read from its layout facts `lf`. -/
def heldCollsBy {v : ServiceV T} (lf : LayoutFacts v) : List Ty :=
  (v.data :: v.caller :: v.commands.map (·.payload) ++ v.queries.map (·.payload) ++
    lf.shapes.map (fun sh => responseTy sh.result sh.rejection) ++ v.subscriptions.map (·.event) ++
    v.machines.flatMap fun m => [m.key, m.state]).flatMap (Ty.collections T)

theorem heldCollsBy_eq {v : ServiceV T} (lf : LayoutFacts v) : heldCollsBy lf = heldColls v := by
  rw [heldCollsBy, heldColls, heldTys, lf.shapes_eq]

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
def Layout.ofServiceWith (K : Layout) (v : ServiceV T) (b : BoundsV T Nat v.data) : Layout :=
  let lt := layoutTable v
  Layout.addTys (stepSlots v b (heldColls v) (reachLits v) (reachCaps v)) lt { K with written := b.written }
    ((stepTys v ++ reachTys v b ++ useTys v K).filter (Ty.sortable lt))

/-- `Layout.ofServiceWith` read from the service's layout facts `lf`: its table and shapes built once. -/
def Layout.ofServiceBy (K : Layout) {v : ServiceV T} (lf : LayoutFacts v) (b : BoundsV T Nat v.data) : Layout :=
  Layout.addTys (stepSlots v b (heldCollsBy lf) (reachLits v) (reachCaps v)) lf.table { K with written := b.written }
    ((stepTys v ++ reachTys v b ++ useTysBy lf K).filter (Ty.sortable lf.table))

theorem Layout.ofServiceBy_eq (K : Layout) {v : ServiceV T} (lf : LayoutFacts v) (b : BoundsV T Nat v.data) :
    Layout.ofServiceBy K lf b = Layout.ofServiceWith K v b := by
  rw [Layout.ofServiceBy, Layout.ofServiceWith, heldCollsBy_eq, useTysBy_eq, lf.table_eq]

/-- The layout of the service `v` in the bounds `b`, its kinds ordered by the declarations' keys `ks`. -/
def Layout.ofService (ks : Array DeclKey) (v : ServiceV T) (b : BoundsV T Nat v.data) : Layout :=
  Layout.ofServiceWith (Layout.kindsOf ks v) v b

theorem _root_.Tazuna.Ir.DefsUses.ofService_eq {G : List Ty} {D : Defs T G} (U : DefsUses D) (ks : Array DeclKey) (v : ServiceV T)
    (h : ∀ r ∈ rootFuns v, r.2.source.defs.IsPrefix D) (b : BoundsV T Nat v.data) :
    Layout.ofServiceWith (U.kindsOf ks v h) v b = Layout.ofService ks v b := by
  rw [U.kindsOf_eq]
  rfl

theorem ofService_has {ks : Array DeclKey} (v : ServiceV T) (b : BoundsV T Nat v.data) :
    ∀ t ∈ (stepTys v ++ reachTys v b ++ useTys v (Layout.kindsOf ks v)).filter (Ty.sortable (layoutTable v)),
      (Layout.ofService ks v b).Has (layoutTable v) t :=
  Layout.addTys_has _ _ _ _

theorem collD_of_has_list {L : Layout} {t : Ty} (h : L.Has T (.list t)) : ∃ x, collD L T (.list t) [t] = .ok x := by
  obtain ⟨-, ht, hc⟩ := Layout.HasWith_list.1 h
  obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hc
  obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
  exact ⟨(d, n, dt), by simp [collD, Layout.coll?_of hd hdt, need]⟩

theorem collD_of_has_table {L : Layout} {k w : Ty} (h : L.Has T (.table k w)) : ∃ x, collD L T (.table k w) [k, w] = .ok x := by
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
variable {S : Ty → Nat} {K : Layout} {dsl : Layout → Dsl → List Ty → Layout} {T : List TypeDecl}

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

theorem slotted_fold {S : Ty → Nat} {K : Layout} {T : List TypeDecl} (hS : NoSlots S) : (fss : List (List Ty)) →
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

theorem slotted_addTys {S : Ty → Nat} {L : Layout} {T : List TypeDecl} (hS : NoSlots (Layout.requestSlots S L))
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

theorem ofService_count (v : ServiceV T) (b : BoundsV T Nat v.data) {t : Ty}
    (hf : ((Layout.ofService ks v b).find? t).isSome = true) :
    (Layout.ofService ks v b).count t =
      Layout.requestSlots (stepSlots v b (heldColls v) (reachLits v) (reachCaps v)) (Layout.kindsOf ks v) t := by
  have hS : NoSlots (Layout.requestSlots (stepSlots v b (heldColls v) (reachLits v) (reachCaps v))
      { Layout.kindsOf ks v with written := b.written }) := by
    intro t hb hl ht
    cases t with
    | bag u => exact absurd rfl (hb u)
    | list u => exact absurd rfl (hl u)
    | table k w => exact absurd rfl (ht k w)
    | _ => simp [Layout.requestSlots, stepSlots_noCollection v b (heldColls v) (reachLits v) (reachCaps v) ht hl hb]
  exact count_of_slotted (slotted_addTys hS (And.intro (fun p hp => nomatch hp) ⟨rfl, rfl⟩) _) hf

theorem stepSlots_cap_ge (v : ServiceV T) (b : BoundsV T Nat v.data) (held : List Ty) (lits caps : List (Ty × Nat)) (t : Ty) :
    longestCap caps t ≤ stepSlots v b held lits caps t := by
  simp only [stepSlots]; omega

theorem caps_le_ofService (v : ServiceV T) (b : BoundsV T Nat v.data) (u : Ty) (hd : u.isStructureFree T = true)
    (hf : ((Layout.ofService ks v b).find? u).isSome = true) :
    longestCap (reachCaps v) u ≤ (Layout.ofService ks v b).count u := by
  rw [ofService_count v b hf]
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

theorem atomsMachinesT_isSome {L : Layout} {D : Dsl → List Ty → Prop} {W : AtomCheck} {d e : Ty} : (ms : List (MachineV T d e)) →
    (∀ m ∈ ms, Layout.HasWith L D T m.table ∧ m.table.embeddable T = true ∧ (W.keyed = true → m.table.keysKeyable T = true)) →
    (xs : PerMachine (fun m => Term (L.sort m.table)) ms) → (atomsMachinesT L W ms xs).isSome = true
  | [], _, .nil => rfl
  | m :: ms, h, .cons x xs => by
    have hm := h m (by simp)
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (atomsT_isSome m.table hm.1 hm.2.1 hm.2.2 x)
    simp only [atomsMachinesT, hc, Option.bind_some, Option.isSome_map]
    exact atomsMachinesT_isSome ms (fun m' h' => h m' (by simp [h'])) xs

end Tazuna.Smt
