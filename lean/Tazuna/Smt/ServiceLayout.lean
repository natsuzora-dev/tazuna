import Tazuna.Smt.LayoutHas
import Tazuna.Ir.Canonical
import Tazuna.Smt.PendingStarts
import Tazuna.Smt.ServiceSlots

/-! What a service's layout is made of: the kinds of request the service makes, the types its steps read, and how many slots
each collection has. -/

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir

def _root_.Tazuna.Ir.AnySite.tys (s : AnySite T) : List Ty := s.1 ++ (T.code.site s.site).body.collect tysV

/-- The own kinds that name the handle and whose `on_response` is one of the sites `P`, each with its event type. -/
def handleKinds (es : List Ty) (P : List (AnySite T)) (h : HandleSite) : List ((e : Ty) × OwnKind T e) :=
  match h with
  | .ownCommand n _ e i j =>
    if h : i.comparable T = true then (sitesOf P (Ty.fn [Ty.result Ty.nil j] (.list e))).map fun s => ⟨e, ⟨n, i, .command j, s, h⟩⟩
    else []
  | .ownQuery n _ i o =>
    if h : i.comparable T = true then
      es.flatMap fun e => (sitesOf P (Ty.fn [o] (.list e))).map fun s => ⟨e, ⟨n, i, .query o, s, h⟩⟩
    else []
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

-- `reachSites` and `reachTys` are irreducible: elaborating a type that holds the layout
-- (`CheckedService`) would otherwise unfold every function of the service.
@[irreducible] def reachSites (U : ProgramUses T) (v : ServiceV T) : List (AnySite T) :=
  (rootFuns v).flatMap (·.2.row U.sites.1)

@[irreducible] def reachTys (U : ProgramUses T) (v : ServiceV T) : List Ty :=
  (rootFuns v).flatMap fun r => r.2.Γ ++ r.2.row U.tys.1

theorem ty_same_iff (a b : Ty) : (Ty.same a b).isSome = true ↔ a = b :=
  ⟨eq_of_same, fun h => h ▸ Ty_same_self a⟩

/-- The event types of the service `v` whose functions reach the sites `S`. -/
abbrev eventTys (v : ServiceV T) (S : List (AnySite T)) : List Ty :=
  dedupBy (fun a b => (Ty.same a b).isSome)
    (v.event :: S.filterMap fun ⟨_, t, _⟩ => match t with | .fn [_] (.list e) => some e | _ => none)

def _root_.Tazuna.Ir.SendSite.sitesIn (w : SendSite T) (P : List (AnySite T)) : List (AnySite T) :=
  match w.site with
  | some s => P.filter (· == s)
  | none => P

def _root_.Tazuna.Ir.SendSite.kinds (es : List Ty) (P : List (AnySite T)) (H : List HandleSite) (w : SendSite T) :
    List ((e : Ty) × OwnKind T e) :=
  (w.handlesIn H).flatMap (handleKinds es (w.sitesIn P))

/-! Order keys. They read what a type says and what a site is named, not a place in the program, so an edit to a body
moves none. -/

section
variable {v : ServiceV T} (lf : LayoutFacts v)

def _root_.Tazuna.Ir.SiteOf.order {t : Ty} (s : SiteOf T t) : String :=
  Canonical.siteName lf.table s.2.site.name

def _root_.Tazuna.Ir.Ensures.order {i o : Ty} : {j : Option Ty} → Ensures (SiteOf T) i o j → String
  | _, .command => "-"
  | _, .query s => SiteOf.order lf s

/-- A handle's name as an order key: its name first, so handles order as their names do. -/
def _root_.Tazuna.Ir.HandleName.order (n : HandleName) : String :=
  s!"{n.name.length}:{n.name} {n.module.length}:{n.module}"

def _root_.Tazuna.Ir.ExternalKind.order {e : Ty} (k : ExternalKind T e) : String :=
  s!"{k.handle.order} " ++ Canonical.ty lf.table e (Canonical.ty lf.table k.payload
    (Canonical.ty lf.table k.result (Canonical.tys lf.table k.rejection.toList ""))) ++
    k.ensures.order lf ++ " " ++ SiteOf.order lf k.onResponse

def _root_.Tazuna.Ir.OwnKind.order {e : Ty} (k : OwnKind T e) : String :=
  let (word, t) := match k.runs with
    | .command j => ("command", j)
    | .query o => ("query", o)
  s!"{word} {k.handle.order} " ++ Canonical.tys lf.table [e, k.payload, t] "" ++ SiteOf.order lf k.onResponse

def _root_.Tazuna.Ir.RequestKind.order {e : Ty} : RequestKind T e → String
  | .external k => k.order lf
  | .own k => k.order lf

/-- Those of the kinds `K` whose fields have sorts under the layout's table, each once, in the order of their order keys. -/
def RequestKinds.ordered (K : RequestKinds T) : RequestKinds T :=
  byName (fun k => k.2.order lf) (dedupBy (· == ·) (K.filter fun k => Ty.sorteds lf.table k.2.fields))

theorem RequestKinds.mem_ordered {K : RequestKinds T} {k : (e : Ty) × RequestKind T e} :
    k ∈ K.ordered lf ↔ k ∈ K ∧ Ty.sorteds lf.table k.2.fields = true := by
  rw [RequestKinds.ordered, mem_byName, mem_dedupBy (fun _ _ => beq_iff_eq), List.mem_filter]

/-- The kinds of request the service `v` makes: to externals, then to itself. -/
def requestKinds : RequestKinds T :=
  let S := reachSites lf.uses v
  let es := eventTys v S
  RequestKinds.ordered lf (es.flatMap fun e => (externalKindsAt v.declared e S).map fun k => ⟨e, .external k⟩) ++
    RequestKinds.ordered lf (((rootFuns v).flatMap fun r => (r.2.row lf.uses.sends.1).flatMap
      (SendSite.kinds es (r.2.row lf.uses.sites.1) (r.2.row lf.uses.handles.1))).map fun k => ⟨k.1, .own k.2⟩)

end

/-- The types of the values an input prove asks about carries. -/
def inputTys {v : ServiceV T} (lf : LayoutFacts v) : List Ty :=
  v.caller :: v.commands.map (·.payload) ++ lf.shapes.map (fun sh => responseTy sh.result sh.rejection) ++
    v.subscriptions.map (·.event) ++ v.machines.map (·.key)

/-- The types a step meets in running a request of the kind; an external request runs outside the service. -/
def _root_.Tazuna.Ir.RequestKind.stepTys {e : Ty} : RequestKind T e → List Ty
  | .external _ => []
  | .own k => k.stepTys

def useTys {v : ServiceV T} (lf : LayoutFacts v) (K : RequestKinds T) : List Ty :=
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
    K.flatMap (·.2.stepTys)

/-- The types a step of the service meets that have sorts, each once: adding one to a layout walks all its parts. -/
def layoutTys {v : ServiceV T} (lf : LayoutFacts v) (K : RequestKinds T) : List Ty :=
  (dedupBy (fun a b => (Ty.same a b).isSome) (stepTys v ++ reachTys lf.uses v ++ useTys lf K)).filter (Ty.sortable lf.table)

theorem mem_layoutTys {v : ServiceV T} {lf : LayoutFacts v} {K : RequestKinds T} {t : Ty} :
    t ∈ layoutTys lf K ↔ t ∈ stepTys v ++ reachTys lf.uses v ++ useTys lf K ∧ t.sortable lf.table = true := by
  rw [layoutTys, List.mem_filter, mem_dedupBy ty_same_iff]

/-- The types are read under the service's layout table, so the pending entry's variants are the service's pending
shapes. -/
def Layout.ofService {v : ServiceV T} (lf : LayoutFacts v) (sl : Slots v) : Layout T :=
  let K := requestKinds lf
  { toLayoutTypes := LayoutTypes.addTys K.fields lf.table { count := sl.count } (layoutTys lf K)
    requests := K
    written := sl.written }

@[simp] theorem ofService_count {v : ServiceV T} (lf : LayoutFacts v) (sl : Slots v) : (Layout.ofService lf sl).count = sl.count :=
  (LayoutTypes.addTys_le _ _ _ _).count

theorem ofService_has {v : ServiceV T} (lf : LayoutFacts v) (sl : Slots v) :
    ∀ t ∈ layoutTys lf (requestKinds lf), (Layout.ofService lf sl).Has lf.table t :=
  LayoutTypes.addTys_has _ _ _ _

theorem collD_of_has_list {T : TypeTable} {S : Signatures} {L : Layout S} {t : Ty} (h : L.Has T (.list t)) : ∃ x, collD L T (.list t) [t] = .ok x := by
  obtain ⟨-, ht, hc⟩ := LayoutTypes.HasWith_list.1 h
  obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hc
  obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
  exact ⟨(d, n, dt), by simp [collD, LayoutTypes.coll?_of hd hdt, need]⟩

theorem collD_of_has_table {T : TypeTable} {S : Signatures} {L : Layout S} {k w : Ty} (h : L.Has T (.table k w)) : ∃ x, collD L T
    (.table k w) [k, w] = .ok x := by
  obtain ⟨-, -, ht, hc⟩ := LayoutTypes.HasWith_table.1 h
  obtain ⟨⟨d, n⟩, hd⟩ := Option.isSome_iff_exists.1 hc
  obtain ⟨⟨dt, m⟩, hdt⟩ := Option.isSome_iff_exists.1 ht
  exact ⟨(d, n, dt), by simp [collD, LayoutTypes.coll?_of hd hdt, need]⟩

/-- Every machine table's atoms check has terms. -/
theorem atomsMachinesT_isSome {L : Layout T} {D : Dsl → List Ty → Prop} {b : TermTable} {W : AtomCheck b} {d e : Ty} :
    (ms : List (MachineV T d e)) →
    (∀ m ∈ ms, LayoutTypes.HasWith L D T m.table ∧ m.table.embeddable T = true ∧ (W.keyed = true → m.table.keysKeyable T = true)) →
    (atomsMachinesT L W ms).isSome
  | [], _ => rfl
  | m :: ms, h => by
    have hm := h m (by simp)
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.1 (atomsT_isSome (W := W) m.table hm.1 hm.2.1 hm.2.2)
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (atomsMachinesT_isSome ms (fun m' h' => h m' (by simp [h'])))
    simp [atomsMachinesT, hf, hr]

end Tazuna.Smt
