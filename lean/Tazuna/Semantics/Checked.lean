import Tazuna.Semantics.Reach
import Tazuna.Semantics.Rules
import Tazuna.Semantics.Rename
import Tazuna.Semantics.TysWithin
import Tazuna.Semantics.LoadedTys
import Tazuna.Semantics.SitesUnique

namespace Tazuna.Ir

variable {T : TypeTable}

def _root_.Tazuna.Ir.ServiceIn.stateTys {O N : Type} (v : ServiceIn T O N) : List Ty :=
  v.data :: v.machines.map (·.table) ++ pendingTys v ++ [v.event, v.caller]

/-- Whether the state's types have SMT values and well-formedness terms: no function, no type variable, and a keyable key
for every table but the pending table, whose keys are wire ids. -/
def _root_.Tazuna.Ir.ServiceIn.stateTysOk {O N : Type} (v : ServiceIn T O N) : Bool :=
  v.stateTys.all fun t => t.embeddable T && t.keysKeyable T

def _root_.Tazuna.Ir.ServiceIn.loadedTys {O N : Type} (v : ServiceIn T O N) : Bool :=
  v.stateTys.all (·.embeddable T)

/-- The types whose values cross the wire into or out of the service: its own lines' (`lineTypes`), its subscriptions'
events, the payloads, results and rejections of what it may request, and its machines' keys, which timer lines name. -/
def _root_.Tazuna.Ir.ServiceIn.wireTys {O N : Type} (v : ServiceIn T O N) : List Ty :=
  v.lineTypes.map (·.2) ++ v.subscriptions.map (·.event) ++
    v.declared.flatMap (fun (_, d) => match d with
      | .externalCommand _ i o j _ => [i, o, j]
      | .externalQuery _ i o _ _ => [i, o]
      | _ => []) ++
    v.machines.map (·.key)

theorem _root_.Tazuna.Ir.ServiceIn.wire_of_line {O N : Type} {v : ServiceIn T O N} {what : String} {t : Ty} (h : (what, t) ∈ v.lineTypes) :
    t ∈ v.wireTys :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, h, rfl⟩)))

/-- Whether every wire type has a wire form for each of its values (`Ty.encodes`) and the canonical order with `==`
as its equality (`Ty.comparable`), so a value written reads back as the same value. -/
def _root_.Tazuna.Ir.ServiceIn.wireOk {O N : Type} (v : ServiceIn T O N) : Bool :=
  v.wireTys.all fun t => t.encodes T && t.comparable T

structure Checked (P : List (AnySite T)) (W : NodeRef → Prop) (v : ServiceV T) : Prop where
  sites : SitesUnique P
  reach : v.Reach P W
  keys : ∀ m ∈ v.machines, m.key.orderable T = true
  outputs : ∀ x ∈ v.queries, x.result.isFn = false
  ownOutputs : ∀ x ∈ v.ownQueries, x.result.isFn = false
  stored : v.data.isPlain T = true ∧ ∀ m ∈ v.machines, m.state.isPlain T = true
  /-- Not a rule of check's: a stored type is plain and loaded from the table, so it has a wire form
  (`Ty.encodes_of_isPlain`). -/
  storedWire : v.data.encodes T = true ∧ ∀ m ∈ v.machines, m.state.encodes T = true
  sends : ∀ h ∈ v.sentHandles, v.lists h = true
  /-- Not a rule of check's: the loader builds every type of a program's values from the type table, and the program
  from ground instances (`loadedTys_of`). -/
  loaded : v.loadedTys = true
  keysKeyable : v.data.keysKeyable T = true ∧ (∀ m ∈ v.machines, m.state.keysKeyable T = true) ∧
    ∀ t ∈ pendingTys v, t.keysKeyable T = true
  wireKeysKeyable : ∀ t ∈ v.wireTys, t.keysKeyable T = true
  /-- Not a rule of check's either: check's wireType rule leaves no function or fresh-id source on the wire
  (`wireTys_isPlain`), and loading gives the rest (`wireOk_of`). -/
  wire : v.wireOk = true
  requests : (v.commands.map (·.name) ++ v.queries.map (·.name) ++ v.ownCommands.map (·.name) ++
    v.ownQueries.map (·.name)).Nodup
  declaredOnce : (v.declared.map fun xd => (xd.1, xd.2.name)).Nodup
  subscriptions : v.eventNames.Nodup
  machineNames : (v.machines.map (·.name)).Nodup
  idle : ∀ m ∈ v.machines, m.instances.fn (v.initial, ()) = []
  initHolds : Step.broken (rulesAt v.invariants v.initial) = []

theorem Checked.wireTys_isPlain {P : List (AnySite T)} {W : NodeRef → Prop} {v : ServiceV T} (hk : Checked P W v) :
    ∀ t ∈ v.wireTys, t.isPlain T = true :=
  fun t ht => Ty.isPlain_of_encodes t (by
    have := List.all_eq_true.1 hk.wire t ht
    simp only [Bool.and_eq_true] at this; exact this.1)

theorem Checked.stateTysOk {P : List (AnySite T)} {W : NodeRef → Prop} {v : ServiceV T}
    (hk : Checked P W v) : v.stateTysOk = true := by
  have hl := hk.loaded
  obtain ⟨hr, hm, hpk⟩ := hk.keysKeyable
  simp only [ServiceIn.loadedTys, ServiceIn.stateTys, List.all_eq_true] at hl
  simp only [ServiceIn.stateTysOk, ServiceIn.stateTys, List.all_eq_true, Bool.and_eq_true]
  intro t ht
  refine ⟨hl t ht, ?_⟩
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at ht
  rcases ht with ((rfl | ⟨m, hmm, rfl⟩) | ht) | rfl | rfl
  · exact hr
  · simp only [MachineV.table, Ty.keysKeyable_table, Bool.and_eq_true]
    exact ⟨Ty.isKeyable_of_orderable _ (hk.keys m hmm), hm m hmm⟩
  · exact hpk t ht
  · exact hk.wireKeysKeyable _ (ServiceIn.wire_of_line (what := "event") (by simp [ServiceIn.lineTypes]))
  · exact hk.wireKeysKeyable _ (ServiceIn.wire_of_line (what := "caller") (by simp [ServiceIn.lineTypes]))

theorem stateTysOk_iff {v : ServiceV T} : v.stateTysOk = true ↔
    (v.data.embeddable T = true ∧ v.data.keysKeyable T = true) ∧
      (∀ m ∈ v.machines, m.table.embeddable T = true ∧ m.table.keysKeyable T = true) ∧
      (∀ t ∈ pendingTys v, t.embeddable T = true ∧ t.keysKeyable T = true) ∧
      (v.event.embeddable T = true ∧ v.event.keysKeyable T = true) ∧ (v.caller.embeddable T = true ∧ v.caller.keysKeyable T = true) := by
  simp [ServiceIn.stateTysOk, ServiceIn.stateTys, forall_and, and_assoc]

theorem Checked.machines {P : List (AnySite T)} {W : NodeRef → Prop} {v : ServiceV T}
    (hk : Checked P W v) : ∀ m ∈ v.machines, m.Reach P W := hk.reach.machines

theorem Checked.reactions {P : List (AnySite T)} {W : NodeRef → Prop} {v : ServiceV T}
    (hk : Checked P W v) : ∀ x ∈ v.reactions, x.Reach P W := hk.reach.reactions

theorem Checked.dataComparable {P : List (AnySite T)} {W : NodeRef → Prop} {v : ServiceV T}
    (hk : Checked P W v) : v.data.comparable T = true := by
  exact comparable_of_embeddable _ (stateTysOk_iff.1 hk.stateTysOk).1.1

theorem Checked.keyComparable {P : List (AnySite T)} {W : NodeRef → Prop} {v : ServiceV T}
    (hk : Checked P W v) : ∀ m ∈ v.machines, m.key.comparable T = true :=
  fun m hm => comparable_of_orderable _ (hk.keys m hm)

theorem Checked.machinesComparable {P : List (AnySite T)} {W : NodeRef → Prop} {v : ServiceV T}
    (hk : Checked P W v) : ∀ m ∈ v.machines, m.key.comparable T = true ∧ m.state.comparable T = true := fun m hm => by
  refine ⟨hk.keyComparable m hm, ?_⟩
  have hm' := ((stateTysOk_iff.1 hk.stateTysOk).2.1 m hm).1
  simp only [MachineV.table, Ty.embeddable_table, Bool.and_eq_true] at hm'
  exact comparable_of_embeddable _ hm'.2

def _root_.Tazuna.Ir.HandleSite.Named (s : SpecV T) (h : HandleSite) : Prop :=
  (!h.kind.isExternal || s.services.all fun v => v.declared.any fun (_, d) => h.declaredBy h.handle d) = true

/-- A spec that passed check: its program, whose root is `spec()` or a model function, the spec it gives (a model's
spec, whose scope stays beside it), and what check established of each of its services and of each handle the program
makes; and that each service's parts relate to themselves under every renaming, as evaluating the root relates it to
itself (`Defs.get_rel`). -/
structure CheckedSpec (T : TypeTable) where
  root : Ty
  program : Program T root
  spec : SpecV T
  /-- Holds of each construct the program and the spec name: that its place is written. -/
  W : NodeRef → Prop
  placed : program.defs.Placed W
  checked : ∀ v ∈ spec.services, Checked program.defs.sites W v
  handles : ∀ h ∈ program.defs.handles, h.Named spec
  self : ∀ R : ValRen, ∀ v ∈ spec.services, v.Self R
  /-- Every type each service's structure names is a ground type of the table, as evaluation keeps `TysIn`
  (`Program.tysIn`). -/
  ok : ∀ v ∈ spec.services, v.TysWithin (Ty.Ok T true)

theorem CheckedSpec.within (c : CheckedSpec T) : ∀ v ∈ c.spec.services, v.TysWithin (·.within T.size = true) :=
  fun v hv => (c.ok v hv).mono fun _ h => h.within

theorem CheckedSpec.tys (c : CheckedSpec T) : c.program.TysWithin := c.program.tysWithin
abbrev CheckedSpec.P (c : CheckedSpec T) : List (AnySite T) := c.program.defs.sites

theorem none_of_ite {α : Type} {c : Prop} [Decidable c] {x : α} (h : (if c then none else some x) = none) : c := by
  split at h
  · assumption
  · cases h

section
variable {s : UnresolvedSpec T} {handles : List (NodeRef × HandleSite)} {P : List (AnySite T)} {W : NodeRef → Prop}
  {sent : (v : UnresolvedService T) → v ∈ s.services → List HandleSite}

theorem spec_nil (h : UnresolvedSpec.illegal s handles P sent = []) {r : SpecFindings → List Finding}
    (hr : r ∈ SpecFindings.rules) : r (s.findings handles P sent) = [] :=
  nil_of_rules h hr

theorem service_nil (h : UnresolvedSpec.illegal s handles P sent = []) {v : UnresolvedService T} (hv : v ∈ s.services)
    {r : ServiceFindings → List Finding} (hr : r ∈ ServiceFindings.rules) : r v.findings = [] :=
  nil_of_rules (List.flatMap_eq_nil_iff.1 (spec_nil h (r := SpecFindings.perService) (by simp [SpecFindings.rules])) v hv) hr

theorem external_nil (h : UnresolvedSpec.illegal s handles P sent = []) {x : ExternalV T} (hx : x ∈ s.externals)
    {r : ExternalFindings → List Finding} (hr : r ∈ ExternalFindings.rules) : r x.findings = [] :=
  nil_of_rules (List.flatMap_eq_nil_iff.1 (spec_nil h (r := SpecFindings.perExternal) (by simp [SpecFindings.rules])) x hx) hr

end

section
variable {s : UnresolvedSpec T} {handles : List (NodeRef × HandleSite)} {P : List (AnySite T)} {W : NodeRef → Prop}
  {sent : (v : UnresolvedService T) → v ∈ s.services → List HandleSite}

theorem wireTys_of (p : Ty → Bool) (own : ∀ w ∈ s.services, ∀ x ∈ w.lineTypesAt ++ w.topicsAt, p x.ty = true)
    (ext : ∀ x ∈ s.externals, ∀ d ∈ x.declarations, ∀ t ∈ d.wireTypes, p t = true) {v : UnresolvedService T} (hv : v ∈ s.services)
    (topicsDeclared : ∀ sub ∈ v.subscriptions, sub.declaredBy.isSome = true) (keys : ∀ m ∈ v.machines, p m.key = true) :
    ∀ t ∈ v.wireTys, p t = true := by
  intro t ht
  have own' : ∀ w ∈ s.services, ∀ t, t ∈ w.lineTypes.map (·.2) ++ w.topics.map (·.2) → p t = true :=
      fun w hw t hp => by
    rw [← ServiceIn.lineTypesAt_tys, ← ServiceIn.topicsAt_tys, ← List.map_append] at hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact own w hw x hx
  simp only [ServiceIn.wireTys, List.mem_append, List.mem_flatMap, List.mem_map] at ht
  rcases ht with (((⟨⟨what, _⟩, hl, rfl⟩ | ⟨sub, hsub, rfl⟩) | ⟨⟨x, d⟩, hd, ht⟩) | ⟨m, hm, rfl⟩)
  · exact own' v hv _ (List.mem_append_left _ (List.mem_map_of_mem hl))
  · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (topicsDeclared sub hsub)
    rcases List.mem_append.1 (s.topicsDeclared v hv sub hsub o ho) with hm | hm
    · obtain ⟨w, hw, hm⟩ := List.mem_flatMap.1 hm
      obtain ⟨⟨n', u'⟩, hm', he⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, -, hu⟩ := he
      subst hu
      exact own' w hw _ (List.mem_append_right _ (List.mem_map.2 ⟨(n', sub.event), hm', rfl⟩))
    · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 hm
      obtain ⟨d, hd, hdu⟩ := List.mem_filterMap.1 hm
      cases d with
      | topic n' u' _ =>
        simp only [DeclaredV.topic?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdu
        obtain ⟨-, rfl, rfl⟩ := hdu
        exact ext x hx _ hd _ (by simp [DeclaredV.wireTypes, DeclaredV.types])
      | _ => simp [DeclaredV.topic?] at hdu
  · obtain ⟨y, hy, hm⟩ := List.mem_flatMap.1 ((s.declared v hv).mem_iff.1 hd)
    obtain ⟨d', hd', hdd⟩ := List.mem_map.1 hm
    cases hdd
    cases d with
    | externalCommand _ i o j _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      exact ext y hy _ hd' t (by simp [DeclaredV.wireTypes, DeclaredV.types, ht])
    | externalQuery _ i o _ _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      exact ext y hy _ hd' t (by simp [DeclaredV.wireTypes, DeclaredV.types, ht])
    | _ => simp at ht
  · exact keys m hm

theorem topicsDeclared_of (h : UnresolvedSpec.illegal s handles P sent = []) {v : UnresolvedService T} (hv : v ∈ s.services) :
    ∀ sub ∈ v.subscriptions, sub.declaredBy.isSome = true := fun sub hsub =>
  none_of_ite (List.filterMap_eq_nil_iff.1
    (service_nil h hv (r := ServiceFindings.unknown) (by simp [ServiceFindings.rules])) sub hsub)

theorem wireTys_isPlain (h : UnresolvedSpec.illegal s handles P sent = []) : ∀ v ∈ s.services, ∀ t ∈ v.wireTys, t.isPlain T = true :=
  fun v hv => wireTys_of (Ty.isPlain T)
    (fun w hw x hx => none_of_ite (List.filterMap_eq_nil_iff.1
      (service_nil h hw (r := ServiceFindings.wireTypes) (by simp [ServiceFindings.rules])) x hx))
    (fun x hx d hd => by
      have hext := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1
        (external_nil h hx (r := ExternalFindings.wireTypes) (by simp [ExternalFindings.rules]))) d hd
      simpa using hext)
    hv (topicsDeclared_of h hv) fun m hm => by
      have hk := none_of_ite (List.filterMap_eq_nil_iff.1
        (service_nil h hv (r := ServiceFindings.keys) (by simp [ServiceFindings.rules])) m hm)
      exact isPlain_of_orderable _ hk

theorem wireTys_keysKeyable (h : UnresolvedSpec.illegal s handles P sent = []) :
    ∀ v ∈ s.services, ∀ t ∈ v.wireTys, t.keysKeyable T = true :=
  fun v hv => wireTys_of (Ty.keysKeyable T)
    (fun w hw x hx => none_of_ite (List.filterMap_eq_nil_iff.1
      (service_nil h hw (r := ServiceFindings.tableKeys) (by simp [ServiceFindings.rules])) x
      (List.mem_append_left _ (List.mem_append_left _ hx))))
    (fun x hx d hd => by
      have hext := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1
        (external_nil h hx (r := ExternalFindings.tableKeys) (by simp [ExternalFindings.rules]))) d hd
      simpa using hext)
    hv (topicsDeclared_of h hv) fun m hm => none_of_ite (List.filterMap_eq_nil_iff.1
      (service_nil h hv (r := ServiceFindings.tableKeys) (by simp [ServiceFindings.rules])) _
      (List.mem_append_right _ (List.mem_map_of_mem (f := fun m => (⟨m.key, m.place, .key, m.name⟩ : TypeAt)) hm)))
end

theorem shapes_inSites {O N : Type} {v : ServiceIn T O N} {P : List (AnySite T)} {W : NodeRef → Prop} (hv : v.Reach P W)
    {sh : PendingShape T v.event} (h : sh ∈ shapes v) : sh.InSites P :=
  allShapes_inSites hv (allShapes_of_mem h)

theorem pendingEntry_keysKeyable {s : UnresolvedSpec T} {handles : List (NodeRef × HandleSite)} {P : List (AnySite T)}
    {W : NodeRef → Prop}
    {sent : (v : UnresolvedService T) → v ∈ s.services → List HandleSite} (h : UnresolvedSpec.illegal s handles P sent = []) {v : UnresolvedService T}
    (hv : v ∈ s.services) (hreach : v.Reach P W) : ∀ t ∈ pendingTys v, t.keysKeyable T = true := by
  have hcap : ∀ x ∈ structureFreeSites P, (Ty.tuple x.1).keysKeyable T = true := fun ⟨Γ, t, site⟩ hx =>
    none_of_ite (List.filterMap_eq_nil_iff.1
      (spec_nil h (r := SpecFindings.capturedKeys) (by simp [SpecFindings.rules])) ⟨Γ, t, site⟩ hx)
  have hdecl : ∀ xd ∈ v.declared, ∀ t ∈ xd.2.wireTypes, t.keysKeyable T = true := by
    intro xd hxd t ht
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 ((s.declared v hv).mem_iff.1 hxd)
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
    have hext := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1
      (external_nil h hx (r := ExternalFindings.tableKeys) (by simp [ExternalFindings.rules]))) d hd
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hext
    exact hext t ht
  have hkeys := List.filterMap_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.keys) (by simp [ServiceFindings.rules]))
  intro t ht
  obtain ⟨sh, hsh, ht⟩ := List.mem_flatMap.1 ht
  refine Ty.keysKeyables_iff.1 (?_ : Ty.keysKeyables T sh.fields = true) t ht
  obtain ⟨⟨ks, snd, S⟩, hS, hks, -, xd, hxd, hi⟩ := shapes_from (allShapes_of_mem hsh)
  have hin := shapes_inSites hreach hsh
  have hk : (Ty.tuple sh.ks).keysKeyable T = true := by
    rw [hks]
    simp only [requesterShapes, List.mem_append, List.mem_map] at hS
    rcases hS with ⟨m, hm, he⟩ | ⟨x, hx, he⟩ <;> cases he
    · have hm := none_of_ite (hkeys m hm)
      simp [keysKeyable_of_isKeyable _ (Ty.isKeyable_of_orderable _ hm)]
    · simp
  have hens : (Ty.tuple sh.ensuresΓ).keysKeyable T = true := by
    show (Ty.tuple sh.ensures.capturedΓ).keysKeyable T = true
    rcases sh.ensures.capturedΓ_cases with he | ⟨es, hes, he⟩
    · rw [he]; simp
    · rw [he]; exact hcap ⟨es.1, _, es.2⟩ (mem_structureFreeSites.2 (hin.2 es hes))
  have hans := hcap ⟨sh.responseΓ, _, sh.onResponse⟩ (mem_structureFreeSites.2 hin.1)
  simp only [PendingShape.fields, ExternalShape.fields, Ty.keysKeyables_cons, Ty.keysKeyables_nil, Bool.and_true,
    Bool.and_eq_true]
  exact ⟨hk, hdecl xd hxd _ hi, hens, hans⟩

theorem line_ok {T : TypeTable} {O N : Type} {v : ServiceIn T O N} (hw : v.TysWithin (Ty.Ok T true)) {what : String} {t : Ty}
    (h : (what, t) ∈ v.lineTypes) : Ty.Ok T true t := by
  simp only [ServiceIn.lineTypes, List.mem_append, List.mem_cons, List.mem_flatMap, Prod.mk.injEq, List.not_mem_nil,
    or_false] at h
  rcases h with (((((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨c, hc, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩) | ⟨q, hq, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩) |
    ⟨c, hc, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩) | ⟨q, hq, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩)
  · exact hw.decl.caller
  · exact hw.decl.event
  · exact (hw.command hc).1
  · exact (hw.command hc).2
  · exact (hw.query hq).1
  · exact (hw.query hq).2
  · exact (hw.ownCommand hc).1
  · exact (hw.ownCommand hc).2
  · exact (hw.ownQuery hq).1
  · exact (hw.ownQuery hq).2

theorem wireTys_ok {T : TypeTable} {s : UnresolvedSpec T} (hQ : s.TysWithin (Ty.Ok T true)) :
    ∀ v ∈ s.services, ∀ t ∈ v.wireTys, Ty.Ok T true t := by
  intro v hv t ht
  have hw := hQ.services v hv
  simp only [ServiceIn.wireTys, List.mem_append, List.mem_flatMap, List.mem_map] at ht
  rcases ht with (((⟨⟨what, _⟩, hl, rfl⟩ | ⟨sub, hsub, rfl⟩) | ⟨⟨x, d⟩, hd, ht⟩) | ⟨m, hm, rfl⟩)
  · exact line_ok hw hl
  · exact hw.decl.subscriptions sub hsub
  · have hdw := DeclaredV.TysWithin.wire (hw.declared _ hd)
    cases d with
    | externalCommand _ i o j _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      exact hdw t (by simp [DeclaredV.wireTypes, DeclaredV.types, ht])
    | externalQuery _ i o _ _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      exact hdw t (by simp [DeclaredV.wireTypes, DeclaredV.types, ht])
    | _ => simp at ht
  · exact (hw.decl.machines m hm).1

theorem wireOk_of {T : TypeTable} {s : UnresolvedSpec T} {handles : List (NodeRef × HandleSite)} {P : List (AnySite T)}
    {sent : (v : UnresolvedService T) → v ∈ s.services → List HandleSite} (hT : TableOk T) (h : UnresolvedSpec.illegal s handles P sent = [])
    (hQ : s.TysWithin (Ty.Ok T true)) : ∀ v ∈ s.services, v.wireOk = true := by
  intro v hv
  simp only [ServiceIn.wireOk, List.all_eq_true, Bool.and_eq_true]
  intro t ht
  have hw := wireTys_isPlain h v hv t ht
  obtain ⟨-, ha, hp⟩ := wireTys_ok hQ v hv t ht
  exact ⟨Ty.encodes_of_isPlain hT t hw (hp rfl) ha,
    comparable_of_embeddable t (Ty.embeddable_of_isPlain hT hw (hp rfl) ha)⟩

/-- Each pending shape's fields are ground: a machine's key, a request's payload and the captured context of a site are,
so the pending declaration needs no parameter. -/
theorem shapes_ground {O N : Type} {v : ServiceIn T O N} {P : List (AnySite T)} {W : NodeRef → Prop}
    (hw : v.TysWithin (Ty.Ok T true))
    (hsites : ∀ x ∈ P, (Ty.tuple x.Γ).paramsBelow 0 = true) (hreach : v.Reach P W) :
    ∀ sh ∈ shapes v, ∀ t ∈ sh.fields, t.paramsBelow 0 = true := by
  intro sh hsh t ht
  obtain ⟨⟨ks, snd, S⟩, hS, hks, -, xd, hxd, hi⟩ := shapes_from (allShapes_of_mem hsh)
  have hin := shapes_inSites hreach hsh
  simp only [PendingShape.fields, ExternalShape.fields, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · rw [hks]
    simp only [requesterShapes, List.mem_append, List.mem_map] at hS
    rcases hS with ⟨m, hm, he⟩ | ⟨x, hx, he⟩ <;> cases he
    · simp [Ty.paramsBelow, Ty.paramsBelows, (hw.decl.machines m hm).1.below rfl]
    · rfl
  · exact (DeclaredV.TysWithin.wire (hw.declared _ hxd) _ hi).below rfl
  · show (Ty.tuple sh.ensures.capturedΓ).paramsBelow 0 = true
    rcases sh.ensures.capturedΓ_cases with he | ⟨es, hes, he⟩
    · rw [he]; rfl
    · rw [he]; exact hsites _ (hin.2 es hes)
  · exact hsites _ hin.1

theorem pendingTys_embeddable {T : TypeTable} {s : UnresolvedSpec T} {handles : List (NodeRef × HandleSite)}
    {P : List (AnySite T)} {W : NodeRef → Prop}
    {sent : (v : UnresolvedService T) → v ∈ s.services → List HandleSite} (hT : TableOk T) (h : UnresolvedSpec.illegal s handles P sent = [])
    (hQ : s.TysWithin (Ty.Ok T true)) (hsites : ∀ x ∈ P, (Ty.tuple x.Γ).paramsBelow 0 = true ∧ (Ty.tuple x.Γ).declOk T.toList = true) {v : UnresolvedService T}
    (hv : v ∈ s.services) (hreach : v.Reach P W) : ∀ t ∈ pendingTys v, t.embeddable T = true := by
  have hw := hQ.services v hv
  have hkeys := List.filterMap_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.keys) (by simp [ServiceFindings.rules]))
  have hfield : ∀ sh ∈ shapes v, ∀ t ∈ sh.fields, t.holdsFn T = false ∧ t.declOk T.toList = true := by
    intro sh hsh t ht
    obtain ⟨⟨ks, snd, S⟩, hS, hks, -, xd, hxd, hi⟩ := shapes_from (allShapes_of_mem hsh)
    have hin := shapes_inSites hreach hsh
    have hsite : ∀ x ∈ P, (Ty.tuple x.Γ).holdsFn T = false ∧ (Ty.tuple x.Γ).declOk T.toList = true :=
      fun x hx => ⟨x.source.hF, (hsites x hx).2⟩
    simp only [PendingShape.fields, ExternalShape.fields, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · rw [hks]
      simp only [requesterShapes, List.mem_append, List.mem_map] at hS
      rcases hS with ⟨m, hm, he⟩ | ⟨x, hx, he⟩ <;> cases he
      · have hm' := none_of_ite (hkeys m hm)
        have hd := Ty.isStructureFree_of_isPlain _ (isPlain_of_orderable _ hm')
        simp [Ty.declOk, Ty.declOks, hd.2, (hw.decl.machines m hm).1.decl]
      · exact ⟨rfl, rfl⟩
    · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 ((s.declared v hv).mem_iff.1 hxd)
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
      have hext := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1
        (external_nil h hx (r := ExternalFindings.wireTypes) (by simp [ExternalFindings.rules]))) d hd
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hext
      exact ⟨(Ty.isStructureFree_of_isPlain _ (hext _ hi)).2, (DeclaredV.TysWithin.wire (hw.declared _ hxd) _ hi).decl⟩
    · show (Ty.tuple sh.ensures.capturedΓ).holdsFn T = false ∧ (Ty.tuple sh.ensures.capturedΓ).declOk T.toList = true
      rcases sh.ensures.capturedΓ_cases with he | ⟨es, hes, he⟩
      · rw [he]; exact ⟨rfl, rfl⟩
      · rw [he]; exact hsite _ (hin.2 es hes)
    · exact hsite _ hin.1
  intro t ht
  obtain ⟨sh, hsh, ht⟩ := List.mem_flatMap.1 ht
  have hs := Ty.isStructureFrees_iff.1 (by simpa using sh.hStructureFree) t ht
  obtain ⟨hf, hd⟩ := hfield sh hsh t ht
  exact Ty.embeddable_of_ground hT hs hf (shapes_ground hw (fun x hx => (hsites x hx).1) hreach sh hsh t ht) hd

theorem loadedTys_of {T : TypeTable} {s : UnresolvedSpec T} {handles : List (NodeRef × HandleSite)}
    {P : List (AnySite T)} {W : NodeRef → Prop}
    {sent : (v : UnresolvedService T) → v ∈ s.services → List HandleSite} (hT : TableOk T) (h : UnresolvedSpec.illegal s handles P sent = [])
    (hQ : s.TysWithin (Ty.Ok T true)) (hsites : ∀ x ∈ P, (Ty.tuple x.Γ).paramsBelow 0 = true ∧ (Ty.tuple x.Γ).declOk T.toList = true)
    (hreach : ∀ v ∈ s.services, v.Reach P W) : ∀ v ∈ s.services, v.loadedTys = true := by
  intro v hv
  have hw := hQ.services v hv
  have hstate := List.filterMap_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.stateTypes) (by simp [ServiceFindings.rules]))
  have hkeys := List.filterMap_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.keys) (by simp [ServiceFindings.rules]))
  have hline : ∀ what t, (what, t) ∈ v.lineTypes → t.isPlain T = true := fun what t hl =>
    wireTys_isPlain h v hv t (ServiceIn.wire_of_line hl)
  simp only [ServiceIn.loadedTys, ServiceIn.stateTys, List.all_eq_true, List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false]
  rintro t (((rfl | ⟨m, hm, rfl⟩) | ht) | rfl | rfl)
  · exact Ty.embeddable_of_isPlain hT (none_of_ite (hstate ⟨v.data, v.place, .data, v.name⟩ (by simp [ServiceIn.stateTypesAt])))
      (hw.decl.data.below rfl) hw.decl.data.decl
  · have hk := none_of_ite (hkeys m hm)
    simp only [MachineV.table, Ty.embeddable_table, Bool.and_eq_true]
    exact ⟨Ty.embeddable_of_isPlain hT (isPlain_of_orderable _ hk) ((hw.decl.machines m hm).1.below rfl)
        (hw.decl.machines m hm).1.decl,
      Ty.embeddable_of_isPlain hT (none_of_ite (hstate ⟨m.state, m.place, .state, m.name⟩ (List.mem_cons_of_mem _
          (List.mem_map_of_mem (f := fun m => (⟨m.state, m.place, .state, m.name⟩ : TypeAt)) hm))))
        ((hw.decl.machines m hm).2.below rfl) (hw.decl.machines m hm).2.decl⟩
  · exact pendingTys_embeddable hT h hQ hsites hv (hreach v hv) t ht
  · exact Ty.embeddable_of_isPlain hT (hline "event" _ (by simp [ServiceIn.lineTypes])) (hw.decl.event.below rfl)
      hw.decl.event.decl
  · exact Ty.embeddable_of_isPlain hT (hline "caller" _ (by simp [ServiceIn.lineTypes])) (hw.decl.caller.below rfl)
      hw.decl.caller.decl

theorem map_pmap_congr {α β γ : Type} {p : α → Prop} (f : ∀ a, p a → β) (g : β → γ) (g' : α → γ) :
    (l : List α) → (H : ∀ a ∈ l, p a) → (∀ a (ha : a ∈ l), g (f a (H a ha)) = g' a) → (l.pmap f H).map g = l.map g'
  | [], _, _ => rfl
  | a :: l, H, h => by
    simp only [List.pmap, List.map_cons, h a List.mem_cons_self]
    exact congrArg _ (map_pmap_congr f g g' l _ fun b hb => h b (List.mem_cons_of_mem _ hb))

section resolve
variable {u : UnresolvedService T} {hu : ∀ sub ∈ u.subscriptions, sub.declaredBy.isSome = true}

theorem UnresolvedService.mem_subscriptions_resolve {x : SubscriptionV T String u.event}
    (hx : x ∈ (u.resolve hu).subscriptions) : ∃ y ∈ u.subscriptions, x.toSubscriptionDecl = y.toSubscriptionDecl := by
  obtain ⟨y, hy, rfl⟩ := List.mem_pmap.1 hx
  exact ⟨y, hy, rfl⟩

theorem UnresolvedService.mem_deadlines_resolve {x : DeadlineV T Nat u.data u.event}
    (hx : x ∈ (u.resolve hu).deadlines) : ∃ y ∈ u.deadlines, x = { y with within := y.within.toNat } := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  exact ⟨y, hy, rfl⟩

theorem UnresolvedService.reach_resolve {P : List (AnySite T)} {W : NodeRef → Prop} (h : u.Reach P W) :
    (u.resolve hu).Reach P W := by
  refine ⟨h.machines, h.reactions, h.apply, h.invariants, h.declarations, fun x hx => ?_, fun r hr => ?_, h.place⟩
  · obtain ⟨y, hy, he⟩ := UnresolvedService.mem_subscriptions_resolve hx
    exact he ▸ h.subscriptions y hy
  · obtain ⟨y, hy, rfl⟩ := UnresolvedService.mem_deadlines_resolve hr
    exact ⟨(h.deadlines y hy).after, (h.deadlines y hy).then_, (h.deadlines y hy).at_, (h.deadlines y hy).place⟩

theorem UnresolvedService.self_resolve {R : ValRen} (h : u.Self R) : (u.resolve hu).Self R := by
  refine ⟨h.initial, h.apply, fun x hx => ?_, h.commands, h.queries, h.ownCommands, h.ownQueries, h.machines,
    h.reactions, fun r hr => ?_, h.invariants⟩
  · obtain ⟨y, hy, he⟩ := UnresolvedService.mem_subscriptions_resolve hx
    exact he ▸ h.subscriptions y hy
  · obtain ⟨y, hy, rfl⟩ := UnresolvedService.mem_deadlines_resolve hr
    exact ⟨(h.deadlines y hy).after, (h.deadlines y hy).then_, (h.deadlines y hy).at_⟩

theorem UnresolvedService.tysWithin_resolve {Q : Ty → Prop} (h : u.TysWithin Q) : (u.resolve hu).TysWithin Q := by
  refine ⟨⟨h.decl.data, h.decl.event, h.decl.caller, h.decl.machines, h.decl.declarations, fun x hx => ?_⟩, h.declared⟩
  obtain ⟨y, hy, he⟩ := UnresolvedService.mem_subscriptions_resolve hx
  exact he ▸ h.decl.subscriptions y hy

theorem UnresolvedService.rootFuns_resolve : rootFuns (u.resolve hu) = rootFuns u := by
  have hs : (u.resolve hu).subscriptions.map (·.wrap.any) = u.subscriptions.map (·.wrap.any) :=
    map_pmap_congr _ _ _ _ _ fun _ _ => rfl
  simp only [rootFuns, hs]
  exact congrArg (_ ++ ·) (List.flatMap_map ..)

theorem UnresolvedService.sentHandles_resolve : (u.resolve hu).sentHandles = u.sentHandles := by
  simp only [ServiceIn.sentHandles, UnresolvedService.rootFuns_resolve]

theorem UnresolvedService.wireTys_resolve : (u.resolve hu).wireTys = u.wireTys := by
  have hs : (u.resolve hu).subscriptions.map (·.event) = u.subscriptions.map (·.event) :=
    map_pmap_congr _ _ _ _ _ fun _ _ => rfl
  simp only [ServiceIn.wireTys, hs]
  rfl

theorem UnresolvedService.eventNames_resolve : (u.resolve hu).eventNames = u.eventNames := by
  refine map_pmap_congr _ _ _ _ hu fun sub hs => ?_
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (hu sub hs)
  simp only [ServiceV.eventName, UnresolvedService.eventName, ho, Option.get_some]

end resolve

/-- The spec check gives a spec of no findings: each subscription's owner found (`topicsDeclared_of`). -/
abbrev UnresolvedSpec.resolveChecked {s : UnresolvedSpec T} {handles : List (NodeRef × HandleSite)} {P : List (AnySite T)}
    {sent : (v : UnresolvedService T) → v ∈ s.services → List HandleSite} (h : UnresolvedSpec.illegal s handles P sent = []) : SpecV T :=
  s.resolve fun _ hv => topicsDeclared_of h hv

theorem check_ok {T : TypeTable} {W : NodeRef → Prop} {r : Ty} (p : Program T r) {s : UnresolvedSpec T}
    {handles : List (NodeRef × HandleSite)}
    (hreach : ∀ v ∈ s.services, v.Reach p.defs.sites W) (hQ : s.TysWithin (Ty.Ok T true))
    {sent : (v : UnresolvedService T) → v ∈ s.services → List HandleSite} (hsentEq : ∀ v hv, sent v hv = v.sentHandles)
    (h : UnresolvedSpec.illegal s handles p.defs.sites sent = []) :
    ∀ v ∈ (UnresolvedSpec.resolveChecked h).services, Checked p.defs.sites W v := by
  have hP := p.sitesUnique
  have hsites : ∀ x ∈ p.defs.sites, (Ty.tuple x.Γ).paramsBelow 0 = true ∧ (Ty.tuple x.Γ).declOk T.toList = true :=
    fun x hx => ⟨(p.sitesOk x hx).below rfl, (p.sitesOk x hx).decl⟩
  have hloaded := loadedTys_of p.table h hQ hsites hreach
  have hok := wireOk_of p.table h hQ
  intro w hw
  obtain ⟨v, hv, rfl⟩ := UnresolvedSpec.mem_resolve hw
  have hsent : ∀ x (hx : x ∈ sent v hv), _ := fun x hx => List.filterMap_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1
    (spec_nil h (r := SpecFindings.unlistedSends) (by simp [SpecFindings.rules])) ⟨v, hv⟩ (List.mem_attach _ _))
    ⟨x, hx⟩ (List.mem_attach _ _)
  have hkeys := List.filterMap_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.keys) (by simp [ServiceFindings.rules]))
  have hstate := List.filterMap_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.stateTypes) (by simp [ServiceFindings.rules]))
  have hplain := List.filterMap_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.wireTypes) (by simp [ServiceFindings.rules]))
  have hnames : (v.declaredNames.map (·.1)).Nodup := nodup_of_laterDups
    (List.map_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.names) (by simp [ServiceFindings.rules])))
  simp only [ServiceIn.declaredNames, List.map_append] at hnames
  have hinits := List.filterMap_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.inits) (by simp [ServiceFindings.rules]))
  have htables := List.filterMap_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.tableKeys) (by simp [ServiceFindings.rules]))
  refine ⟨hP, UnresolvedService.reach_resolve (hreach v hv), fun m hm => ?_, fun q hq => ?_, fun q hq => ?_,
    ⟨?_, fun m hm => ?_⟩, ⟨?_, fun m hm => ?_⟩, fun x hx => ?_, hloaded v hv, ⟨?_, fun m hm => ?_, pendingEntry_keysKeyable h hv (hreach v hv)⟩,
    UnresolvedService.wireTys_resolve ▸ wireTys_keysKeyable h v hv, ?_, ?_, ?_, ?_,
    ?_, fun m hm => ?_, ?_⟩
  · exact none_of_ite (hkeys m hm)
  · exact isFn_of_isPlain _ (none_of_ite (hplain ⟨q.result, q.place, .result, q.name⟩
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hq, by simp⟩)))))))
  · exact isFn_of_isPlain _ (none_of_ite (hplain ⟨q.result, q.place, .result, q.name⟩
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hq, by simp⟩)))))
  · exact none_of_ite (hstate ⟨v.data, v.place, .data, v.name⟩ (by simp [ServiceIn.stateTypesAt]))
  · exact none_of_ite (hstate ⟨m.state, m.place, .state, m.name⟩ (List.mem_cons_of_mem _
      (List.mem_map_of_mem (f := fun m => (⟨m.state, m.place, .state, m.name⟩ : TypeAt)) hm)))
  · exact Ty.encodes_of_isPlain p.table _
      (none_of_ite (hstate ⟨v.data, v.place, .data, v.name⟩ (by simp [ServiceIn.stateTypesAt])))
      ((hQ.services v hv).decl.data.below rfl) (hQ.services v hv).decl.data.decl
  · exact Ty.encodes_of_isPlain p.table _
      (none_of_ite (hstate ⟨m.state, m.place, .state, m.name⟩ (List.mem_cons_of_mem _
        (List.mem_map_of_mem (f := fun m => (⟨m.state, m.place, .state, m.name⟩ : TypeAt)) hm))))
      (((hQ.services v hv).decl.machines m hm).2.below rfl) ((hQ.services v hv).decl.machines m hm).2.decl
  · rw [UnresolvedService.sentHandles_resolve, ← hsentEq v hv] at hx
    show v.lists x = true
    have hu := hsent x hx
    cases hb : v.lists x <;> simp_all
  · exact none_of_ite (htables ⟨v.data, v.place, .data, v.name⟩ (by simp [ServiceIn.stateTypesAt]))
  · exact none_of_ite (htables ⟨m.state, m.place, .state, m.name⟩
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_map_of_mem (f := fun m => (⟨m.state, m.place, .state, m.name⟩ : TypeAt)) hm)))))
  · simp only [ServiceIn.wireOk, UnresolvedService.wireTys_resolve]
    exact hok v hv
  · show (v.commands.map (·.name) ++ v.queries.map (·.name) ++ v.ownCommands.map (·.name) ++ v.ownQueries.map (·.name)).Nodup
    simpa [ServiceIn.requestNames, List.map_append, List.map_map, Function.comp_def] using (List.nodup_append.1 hnames).1
  · have hx : ∀ x ∈ s.externals, (x.declarations.map (·.name)).Nodup := fun x hx => nodup_of_laterDups
      (List.map_eq_nil_iff.1 (external_nil h hx (r := ExternalFindings.wireNames) (by simp [ExternalFindings.rules])))
    have htop0 := nodup_of_laterDups
      (List.map_eq_nil_iff.1 (spec_nil h (r := SpecFindings.topNames) (by simp [SpecFindings.rules])))
    simp only [List.map_append, List.map_map, Function.comp_def] at htop0
    have htop := (List.nodup_append.1 htop0).2.1
    refine ((s.declared v hv).map _).nodup_iff.2 ?_
    simp only [List.map_flatMap, List.map_map, Function.comp_def]
    refine List.pairwise_flatMap.2 ⟨fun x hx' => ?_, (List.pairwise_map.1 htop).imp fun hne p hp q hq hpq => ?_⟩
    · simpa [List.map_map, Function.comp_def] using
        (hx x hx').map (fun n => (x.name, n)) fun _ _ hab h => hab (Prod.mk.inj h).2
    · simp only [List.mem_map] at hp hq
      obtain ⟨_, -, rfl⟩ := hp
      obtain ⟨_, -, rfl⟩ := hq
      exact hne (Prod.mk.inj hpq).1
  · rw [UnresolvedService.eventNames_resolve]
    exact nodup_of_laterDups (List.map_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.subscriptionNames) (by simp [ServiceFindings.rules])))
  · show (v.machines.map (·.name)).Nodup
    simpa [List.map_map, Function.comp_def] using (List.nodup_append.1 (List.nodup_append.1 hnames).2.1).1
  · show m.instances.fn (v.initial, ()) = []
    have h := hinits m hm
    split at h
    · exact List.isEmpty_iff.1 (by assumption)
    · cases h
  · have h := service_nil h hv (r := ServiceFindings.initialInvariants) (by simp [ServiceFindings.rules])
    simp only [UnresolvedService.findings] at h
    split at h
    · assumption
    · cases h

theorem handles_ok {s : UnresolvedSpec T} {handles : List (NodeRef × HandleSite)} {P : List (AnySite T)}
    {sent : (v : UnresolvedService T) → v ∈ s.services → List HandleSite} (h : UnresolvedSpec.illegal s handles P sent = []) :
    ∀ y ∈ handles, y.2.Named (UnresolvedSpec.resolveChecked h) := by
  intro ⟨g, x⟩ hx
  have hu := List.filterMap_eq_nil_iff.1 (spec_nil h (r := SpecFindings.unknownHandles) (by simp [SpecFindings.rules])) ⟨(g, x), hx⟩ (List.mem_attach _ _)
  have hd : ((UnresolvedSpec.resolveChecked h).services.all fun v => v.declared.any fun (_, d) => x.declaredBy x.handle d) =
      s.services.all fun v => v.declared.any fun (_, d) => x.declaredBy x.handle d := by
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine ⟨fun h u hu => h _ (List.mem_pmap.2 ⟨u, hu, rfl⟩), fun h v hv => ?_⟩
    obtain ⟨u, hu, rfl⟩ := UnresolvedSpec.mem_resolve hv
    exact h u hu
  cases hb : (!x.kind.isExternal || s.services.all fun v => v.declared.any fun (_, d) => x.declaredBy x.handle d)
  · simp only [hb] at hu; cases hu
  · show (!x.kind.isExternal || _) = true
    rw [hd]; exact hb

theorem Checked.callerStructureFree {P : List (AnySite T)} {W : NodeRef → Prop} {v : ServiceV T}
    (chk : Checked P W v) : v.caller.isStructureFree T = true :=
  isStructureFree_of_embeddable _ (stateTysOk_iff.1 chk.stateTysOk).2.2.2.2.1

end Tazuna.Ir
