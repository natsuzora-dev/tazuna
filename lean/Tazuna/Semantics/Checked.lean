import Tazuna.Semantics.Reach
import Tazuna.Semantics.Rules
import Tazuna.Semantics.Rename

/-! What `check` establishes about a service and the sites `P` of its program, which every step theorem rests on
(`Checked`; each field says which rule or loader fact gives it). `check_ok` derives it from a check with no finding,
so `prove` starts from these facts rather than assuming them (parse, don't validate). -/

namespace Tazuna.Ir

/-- Whether the state's types, its events' and its callers' have SMT values and well-formedness terms: no function,
no type variable, and a plain key for every table but the pending table, whose keys are wire
ids. -/
def _root_.Tazuna.Ir.ServiceV.stateTysOk (v : ServiceV) : Bool :=
  let ok (t : Ty) := t.embeddable && t.plainKeys
  ok v.records && v.machines.all (ok ·.table) && ok (pendingEntry (shapes v)) && ok v.event && ok v.caller

/-- What the loader gives the types of a program's values, which no rule of check's decides: the state's, its events'
and its callers' types have SMT values (no function, no type variable). -/
def _root_.Tazuna.Ir.ServiceV.loadedTys (v : ServiceV) : Bool :=
  v.records.embeddable && v.machines.all (·.table.embeddable) && (pendingEntry (shapes v)).embeddable &&
    v.event.embeddable && v.caller.embeddable

/-- The types whose values cross the wire into or out of the service: its caller, its event, its commands' inputs and
rejections, its queries' inputs and outputs, its subscriptions' events, the inputs, outputs and rejections of what
it may request, and its machines' keys, which clock lines name. -/
def _root_.Tazuna.Ir.ServiceV.wireTys (v : ServiceV) : List Ty :=
  v.caller :: v.event :: v.commands.flatMap (fun c => [c.input, c.rejection]) ++
    v.queries.flatMap (fun q => [q.input, q.output]) ++ v.subscribes.map (·.event) ++
    v.declared.flatMap (fun (_, d) => match d with
      | .externalCommand _ i o j => [i, o, j]
      | .externalQuery _ i o _ => [i, o]
      | _ => []) ++
    v.machines.map (·.key)

/-- Whether every wire type has a wire form for each of its values (`Ty.encodes`) and the canonical order with `==`
as its equality, so a value written reads back as the same value. -/
def _root_.Tazuna.Ir.ServiceV.wireOk (T : List TypeDecl) (v : ServiceV) : Bool :=
  v.wireTys.all fun t => t.encodes T && t.ordered T && t.comparable

structure Checked (P : List AnySite) (T : List TypeDecl) (v : ServiceV) : Prop where
  sites : SitesUnique P
  reach : v.Reach P
  keys : ∀ m ∈ v.machines, m.key.orderable = true ∧ m.key.ordered T = true
  outputs : ∀ x ∈ v.queries, x.output.isFn = false
  stored : v.records.wire = true ∧ ∀ m ∈ v.machines, m.state.wire = true
  sends : ∀ h ∈ v.sentHandles, v.lists h = true
  /-- Not a rule of check's: the loader builds every type of a program's values from the type table, and the program
  from ground instances. Check validates these, so a loader bug is reported, not assumed. -/
  loaded : v.loadedTys = true
  /-- Check's tableKey rule: the records', machine states', events', callers' and pending entries' tables have plain
  keys (`pendingEntry_plainKeys`). -/
  plainKeys : v.records.plainKeys = true ∧ (∀ m ∈ v.machines, m.state.plainKeys = true) ∧ v.event.plainKeys = true ∧
    v.caller.plainKeys = true ∧ (pendingEntry (shapes v)).plainKeys = true
  /-- Not a rule of check's either: check's wireType rule leaves no function or fresh-id source on the wire
  (`wireTys_wire`) and its tagLabel rule no field keyed `tag`, so only a loader bug breaks it. -/
  wire : v.wireOk T = true
  /-- No two commands or queries share a name, so an in line's name picks one. -/
  requests : (v.commands.map (·.name) ++ v.queries.map (·.name)).Nodup
  /-- Check's wireName rules: no two externals share a name and no external declares a name twice, so a request line's
  external and name pick one declaration. -/
  declaredOnce : (v.declared.map fun xd => (xd.1, xd.2.name)).Nodup
  /-- No two subscriptions name one source's event, so an event line picks one. -/
  subscriptions : (v.subscribes.map fun sub => (sub.source, sub.name)).Nodup
  /-- Check's unknownSource rule: every subscription has its source's owner, which an event line names. -/
  sources : ∀ sub ∈ v.subscribes, sub.source.isSome = true
  /-- No two machines share a name, so a clock line's machine picks one. -/
  machineNames : (v.machines.map (·.name)).Nodup
  /-- No machine's `instances` gives a key at the initial records, which hold no instance. -/
  idle : ∀ m ∈ v.machines, m.instances.fn (v.init, ()) = []
  /-- Check's computedRuleName rule: every rule is named by a string literal, so the targets read every name a step
  can break off the source. -/
  literalRules : v.literalRules = true

/-- The state's, events' and callers' types have SMT values whose tables have plain keys: the loader's facts and
check's tableKey and machineKey rules. -/
theorem Checked.stateTysOk {P : List AnySite} {T : List TypeDecl} {v : ServiceV}
    (hk : Checked P T v) : v.stateTysOk = true := by
  have hl := hk.loaded
  obtain ⟨hr, hm, he, hc, hpk⟩ := hk.plainKeys
  simp only [ServiceV.loadedTys, Bool.and_eq_true, List.all_eq_true] at hl
  obtain ⟨⟨⟨⟨hr', hm'⟩, hp⟩, he'⟩, hc'⟩ := hl
  simp only [ServiceV.stateTysOk, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨hr', hr⟩, fun m hmm => ⟨hm' m hmm, ?_⟩⟩, ⟨hp, hpk⟩⟩, ⟨he', he⟩⟩, ⟨hc', hc⟩⟩
  simp only [MachineV.table, Ty.plainKeys, Bool.and_eq_true]
  exact ⟨Ty.plain_of_orderable _ (hk.keys m hmm).1, hm m hmm⟩

theorem Checked.machines {P : List AnySite} {T : List TypeDecl} {v : ServiceV}
    (hk : Checked P T v) : ∀ m ∈ v.machines, m.Reach P := hk.reach.machines

theorem Checked.reactions {P : List AnySite} {T : List TypeDecl} {v : ServiceV}
    (hk : Checked P T v) : ∀ x ∈ v.reactions, x.Reach P := hk.reach.reactions

/-- A checked service's records are comparable: its records type is embeddable. -/
theorem Checked.recordsComparable {P : List AnySite} {T : List TypeDecl} {v : ServiceV}
    (hk : Checked P T v) : v.records.comparable = true := by
  have h := hk.stateTysOk
  simp only [ServiceV.stateTysOk, Bool.and_eq_true] at h
  exact comparable_of_embeddable _ h.1.1.1.1.1

/-- A checked service's machine keys and states are comparable: keys have the canonical order, and instance tables are
embeddable. -/
theorem Checked.machinesComparable {P : List AnySite} {T : List TypeDecl} {v : ServiceV}
    (hk : Checked P T v) : ∀ m ∈ v.machines, m.key.comparable = true ∧ m.state.comparable = true := fun m hm => by
  refine ⟨comparable_of_plain _ (Ty.plain_of_orderable _ (hk.keys m hm).1), ?_⟩
  have h := hk.stateTysOk
  simp only [ServiceV.stateTysOk, Bool.and_eq_true, List.all_eq_true] at h
  have hm' := (h.1.1.1.2 m hm)
  simp only [MachineV.table, Ty.embeddable, Bool.and_eq_true] at hm'
  exact comparable_of_embeddable _ hm'.1.2

/-- The handle has a literal name, and an external one is declared in each service's `declared`, as check's
unknownHandle rule compares them. -/
def _root_.Tazuna.Ir.HandleSite.Named (s : SpecV) (h : HandleSite) : Prop :=
  ∃ n, h.name = some n ∧ (!h.kind.isExternal || s.services.all fun v => v.declared.any fun (_, d) => h.declaredBy n d) = true

/-- A spec that passed check: its program, whose root is `spec()` or a model function, the spec it gives (a model's
spec, whose scope stays beside it), and what check established of each of its services and of each handle the program
makes; and that each service's parts relate to themselves under every renaming, as evaluating the root relates it to
itself (`Defs.eval_rel`). -/
structure CheckedSpec where
  root : Ty
  program : Program root
  spec : SpecV
  checked : ∀ v ∈ spec.services, Checked program.defs.sites program.types v
  handles : ∀ h ∈ program.defs.handles, h.Named spec
  self : ∀ R : PBij, ∀ v ∈ spec.services, v.Self R

abbrev CheckedSpec.T (c : CheckedSpec) : List TypeDecl := c.program.types
abbrev CheckedSpec.P (c : CheckedSpec) : List AnySite := c.program.defs.sites

theorem none_of_ite {α : Type} {c : Prop} [Decidable c] {x : α} (h : (if c then none else some x) = none) : c := by
  split at h
  · assumption
  · cases h

theorem nodup_of_duplicates {l : List String} (h : duplicates l = []) : l.Nodup := by
  unfold duplicates at h
  have hf : l.filter (fun n => l.count n > 1) = [] := by
    cases e : l.filter (fun n => l.count n > 1) with
    | nil => rfl
    | cons a as => rw [e] at h; simp [List.eraseDups_cons] at h
  rw [List.nodup_iff_count]
  intro a
  by_cases ha : a ∈ l
  · have := List.filter_eq_nil_iff.1 hf a ha
    simp only [decide_eq_true_eq, Nat.not_lt] at this
    exact this
  · rw [List.count_eq_zero_of_not_mem ha]; omega

theorem nil_of_eraseDups {α : Type} [BEq α] {l : List α} (h : l.eraseDups = []) : l = [] := by
  cases l with
  | nil => rfl
  | cons a as => simp [List.eraseDups_cons] at h

section
variable {T : List TypeDecl} {s : SpecV} {handles : List HandleSite} {P : List AnySite}
  {sent : ServiceV → List HandleSite}

/-- A check with no finding breaks no rule of the spec's. -/
theorem spec_nil (h : SpecV.illegal T s handles P sent = []) {r : SpecFindings → List (Illegal × String)}
    (hr : r ∈ SpecFindings.rules) : r (s.findings T handles P sent) = [] :=
  nil_of_rules (nil_of_eraseDups h) hr

/-- A check with no finding breaks no rule of a service's. -/
theorem service_nil (h : SpecV.illegal T s handles P sent = []) {v : ServiceV} (hv : v ∈ s.services)
    {r : ServiceFindings → List (Illegal × String)} (hr : r ∈ ServiceFindings.rules) : r (v.findings T) = [] :=
  nil_of_rules (List.flatMap_eq_nil_iff.1 (spec_nil h (r := SpecFindings.perService) (by simp [SpecFindings.rules])) v hv) hr

/-- A check with no finding breaks no rule of an external's. -/
theorem external_nil (h : SpecV.illegal T s handles P sent = []) {x : ExternalV} (hx : x ∈ s.externals)
    {r : ExternalFindings → List (Illegal × String)} (hr : r ∈ ExternalFindings.rules) : r x.findings = [] :=
  nil_of_rules (List.flatMap_eq_nil_iff.1 (spec_nil h (r := SpecFindings.perExternal) (by simp [SpecFindings.rules])) x hx) hr

end

/-- Check's wireType rule reads every type `ServiceV.wireTys` lists: a check with no finding leaves no function or
fresh-id source on the wire, so `Checked.wire` fails only for what the loader builds (type variables, the prelude's
Bool and Nil, a variant's keys and atoms), never for a user's spec. -/
theorem wireTys_wire {T : List TypeDecl} {s : SpecV} {handles : List HandleSite} {P : List AnySite}
    {sent : ServiceV → List HandleSite} (h : SpecV.illegal T s handles P sent = []) :
    ∀ v ∈ s.services, ∀ t ∈ v.wireTys, t.wire = true := by
  intro v hv t ht
  have own : ∀ w ∈ s.services, ∀ what t, (what, t) ∈ [("caller", w.caller), ("event", w.event)] ++
      w.commands.flatMap (fun c => [(c.name ++ " input", c.input), (c.name ++ " rejection", c.rejection)]) ++
      w.queries.flatMap (fun q => [(q.name ++ " input", q.input), (q.name ++ " output", q.output)]) ++
      w.sources.map (fun (n, t) => (n ++ " event", t)) → t.wire = true := fun w hw what t hp => by
    exact none_of_ite (List.filterMap_eq_nil_iff.1
      (service_nil h hw (r := ServiceFindings.wireTypes) (by simp [ServiceFindings.rules])) (what, t) hp)
  simp only [ServiceV.wireTys, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_map] at ht
  rcases ht with ((((rfl | rfl | ⟨c, hc, ht⟩) | ⟨q, hq, ht⟩) | ⟨sub, hsub, rfl⟩) | ⟨⟨x, d⟩, hd, ht⟩) | ⟨m, hm, rfl⟩
  · exact own v hv "caller" _ (by simp)
  · exact own v hv "event" _ (by simp)
  · rcases ht with rfl | rfl | ht
    · exact own v hv (c.name ++ " input") _ (by simp only [List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inr ⟨c, hc, by simp⟩)))
    · exact own v hv (c.name ++ " rejection") _ (by simp only [List.mem_append, List.mem_flatMap]; exact .inl (.inl (.inr ⟨c, hc, by simp⟩)))
    · simp at ht
  · rcases ht with rfl | rfl | ht
    · exact own v hv (q.name ++ " input") _ (by simp only [List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨q, hq, by simp⟩))
    · exact own v hv (q.name ++ " output") _ (by simp only [List.mem_append, List.mem_flatMap]; exact .inl (.inr ⟨q, hq, by simp⟩))
    · simp at ht
  · -- A subscription's event is its owner's source's, which the owner's own checks make wire.
    have hunk := List.filterMap_eq_nil_iff.1
      (service_nil h hv (r := ServiceFindings.unknown) (by simp [ServiceFindings.rules])) sub hsub
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (none_of_ite hunk)
    rcases List.mem_append.1 (s.sourced v hv sub hsub o ho) with hm | hm
    · obtain ⟨w, hw, hm⟩ := List.mem_flatMap.1 hm
      obtain ⟨⟨n', u'⟩, hm', he⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at he
      obtain ⟨-, -, hu⟩ := he
      subst hu
      exact own w hw (n' ++ " event") _ (List.mem_append_right _ (List.mem_map.2 ⟨(n', sub.event), hm', rfl⟩))
    · obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 hm
      obtain ⟨d, hd, hdu⟩ := List.mem_filterMap.1 hm
      cases d with
      | source n' u' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hdu
        obtain ⟨-, rfl, rfl⟩ := hdu
        have hext := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1
          (external_nil h hx (r := ExternalFindings.wireTypes) (by simp [ExternalFindings.rules]))) _ hd
        simpa [DeclaredV.wireTypes, DeclaredV.types] using hext
      | _ => simp at hdu
  · -- Each service's `declared` lists the externals' declarations, whose own wireType rule reads them.
    obtain ⟨y, hy, hm⟩ := List.mem_flatMap.1 ((s.declared v hv).mem_iff.1 hd)
    obtain ⟨d', hd', hdd⟩ := List.mem_map.1 hm
    cases hdd
    have hdecl := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1
      (external_nil h hy (r := ExternalFindings.wireTypes) (by simp [ExternalFindings.rules]))) _ hd'
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hdecl
    cases d with
    | externalCommand _ i o j =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      exact hdecl t (by simp [DeclaredV.wireTypes, DeclaredV.types, ht])
    | externalQuery _ i o _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      exact hdecl t (by simp [DeclaredV.wireTypes, DeclaredV.types, ht])
    | _ => simp at ht
  · -- An instance key, which a clock line names, has a canonical order, so it holds no function.
    have hk := none_of_ite (List.filterMap_eq_nil_iff.1
      (service_nil h hv (r := ServiceFindings.keys) (by simp [ServiceFindings.rules])) m hm)
    exact wire_of_orderable _ (by simp only [Bool.and_eq_true] at hk; exact hk.1)

/-- Every shape a service's states can hold names sites of the program. -/
theorem shapes_inSites {v : ServiceV} {P : List AnySite} (hv : v.Reach P)
    {sh : PendingShape v.event} (h : sh ∈ shapes v) : sh.InSites P := by
  obtain ⟨⟨ks, snd, S⟩, hS, -, hin, -⟩ := shapes_from h
  have hSP : ∀ s ∈ S, s ∈ P := by
    simp only [senderShapes, List.mem_append, List.mem_map] at hS
    rcases hS with ⟨m, hm, he⟩ | ⟨x, hx, he⟩ <;> cases he
    · exact (hv.machines m hm).effect.used
    · exact (hv.reactions x hx).used
  exact ⟨hSP _ hin.1, fun s hs => hSP _ (hin.2 s hs)⟩

theorem plainKeysss_map {e : Ty} : (shs : List (PendingShape e)) → (∀ sh ∈ shs, Ty.plainKeyss sh.fields = true) →
    Ty.plainKeysss (shs.map PendingShape.fields) = true
  | [], _ => rfl
  | sh :: shs, h => by
    simp only [List.map_cons, Ty.plainKeysss, Bool.and_eq_true]
    exact ⟨h sh List.mem_cons_self, plainKeysss_map shs fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

/-- A check with no tableKey finding leaves plain keys in a service's pending entries. An entry holds its sender's
key, which the machineKey rule orders; its request's input, a wire type of an external, which that external's
tableKey rule reads (`SpecV.declared`); and the values its `on_answer` and `ensures` captured, at data sites of the
program, which the spec's tableKey rule reads. -/
theorem pendingEntry_plainKeys {T : List TypeDecl} {s : SpecV} {handles : List HandleSite} {P : List AnySite}
    {sent : ServiceV → List HandleSite} (h : SpecV.illegal T s handles P sent = []) {v : ServiceV}
    (hv : v ∈ s.services) (hreach : v.Reach P) : (pendingEntry (shapes v)).plainKeys = true := by
  have hcap : ∀ x ∈ dataSites P, (Ty.tuple x.1).plainKeys = true := fun ⟨Γ, t, site⟩ hx =>
    none_of_ite (List.filterMap_eq_nil_iff.1
      (spec_nil h (r := SpecFindings.capturedKeys) (by simp [SpecFindings.rules])) ⟨Γ, t, site⟩ hx)
  have hdecl : ∀ xd ∈ v.declared, ∀ t ∈ xd.2.wireTypes, t.plainKeys = true := by
    intro xd hxd t ht
    obtain ⟨x, hx, hm⟩ := List.mem_flatMap.1 ((s.declared v hv).mem_iff.1 hxd)
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
    have hext := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1
      (external_nil h hx (r := ExternalFindings.tableKeys) (by simp [ExternalFindings.rules]))) d hd
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true] at hext
    exact hext t ht
  have hkeys := List.filterMap_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.keys) (by simp [ServiceFindings.rules]))
  refine plainKeysss_map _ fun sh hsh => ?_
  obtain ⟨⟨ks, snd, S⟩, hS, hks, -, xd, hxd, hi⟩ := shapes_from hsh
  have hin := shapes_inSites hreach hsh
  have hk : (Ty.tuple sh.ks).plainKeys = true := by
    rw [hks]
    simp only [senderShapes, List.mem_append, List.mem_map] at hS
    rcases hS with ⟨m, hm, he⟩ | ⟨x, hx, he⟩ <;> cases he
    · have hm := none_of_ite (hkeys m hm)
      simp only [Bool.and_eq_true] at hm
      simp [Ty.plainKeys, Ty.plainKeyss, plainKeys_of_plain _ (Ty.plain_of_orderable _ hm.1)]
    · rfl
  have hens : (Ty.tuple sh.ensuresΓ).plainKeys = true := by
    show (Ty.tuple sh.ensures.capturedΓ).plainKeys = true
    rcases sh.ensures.capturedΓ_cases with he | ⟨es, hes, he⟩
    · rw [he]; rfl
    · rw [he]; exact hcap ⟨es.1, _, es.2⟩ (mem_dataSites.2 (hin.2 es hes))
  have hans := hcap ⟨sh.answerΓ, _, sh.onAnswer⟩ (mem_dataSites.2 hin.1)
  simp only [PendingShape.fields, RequestShape.fields, Ty.plainKeyss, Bool.and_eq_true]
  exact ⟨hk, hdecl xd hxd _ hi, hens, hans, trivial⟩

/-- A check with no finding establishes `Checked` of every service, at the sites of the program the spec came from:
each fact's failure would be a finding. -/
theorem check_ok {T : List TypeDecl} {P : List AnySite} {s : SpecV} {handles : List HandleSite}
    (hP : SitesUnique P) (hreach : ∀ v ∈ s.services, v.Reach P)
    (hloaded : ∀ v ∈ s.services, v.loadedTys = true) (hok : ∀ v ∈ s.services, v.wireOk T = true)
    (h : SpecV.illegal T s handles P ServiceV.sentHandles = []) (hrules : ∀ v ∈ s.services, v.ruleNameRules = []) :
    ∀ v ∈ s.services, Checked P T v := by
  intro v hv
  have hsent := List.filterMap_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1
    (spec_nil h (r := SpecFindings.unlistedSends) (by simp [SpecFindings.rules])) v hv)
  have hkeys := List.filterMap_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.keys) (by simp [ServiceFindings.rules]))
  have hstate := List.filterMap_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.stateTypes) (by simp [ServiceFindings.rules]))
  have hwire := List.filterMap_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.wireTypes) (by simp [ServiceFindings.rules]))
  have hnames := (service_nil h hv (r := ServiceFindings.wireNames) (by simp [ServiceFindings.rules]))
  have hinits := List.filterMap_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.inits) (by simp [ServiceFindings.rules]))
  have htables := List.filterMap_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.tableKeys) (by simp [ServiceFindings.rules]))
  have hunknown := List.filterMap_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.unknown) (by simp [ServiceFindings.rules]))
  refine ⟨hP, hreach v hv, fun m hm => ?_, fun q hq => ?_, ⟨?_, fun m hm => ?_⟩,
    fun x hx => ?_, hloaded v hv, ⟨?_, fun m hm => ?_, ?_, ?_, pendingEntry_plainKeys h hv (hreach v hv)⟩, hok v hv, ?_, ?_, ?_, fun sub hsub => ?_, ?_,
    fun m hm => ?_, v.literalRules_of_ruleNameRules (hrules v hv)⟩
  · simpa using none_of_ite (hkeys m hm)
  · exact isFn_of_wire _ (none_of_ite (hwire (q.name ++ " output", q.output)
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hq, by simp⟩)))))
  · exact none_of_ite (hstate ("records", v.records) (by simp))
  · exact none_of_ite (hstate (m.name ++ " state", m.state) (List.mem_cons_of_mem _ (List.mem_map_of_mem hm)))
  · have hu := hsent x hx
    cases hb : v.lists x
    · cases hn : x.name with
      | none => cases x <;> simp only [HandleSite.name] at hn <;> subst hn <;> simp [ServiceV.lists] at hb
      | some n => simp [hn, hb] at hu
    · rfl
  · exact none_of_ite (htables ("records", v.records) (by simp))
  · exact none_of_ite (htables (m.name ++ " state", m.state)
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm)))))
  · exact none_of_ite (htables ("event", v.event) (by simp))
  · exact none_of_ite (htables ("caller", v.caller) (by simp))
  · exact nodup_of_duplicates (List.append_eq_nil_iff.1 (List.map_eq_nil_iff.1 hnames)).1
  · have hx : ∀ x ∈ s.externals, (x.declares.map (·.name)).Nodup := fun x hx => nodup_of_duplicates
      (List.map_eq_nil_iff.1 (external_nil h hx (r := ExternalFindings.wireNames) (by simp [ExternalFindings.rules])))
    have htop := (List.nodup_append.1 (nodup_of_duplicates
      (List.map_eq_nil_iff.1 (spec_nil h (r := SpecFindings.topNames) (by simp [SpecFindings.rules]))))).2.1
    refine ((s.declared v hv).map _).nodup_iff.2 ?_
    simp only [List.map_flatMap, List.map_map, Function.comp_def]
    refine List.pairwise_flatMap.2 ⟨fun x hx' => ?_, (List.pairwise_map.1 htop).imp fun hne p hp q hq hpq => ?_⟩
    · simpa [List.map_map, Function.comp_def] using
        (hx x hx').map (fun n => (x.name, n)) fun _ _ hab h => hab (Prod.mk.inj h).2
    · simp only [List.mem_map] at hp hq
      obtain ⟨_, -, rfl⟩ := hp
      obtain ⟨_, -, rfl⟩ := hq
      exact hne (Prod.mk.inj hpq).1
  · have h2 := (service_nil h hv (r := ServiceFindings.subscriptionNames) (by simp [ServiceFindings.rules]))
    dsimp only [ServiceV.findings] at h2
    split at h2
    · assumption
    · cases h2
  · exact none_of_ite (hunknown sub hsub)
  · exact nodup_of_duplicates (List.map_eq_nil_iff.1 (service_nil h hv (r := ServiceFindings.machineNames) (by simp [ServiceFindings.rules])))
  · have h := hinits m hm
    cases he : (m.instances.fn (v.init, ())).isEmpty
    · simp [he] at h
    · exact List.isEmpty_iff.1 he

/-- A check with no finding names every handle by a literal and finds every external one declared. -/
theorem handles_ok {T : List TypeDecl} {s : SpecV} {handles : List HandleSite} {P : List AnySite}
    {sent : ServiceV → List HandleSite} (h : SpecV.illegal T s handles P sent = []) :
    ∀ x ∈ handles, x.Named s := by
  intro x hx
  have hu := List.filterMap_eq_nil_iff.1 (spec_nil h (r := SpecFindings.unknownHandles) (by simp [SpecFindings.rules])) x hx
  cases hn : x.name with
  | none => simp [hn] at hu
  | some n =>
    refine ⟨n, hn, ?_⟩
    simp only [hn] at hu
    cases hb : (!x.kind.isExternal || s.services.all fun v => v.declared.any fun (_, d) => x.declaredBy n d)
    · simp only [hb] at hu; cases hu
    · rfl

theorem stateTysOk_iff {v : ServiceV} : v.stateTysOk = true ↔
    (v.records.embeddable = true ∧ v.records.plainKeys = true) ∧
      (∀ m ∈ v.machines, m.table.embeddable = true ∧ m.table.plainKeys = true) ∧
      (pendingEntry (shapes v)).embeddable = true ∧ (pendingEntry (shapes v)).plainKeys = true ∧
      (v.event.embeddable = true ∧ v.event.plainKeys = true) ∧ (v.caller.embeddable = true ∧ v.caller.plainKeys = true) := by
  simp [ServiceV.stateTysOk, and_assoc]

theorem Checked.callerData {P : List AnySite} {T : List TypeDecl} {v : ServiceV}
    (chk : Checked P T v) : v.caller.isData = true :=
  isData_of_embeddable _ (stateTysOk_iff.1 chk.stateTysOk).2.2.2.2.2.1

end Tazuna.Ir
