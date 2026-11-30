import Tazuna.Semantics.Reach
import Tazuna.Semantics.Rules
import Tazuna.Semantics.Rename

/-! What `check` establishes about a service and the sites `P` and effect sites `E` of its program, which every step
theorem rests on (`Checked`; each field says which rule or loader fact gives it). `check_ok` derives it from a check
with no finding, so `prove` starts from these facts rather than assuming them (parse, don't validate). -/

namespace Tazuna.Ir

mutual
/-- Whether a value of the type has an SMT value: data without functions or type variables. -/
def Ty.embeddable : Ty → Bool
  | .int | .str | .point _ | .id | .span | .bool => true
  | .dsl k _ => k == .fresh
  | .adt _ _ vs => Ty.embeddabless vs
  | .tuple ts => Ty.embeddables ts
  | .list t | .bag t => Ty.embeddable t
  | .table k v => Ty.embeddable k && Ty.embeddable v
  | .fn .. | .param _ => false
def Ty.embeddables : List Ty → Bool
  | [] => true
  | t :: ts => Ty.embeddable t && Ty.embeddables ts
def Ty.embeddabless : List (List Ty) → Bool
  | [] => true
  | ts :: vs => Ty.embeddables ts && Ty.embeddabless vs
end

end Tazuna.Ir

namespace Tazuna.Ir

open Tazuna.Ir

/-- Whether the state's types, its events' and its callers' have SMT values and well-formedness terms: no function,
no type variable, and a plain key for every table but the pending table, whose keys are wire
ids. -/
def _root_.Tazuna.Ir.ServiceV.stateTysOk (v : ServiceV) : Bool :=
  let ok (t : Ty) := t.embeddable && t.plainKeys
  ok v.records && v.machines.all (ok ·.table) && ok (pendingEntry (shapes v)) && ok v.event && ok v.caller

/-- What the loader gives the types of a program's values, which no rule of check's decides: the state's, its events'
and its callers' types have SMT values (no function, no type variable), and the pending table's
entries have plain keys. -/
def _root_.Tazuna.Ir.ServiceV.loadedTys (v : ServiceV) : Bool :=
  v.records.embeddable && v.machines.all (·.table.embeddable) && (pendingEntry (shapes v)).embeddable &&
    (pendingEntry (shapes v)).plainKeys && v.event.embeddable && v.caller.embeddable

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

structure Checked (P : List AnySite) (E : List AnyEffectSite) (T : List TypeDecl) (v : ServiceV) : Prop where
  sites : SitesUnique P
  reach : v.Reach P E
  keys : ∀ m ∈ v.machines, m.key.orderable = true ∧ m.key.ordered T = true
  outputs : ∀ x ∈ v.queries, x.output.isFn = false
  stored : v.records.wire = true ∧ ∀ m ∈ v.machines, m.state.wire = true
  sends : ∀ h ∈ v.sentHandles, v.lists h = true
  /-- Not a rule of check's: the loader builds every type of a program's values from the type table, and the program
  from ground instances; the pending entry holds wire types and captured values, whose tables
  check's tableKey rule reads, but no theorem derives its plain keys yet. Check validates these, so a loader bug is
  reported, not assumed. -/
  loaded : v.loadedTys = true
  /-- Check's tableKey rule: the records', machine states', events' and callers' tables have plain keys. -/
  plainKeys : v.records.plainKeys = true ∧ (∀ m ∈ v.machines, m.state.plainKeys = true) ∧ v.event.plainKeys = true ∧
    v.caller.plainKeys = true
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
theorem Checked.stateTysOk {P : List AnySite} {E : List AnyEffectSite} {T : List TypeDecl} {v : ServiceV}
    (hk : Checked P E T v) : v.stateTysOk = true := by
  have hl := hk.loaded
  obtain ⟨hr, hm, he, hc⟩ := hk.plainKeys
  simp only [ServiceV.loadedTys, Bool.and_eq_true, List.all_eq_true] at hl
  obtain ⟨⟨⟨⟨⟨hr', hm'⟩, hp⟩, hpk⟩, he'⟩, hc'⟩ := hl
  simp only [ServiceV.stateTysOk, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨hr', hr⟩, fun m hmm => ⟨hm' m hmm, ?_⟩⟩, ⟨hp, hpk⟩⟩, ⟨he', he⟩⟩, ⟨hc', hc⟩⟩
  simp only [MachineV.table, Ty.plainKeys, Bool.and_eq_true]
  exact ⟨Ty.plain_of_orderable _ (hk.keys m hmm).1, hm m hmm⟩

theorem Checked.machines {P : List AnySite} {E : List AnyEffectSite} {T : List TypeDecl} {v : ServiceV}
    (hk : Checked P E T v) : ∀ m ∈ v.machines, m.Reach P E := hk.reach.machines

theorem Checked.reactions {P : List AnySite} {E : List AnyEffectSite} {T : List TypeDecl} {v : ServiceV}
    (hk : Checked P E T v) : ∀ x ∈ v.reactions, x.Reach P E := hk.reach.reactions

mutual
theorem comparable_of_plain : (t : Ty) → t.plain = true → t.comparable = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .tuple ts, h => comparables_of_plains ts h
  | .adt _ _ vs, h => comparabless_of_plainss vs h
  | .list _, h | .bag _, h | .table .., h | .fn .., h | .param _, h | .dsl .., h => by simp [Ty.plain] at h
theorem comparables_of_plains : (ts : List Ty) → Ty.plains ts = true → Ty.comparables ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.plains, Bool.and_eq_true] at h
    simp [Ty.comparables, comparable_of_plain t h.1, comparables_of_plains ts h.2]
theorem comparabless_of_plainss : (vs : List (List Ty)) → Ty.plainss vs = true → Ty.comparabless vs = true
  | [], _ => rfl
  | ts :: vs, h => by
    simp only [Ty.plainss, Bool.and_eq_true] at h
    simp [Ty.comparabless, comparables_of_plains ts h.1, comparabless_of_plainss vs h.2]
end

mutual
theorem comparable_of_embeddable : (t : Ty) → t.embeddable = true → t.comparable = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .dsl k _, h => h
  | .adt _ _ vs, h => comparabless_of_embeddabless vs h
  | .tuple ts, h => comparables_of_embeddables ts h
  | .list t, h | .bag t, h => comparable_of_embeddable t h
  | .table k v, h => by
    simp only [Ty.embeddable, Bool.and_eq_true] at h
    simp [Ty.comparable, comparable_of_embeddable k h.1, comparable_of_embeddable v h.2]
  | .fn _ _, h | .param _, h => by simp [Ty.embeddable] at h
theorem comparables_of_embeddables : (ts : List Ty) → Ty.embeddables ts = true → Ty.comparables ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.embeddables, Bool.and_eq_true] at h
    simp [Ty.comparables, comparable_of_embeddable t h.1, comparables_of_embeddables ts h.2]
theorem comparabless_of_embeddabless : (vs : List (List Ty)) → Ty.embeddabless vs = true → Ty.comparabless vs = true
  | [], _ => rfl
  | ts :: vs, h => by
    simp only [Ty.embeddabless, Bool.and_eq_true] at h
    simp [Ty.comparabless, comparables_of_embeddables ts h.1, comparabless_of_embeddabless vs h.2]
end

/-- A checked service's records are comparable: its records type is embeddable. -/
theorem Checked.recordsComparable {P : List AnySite} {E : List AnyEffectSite} {T : List TypeDecl} {v : ServiceV}
    (hk : Checked P E T v) : v.records.comparable = true := by
  have h := hk.stateTysOk
  simp only [ServiceV.stateTysOk, Bool.and_eq_true] at h
  exact comparable_of_embeddable _ h.1.1.1.1.1

/-- A checked service's machine keys and states are comparable: keys have the canonical order, and instance tables are
embeddable. -/
theorem Checked.machinesComparable {P : List AnySite} {E : List AnyEffectSite} {T : List TypeDecl} {v : ServiceV}
    (hk : Checked P E T v) : ∀ m ∈ v.machines, m.key.comparable = true ∧ m.state.comparable = true := fun m hm => by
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
  checked : ∀ v ∈ spec.services, Checked program.defs.sites program.defs.effectSites program.types v
  handles : ∀ h ∈ program.defs.handles, h.Named spec
  self : ∀ R : PBij, ∀ v ∈ spec.services, v.Self R

abbrev CheckedSpec.T (c : CheckedSpec) : List TypeDecl := c.program.types
abbrev CheckedSpec.P (c : CheckedSpec) : List AnySite := c.program.defs.sites
abbrev CheckedSpec.E (c : CheckedSpec) : List AnyEffectSite := c.program.defs.effectSites

theorem isFn_of_wire : (t : Ty) → t.wire = true → t.isFn = false
  | .fn .., h => by simp [Ty.wire] at h
  | .int, _ | .str, _ | .param _, _ | .point _, _ | .id, _ | .list _, _ | .bag _, _ | .tuple _, _ | .adt .., _
  | .table .., _ | .dsl .., _ | .span, _ | .bool, _ => rfl

theorem nilL {α : Type} {a b : List α} (h : a ++ b = []) : a = [] := (List.append_eq_nil_iff.1 h).1
theorem nilR {α : Type} {a b : List α} (h : a ++ b = []) : b = [] := (List.append_eq_nil_iff.1 h).2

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

/-- Check's wireType rule reads every type `ServiceV.wireTys` lists: a check with no finding leaves no function or
fresh-id source on the wire, so `Checked.wire` fails only for what the loader builds (type variables, the prelude's
Bool and Nil, a variant's keys and atoms), never for a user's spec. -/
theorem wiress_of_empty : (vs : List (List Ty)) → vs.all (·.isEmpty) = true → Ty.wiress vs = true
  | [], _ => rfl
  | [] :: vs, h => by simp only [List.all_cons, List.isEmpty_nil, Bool.true_and] at h; simp [Ty.wiress, Ty.wires, wiress_of_empty vs h]
  | (_ :: _) :: _, h => by simp at h

mutual
/-- An instance key type crosses the wire: it holds no function. -/
theorem wire_of_orderable : (t : Ty) → t.orderable = true → t.wire = true
  | .int, _ | .point _, _ | .str, _ | .id, _ | .span, _ => rfl
  | .tuple ts, h => wires_of_orderables ts h
  | .bool, _ => rfl
  | .adt _ _ [fs], h => by
    simp only [Ty.wire, Ty.wiress, wires_of_orderables fs h, Bool.and_true]
  | .adt _ _ [], _ => rfl
  | .adt _ _ (f :: g :: vs), h => wiress_of_empty _ h
  | .list _, h | .bag _, h | .table .., h | .fn .., h | .param _, h | .dsl .., h => by simp [Ty.orderable] at h
theorem wires_of_orderables : (ts : List Ty) → Ty.orderables ts = true → Ty.wires ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Ty.orderables, Bool.and_eq_true] at h
    simp [Ty.wires, wire_of_orderable t h.1, wires_of_orderables ts h.2]
end

theorem wireTys_wire {T : List TypeDecl} {s : SpecV} {handles : List HandleSite} {captures : List (SiteId × List Ty)}
    {sent : ServiceV → List HandleSite} (h : SpecV.illegal T s handles captures sent = []) :
    ∀ v ∈ s.services, ∀ t ∈ v.wireTys, t.wire = true := by
  intro v hv t ht
  simp only [SpecV.illegal] at h
  have h0 := nil_of_eraseDups h
  have htop := nilL h0
  have own : ∀ w ∈ s.services, ∀ what t, (what, t) ∈ [("caller", w.caller), ("event", w.event)] ++
      w.commands.flatMap (fun c => [(c.name ++ " input", c.input), (c.name ++ " rejection", c.rejection)]) ++
      w.queries.flatMap (fun q => [(q.name ++ " input", q.input), (q.name ++ " output", q.output)]) ++
      w.sources.map (fun (n, t) => (n ++ " event", t)) → t.wire = true := fun w hw what t hp => by
    have hs := nilL (List.flatMap_eq_nil_iff.1 (nilR (nilL (nilL (nilL (nilL htop))))) w hw)
    have hwire := List.filterMap_eq_nil_iff.1 (nilR (nilL (nilL (nilL (nilL (nilL (nilL (nilL (nilL hs)))))))))
    exact none_of_ite (hwire (what, t) hp)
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
    have hs := nilL (List.flatMap_eq_nil_iff.1 (nilR (nilL (nilL (nilL (nilL htop))))) v hv)
    have hunk := List.filterMap_eq_nil_iff.1 (nilR (nilL (nilL (nilL (nilL (nilL (nilL hs))))))) sub hsub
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
        have hext := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 (nilR (nilL (nilL (List.flatMap_eq_nil_iff.1
          (nilR (nilL (nilL (nilL htop)))) x hx))))) _ hd
        simpa [DeclaredV.wireTypes, DeclaredV.types] using hext
      | _ => simp at hdu
  · have hdecl := List.filter_eq_nil_iff.1 (List.map_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 (nilR h0) v hv)) _ hd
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
    have hs := nilL (List.flatMap_eq_nil_iff.1 (nilR (nilL (nilL (nilL (nilL htop))))) v hv)
    have hk := none_of_ite (List.filterMap_eq_nil_iff.1 (nilR (nilL (nilL (nilL (nilL hs))))) m hm)
    exact wire_of_orderable _ (by simp only [Bool.and_eq_true] at hk; exact hk.1)

/-- A check with no finding establishes `Checked` of every service, at the sites of the program the spec came from:
each fact's failure would be a finding. -/
theorem check_ok {T : List TypeDecl} {P : List AnySite} {E : List AnyEffectSite} {s : SpecV} {handles : List HandleSite}
    {captures : List (SiteId × List Ty)} (hP : SitesUnique P) (hreach : ∀ v ∈ s.services, v.Reach P E)
    (hloaded : ∀ v ∈ s.services, v.loadedTys = true) (hok : ∀ v ∈ s.services, v.wireOk T = true)
    (h : SpecV.illegal T s handles captures ServiceV.sentHandles = []) (hrules : ∀ v ∈ s.services, v.ruleNameRules = []) :
    ∀ v ∈ s.services, Checked P E T v := by
  intro v hv
  simp only [SpecV.illegal] at h
  replace h := nilL (nil_of_eraseDups h)
  have hs := nilL (List.flatMap_eq_nil_iff.1 (nilR (nilL (nilL (nilL (nilL h))))) v hv)
  have hsent := List.filterMap_eq_nil_iff.1 (List.flatMap_eq_nil_iff.1 (nilR (nilL h)) v hv)
  have hkeys := List.filterMap_eq_nil_iff.1 (nilR (nilL (nilL (nilL (nilL hs)))))
  have hstate := List.filterMap_eq_nil_iff.1 (nilR (nilL (nilL (nilL (nilL (nilL (nilL (nilL hs))))))))
  have hwire := List.filterMap_eq_nil_iff.1 (nilR (nilL (nilL (nilL (nilL (nilL (nilL (nilL (nilL hs)))))))))
  have hnames := nilR (nilL (nilL (nilL (nilL (nilL (nilL (nilL (nilL (nilL (nilL hs))))))))))
  have hinits := List.filterMap_eq_nil_iff.1 (nilL (nilL (nilL (nilL (nilL (nilL (nilL (nilL (nilL (nilL (nilL hs)))))))))))
  have htables := List.filterMap_eq_nil_iff.1 (nilR hs)
  have hunknown := List.filterMap_eq_nil_iff.1 (nilR (nilL (nilL (nilL (nilL (nilL (nilL hs)))))))
  refine ⟨hP, hreach v hv, fun m hm => ?_, fun q hq => ?_, ⟨?_, fun m hm => ?_⟩,
    fun x hx => ?_, hloaded v hv, ⟨?_, fun m hm => ?_, ?_, ?_⟩, hok v hv, ?_, ?_, ?_, fun sub hsub => ?_, ?_,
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
  · exact nodup_of_duplicates (nilL (List.map_eq_nil_iff.1 (nilL (nilL hnames))))
  · have hx : ∀ x ∈ s.externals, (x.declares.map (·.name)).Nodup := fun x hx => nodup_of_duplicates
      (List.map_eq_nil_iff.1 (nilL (nilL (nilL (nilL (List.flatMap_eq_nil_iff.1 (nilR (nilL (nilL (nilL h)))) x hx))))))
    have htop := (List.nodup_append.1 (nodup_of_duplicates
      (List.map_eq_nil_iff.1 (nilR (nilL (nilL (nilL (nilL (nilL (nilL h)))))))))).2.1
    refine ((s.declared v hv).map _).nodup_iff.2 ?_
    simp only [List.map_flatMap, List.map_map, Function.comp_def]
    refine List.pairwise_flatMap.2 ⟨fun x hx' => ?_, (List.pairwise_map.1 htop).imp fun hne p hp q hq hpq => ?_⟩
    · simpa [List.map_map, Function.comp_def] using
        (hx x hx').map (fun n => (x.name, n)) fun _ _ hab h => hab (Prod.mk.inj h).2
    · simp only [List.mem_map] at hp hq
      obtain ⟨_, -, rfl⟩ := hp
      obtain ⟨_, -, rfl⟩ := hq
      exact hne (Prod.mk.inj hpq).1
  · have h2 := nilR (nilL hnames)
    split at h2
    · assumption
    · cases h2
  · exact none_of_ite (hunknown sub hsub)
  · exact nodup_of_duplicates (List.map_eq_nil_iff.1 (nilR hnames))
  · have h := hinits m hm
    cases he : (m.instances.fn (v.init, ())).isEmpty
    · simp [he] at h
    · exact List.isEmpty_iff.1 he

/-- A check with no finding names every handle by a literal and finds every external one declared. -/
theorem handles_ok {T : List TypeDecl} {s : SpecV} {handles : List HandleSite} {captures : List (SiteId × List Ty)}
    {sent : ServiceV → List HandleSite} (h : SpecV.illegal T s handles captures sent = []) :
    ∀ x ∈ handles, x.Named s := by
  intro x hx
  simp only [SpecV.illegal] at h
  replace h := nilL (nil_of_eraseDups h)
  have hu := List.filterMap_eq_nil_iff.1 (nilR (nilL (nilL h))) x hx
  cases hn : x.name with
  | none => simp [hn] at hu
  | some n =>
    refine ⟨n, hn, ?_⟩
    simp only [hn] at hu
    cases hb : (!x.kind.isExternal || s.services.all fun v => v.declared.any fun (_, d) => x.declaredBy n d)
    · simp only [hb] at hu; cases hu
    · rfl

theorem isData_of_embeddable : (t : Ty) → t.embeddable = true → t.isData = true
  | .int, _ | .str, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => rfl
  | .dsl k _, h => by simpa [Ty.embeddable, Ty.isData] using h
  | .adt _ _ vs, h => by simpa [Ty.embeddable, Ty.isData] using isDatass_of vs h
  | .tuple ts, h => by simpa [Ty.embeddable, Ty.isData] using isDatas_of ts h
  | .list t, h | .bag t, h => by simpa [Ty.embeddable, Ty.isData] using isData_of_embeddable t h
  | .table k w, h => by
    simp only [Ty.embeddable, Bool.and_eq_true] at h
    simp [Ty.isData, isData_of_embeddable k h.1, isData_of_embeddable w h.2]
  | .fn .., h | .param _, h => by simp [Ty.embeddable] at h
where
  isDatas_of : (ts : List Ty) → Ty.embeddables ts = true → Ty.isDatas ts = true
    | [], _ => rfl
    | t :: ts, h => by
      simp only [Ty.embeddables, Bool.and_eq_true] at h
      simp [Ty.isDatas, isData_of_embeddable t h.1, isDatas_of ts h.2]
  isDatass_of : (vs : List (List Ty)) → Ty.embeddabless vs = true → Ty.isDatass vs = true
    | [], _ => rfl
    | ts :: vs, h => by
      simp only [Ty.embeddabless, Bool.and_eq_true] at h
      simp [Ty.isDatass, isDatas_of ts h.1, isDatass_of vs h.2]

theorem stateTysOk_iff {v : ServiceV} : v.stateTysOk = true ↔
    (v.records.embeddable = true ∧ v.records.plainKeys = true) ∧
      (∀ m ∈ v.machines, m.table.embeddable = true ∧ m.table.plainKeys = true) ∧
      (pendingEntry (shapes v)).embeddable = true ∧ (pendingEntry (shapes v)).plainKeys = true ∧
      (v.event.embeddable = true ∧ v.event.plainKeys = true) ∧ (v.caller.embeddable = true ∧ v.caller.plainKeys = true) := by
  simp [ServiceV.stateTysOk, and_assoc]

theorem Checked.callerData {P : List AnySite} {E : List AnyEffectSite} {T : List TypeDecl} {v : ServiceV}
    (chk : Checked P E T v) : v.caller.isData = true :=
  isData_of_embeddable _ (stateTysOk_iff.1 chk.stateTysOk).2.2.2.2.2.1

end Tazuna.Ir
