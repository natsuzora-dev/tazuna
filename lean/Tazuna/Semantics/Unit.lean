import Tazuna.Semantics.CutState
import Tazuna.Semantics.CutSpec

/-! A step of one kind, taken by the service that has only that kind, over the program it runs. -/

namespace Tazuna.Ir

variable {T : Program} {K : Closed T} {v : ServiceV T}

open Step

section
variable (k : StepKind v)

theorem ServiceV.Equivariant.only (he : v.Equivariant) : (v.only k).Equivariant where
  caller := he.caller
  keys := he.keys
  states := he.states
  self R := by
    have hs := he.self R
    refine ⟨rfl, hs.initial, hs.apply, forall2_refl_of ?_, forall2_refl_of ?_, hs.machines, hs.reactions, hs.invariants, hs.deadlines, rfl⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx; exact .ownCommand (he.ownCommand R hx')
        · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx; exact .ownQuery (he.ownQuery R hx')
      · cases k with
        | command i => obtain rfl := List.mem_singleton.1 hx; exact .command (he.command R (List.get_mem _ _))
        | query i => obtain rfl := List.mem_singleton.1 hx; exact .query (he.query R (List.get_mem _ _))
        | _ => exact nomatch hx
    · intro x hx
      exact forall2_self hs.subscriptions x ((ServiceV.subscriptions_only k).subset hx)

variable (h : (v.only k).KeptBy K)

theorem ServiceV.unit_stepRel (he : v.Equivariant) (R : ValRen) : StepRel R v.toServiceBody ((v.only k).cut h).toServiceBody :=
  have hs := ServiceV.cut_stepRel h (he.only k) R
  ⟨hs.program, hs.apply, ServiceV.ownCommands_only k ▸ hs.ownCommands, ServiceV.ownQueries_only k ▸ hs.ownQueries, hs.machines, hs.reactions,
    hs.invariants, hs.cascadeLimit, hs.caller, hs.caller'⟩

theorem ServiceV.deadlines_unit (he : v.Equivariant) : Forall2 (DeadlineV.Rel ValRen.refl) v.deadlines ((v.only k).cut h).deadlines :=
  forall2_pmap _ fun d hd hk => DeadlineV.cut_rel hk (forall2_self (he.self ValRen.refl).deadlines d hd)

end

theorem ServiceV.commands_only_command (i : Fin v.commands.length) : (v.only (.command i)).commands = [v.commands.get i] := by
  simp [ServiceOf.commands, ServiceV.only, List.filterMap_append, List.filterMap_map, Function.comp_def, filterMap_none, DeclaredV.command?]
  rfl

theorem ServiceV.queries_only_query (i : Fin v.queries.length) : (v.only (.query i)).queries = [v.queries.get i] := by
  simp [ServiceOf.queries, ServiceV.only, List.filterMap_append, List.filterMap_map, Function.comp_def, filterMap_none, DeclaredV.query?]
  rfl

theorem shapes_only (k : StepKind v) : shapes (v.only k) = shapes v := rfl

theorem MachineV.timers_cut {d e : Ty} {m : MachineV T d e} (h : m.KeptBy K) : (m.cut h).timers.isSome = m.timers.isSome := by
  simp [MachineV.cut]

theorem ServiceV.machines_length_cut (h : v.KeptBy K) : (v.cut h).machines.length = v.machines.length := List.length_pmap

theorem ServiceV.machine_at_cut (h : v.KeptBy K) (j : Nat) (hj : j < v.machines.length) :
    ∃ hk, (v.cut h).machines.get ⟨j, Nat.lt_of_lt_of_eq hj (machines_length_cut h).symm⟩ = (v.machines.get ⟨j, hj⟩).cut hk :=
  ⟨h.machine (List.get_mem _ _), List.getElem_pmap _ _ _⟩

/-- The kind among the kinds of the service that has only it. -/
def StepKind.unit : (k : StepKind v) → (h : (v.only k).KeptBy K) → StepKind ((v.only k).cut h)
  | .command i, h => .command ⟨0, (congrArg List.length (ServiceV.commands_cut h)).trans (List.length_pmap.trans (congrArg List.length (ServiceV.commands_only_command i))) ▸ Nat.one_pos⟩
  | .query i, h => .query ⟨0, (congrArg List.length (ServiceV.queries_cut h)).trans (List.length_pmap.trans (congrArg List.length (ServiceV.queries_only_query i))) ▸ Nat.one_pos⟩
  | .response k, h => .response ⟨k.1, forall2_length (shapes_cut h) ▸ k.2⟩
  | .event _, _ => .event ⟨0, Nat.one_pos⟩
  | .clock, _ => .clock
  | .timer j ht, h => .timer ⟨j.1, Nat.lt_of_lt_of_eq j.2 (ServiceV.machines_length_cut h).symm⟩ (by
      obtain ⟨hk, e⟩ := ServiceV.machine_at_cut h j.1 j.2
      rw [e]
      exact (MachineV.timers_cut hk).trans ht)

/-- A command's payload is one of the related command's. -/
theorem CommandEntry.Rel.payload_cut {R : ValRen} {d e : Ty} {s : Side} {x : CommandEntry T d e s} {y : CommandEntry K.program d e s}
    (h : x.Rel R y) (hw : x.payload.within K.types.has = true) (hc : x.payload.comparable T = true) (a : x.payload.den0 T) :
    ∃ b : y.payload.den0 K.program, WireVal.Rel ValRen.refl ⟨_, a⟩ ⟨_, b⟩ := by
  cases h; exact ⟨Ty.pushV K.le hw a, .mk (Ty.rel0_push hw hc a)⟩

theorem QueryEntry.Rel.payload_cut {R : ValRen} {d : Ty} {s : Side} {x : QueryEntry T d s} {y : QueryEntry K.program d s}
    (h : x.Rel R y) (hw : x.payload.within K.types.has = true) (hc : x.payload.comparable T = true) (a : x.payload.den0 T) :
    ∃ b : y.payload.den0 K.program, WireVal.Rel ValRen.refl ⟨_, a⟩ ⟨_, b⟩ := by
  cases h; exact ⟨Ty.pushV K.le hw a, .mk (Ty.rel0_push hw hc a)⟩

theorem Checked.wireComparable (chk : Checked v) {t : Ty} (ht : t ∈ v.wireTys) : t.comparable T = true :=
  (Bool.and_eq_true _ _ ▸ List.all_eq_true.1 chk.wire t ht).2

/-- The types a service's structure names. -/
def ServiceV.tys (v : ServiceV T) : List Ty :=
  v.data :: v.event :: v.caller :: v.machines.flatMap (fun m => [m.key, m.state]) ++ v.declarations.flatMap DeclaredV.wireTypes ++
    v.subscriptions.map (·.event) ++ v.declared.flatMap (·.2.types)

theorem DeclaredV.tysWithin_iff {Q : Ty → Prop} {d e c : Ty} {x : DeclaredV T d e c} : x.TysWithin Q ↔ ∀ t ∈ x.wireTypes, Q t := by
  cases x <;> simp [DeclaredV.TysWithin, DeclaredV.wireTypes, DeclaredV.types]

theorem ServiceV.tysWithin_iff {v : ServiceV T} {Q : Ty → Prop} : v.TysWithin Q ↔ ∀ t ∈ v.tys, Q t := by
  simp only [ServiceV.tys, List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨h.data, h.event, h.caller, ⟨⟨fun m hm => by simpa using h.machines m hm, fun d hd => DeclaredV.tysWithin_iff.1 (h.declarations d hd)⟩, h.subscriptions⟩, h'⟩
  · rintro ⟨h1, h2, h3, ⟨⟨h4, h5⟩, h6⟩, h7⟩
    exact ⟨⟨h1, h2, h3, fun m hm => by simpa using h4 m hm, fun d hd => DeclaredV.tysWithin_iff.2 (h5 d hd), h6⟩, h7⟩

/-- The part of the program the service runs: its functions with all that they name, and the types it names. -/
def ServiceV.marks (v : ServiceV T) (hT : T.code.Within T.has) : Marks T.code :=
  T.code.close hT ((rootFuns v).map fun f => ⟨f.2.site.found.place, f.2.site.found.place_lt⟩) v.tys

theorem ServiceV.keptBy_marks {v : ServiceV T} (hT : T.code.Within T.has) (h : v.TysWithin (·.within T.has = true)) : v.KeptBy (v.marks hT).cut where
  funs f hf := Code.close_has (hD := hT) (List.mem_map.2 ⟨f, hf, rfl⟩)
  tys := ServiceV.tysWithin_iff.2 fun t ht => Code.close_within (hD := hT) ht (ServiceV.tysWithin_iff.1 h t ht)

theorem ServiceV.only_tysWithin (k : StepKind v) {Q : Ty → Prop} (hq : v.TysWithin Q) : (v.only k).TysWithin Q where
  decl :=
    { hq.decl with
      declarations := fun d hd => by
        rcases List.mem_append.1 hd with hd | hd
        · rcases List.mem_append.1 hd with hd | hd <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd <;>
            obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hx <;> cases y <;> cases e <;> exact hq.decl.declarations _ hy
        · have of {α : Type} {f : DeclaredV T v.data v.event v.caller → Option α} {xs : List α} (e : v.declarations.filterMap f = xs) (i : Fin xs.length) :
              ∃ y ∈ v.declarations, f y = some (xs.get i) := List.mem_filterMap.1 (e ▸ List.get_mem _ i)
          cases k with
          | command i =>
            obtain rfl := List.mem_singleton.1 hd
            obtain ⟨y, hy, e⟩ := of (f := DeclaredV.command?) rfl i
            cases y <;> cases e; exact hq.decl.declarations _ hy
          | query i =>
            obtain rfl := List.mem_singleton.1 hd
            obtain ⟨y, hy, e⟩ := of (f := DeclaredV.query?) rfl i
            cases y <;> cases e; exact hq.decl.declarations _ hy
          | _ => exact nomatch hd
      subscriptions := fun x hx => hq.decl.subscriptions x ((ServiceV.subscriptions_only k).subset hx) }
  declared := hq.declared

/-- The service that has only the kind, as a checked spec of the program `K` keeps. -/
def CheckedSpec.unit {W : NodeRef → Prop} (c : CheckedSpec T W) (hv : v ∈ c.spec.services) (k : StepKind v) (h : (v.only k).KeptBy K) :
    CheckedSpec K.program (fun _ => True) :=
  c.cut h ((c.checked v hv).only k) ((c.equivariant v hv).only k) (ServiceV.only_tysWithin k (c.ok v hv))
    fun x hx => List.all_eq_true.1 (c.handles x hx) v hv

end Tazuna.Ir
