import Tazuna.Semantics.CutChecked

/-! A cut service is a checked spec of the cut program. -/

namespace Tazuna.Ir

variable {T : Program} {W : NodeRef → Prop} (K : Closed T)

namespace Closed

/-- What the cut of a definition has when the definition has `P` holds of the cut's. -/
theorem definition_of {P : {s : Signature} → {k : Nat} → s.Def T k → Prop} {Q : {s : Signature} → {k : Nat} → {U : Signatures} → s.Def U k → Prop}
    (hP : ∀ (i : Fin K.places.length) {s : Signature}, (∀ t ∈ s.captured, t.within K.types.has = true) →
      ∀ (d : s.Def T K.places[i]) h w, P d → Q (K.cutDef i d h w))
    (hT : ∀ (j : Nat) (s : Signature) (hj : T.signatures[j]? = some s), P (T.code.definition j s hj)) {k : Nat} {s : Signature}
    (hs : K.program.signatures[k]? = some s) : Q (K.program.code.definition k s hs) := by
  rcases K with ⟨M, _, rfl⟩
  exact Code.ofEntries_of (h := M.entries_all) (P := fun d => Q d)
    (fun i => hP i (M.signature_within (M.mem_places.1 (List.getElem_mem i.2))).1 _ (M.names i) (M.bodies_within i) (hT _ _ _)) hs

end Closed

/-- What holds of the definitions names find holds of every definition. -/
theorem Code.definition_of {D : Code T} {P : {s : Signature} → {k : Nat} → s.Def T k → Prop}
    (h : ∀ {s : Signature} (h : T.At T.size s), P (D.definition h.place s h.getElem?_place)) (k : Nat) (s : Signature)
    (e : T.signatures[k]? = some s) : P (D.definition k s e) := by
  have hat : T.At T.size s := ⟨k, (Array.getElem?_eq_some_iff.1 e).1, e⟩
  have move : ∀ (j : Nat) (e' : T.signatures[j]? = some s), j = k → P (D.definition j s e') → P (D.definition k s e) := by
    rintro j e' rfl h; exact h
  exact move _ hat.getElem?_place (hat.place_eq e) (h hat)

namespace Closed

abbrev DefAll (Q : Ty → Prop) : {s : Signature} → {k : Nat} → {U : Signatures} → s.Def U k → Prop
  | .global .., _, _, e => ExprAt.All Q e
  | .site _ Γ _, _, _, d => Q (.tuple Γ) ∧ (SiteBodyAt.body d).All Q

theorem all {P Q : Ty → Prop} (hPQ : ∀ t, t.within K.types.has = true → P t → Q t) (h : T.code.All P) : K.program.code.All Q := by
  have key {k : Nat} {s : Signature} (hs : K.program.signatures[k]? = some s) : DefAll Q (K.program.code.definition k s hs) := by
    refine K.definition_of (P := DefAll P) (Q := DefAll Q) ?_ (Code.definition_of (P := DefAll P) fun {s} hs => ?_) hs
    · intro i s hc d hd hw h
      cases s with
      | global => exact ExprAt.all_retable K.le hPQ _ _ (ExprAt.all_map _ _ h)
      | site => exact ⟨hPQ _ (Ty.within_tuple.2 hc) h.1, ExprAt.all_retable K.le hPQ _ _ (ExprAt.all_map _ _ h.2)⟩
    · cases s with
      | global n t => exact h.1 ⟨n, hs⟩
      | site n Γ t => exact h.2 ⟨n, hs⟩
  exact ⟨fun g => key g.found.getElem?_place, fun s => key s.found.getElem?_place⟩

theorem placed : K.program.code.Placed fun _ => True :=
  ⟨fun _ => ExprAt.placed_of_all (fun _ => trivial) _, fun _ => ⟨trivial, ExprAt.placed_of_all (fun _ => trivial) _⟩⟩

def loaded (p : Loaded T) : Loaded K.program where
  declared := K.types.declarations.map (·, default)
  declared_eq := (List.map_map ..).trans (List.map_id _)
  table := p.table.le K.le
  ok := K.all (fun _ w h => h.le K.le w) p.ok

theorem handles {h : HandleSite} (hh : h ∈ K.program.code.collect handlesC) : h ∈ T.code.collect handlesC := by
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hh
  have hd := Array.getElem?_eq_getElem k.2
  obtain ⟨j, hj, hr⟩ := K.definition_rel hd
  have hat : T.At T.size K.program.signatures[k] := ⟨j, (Array.getElem?_eq_some_iff.1 hj).1, hj⟩
  obtain rfl := hat.place_eq hj
  have hk : h ∈ handlesC (K.program.code.definition k _ hd).body := hk
  rw [← forall2_eq hr.handlesC] at hk
  exact Code.mem_collect _ handlesC hat hk

end Closed

section
variable {K : Closed T} {v : ServiceV T} (h : v.KeptBy K)

theorem ServiceV.Equivariant.cut_self (he : v.Equivariant) (R : ValRen) : (v.cut h).Self R := by
  have hs := he.self R
  have hd := h.tys.decl.data
  refine ⟨rfl, (Ty.rel0_push_left K.le hd).2 ((Ty.rel0_push_right K.le hd).2 hs.initial),
    Closure.cut_left (h.funs _ root_apply) (Closure.cut_rel (h.funs _ root_apply) hs.apply), forall2_refl_of fun d hd => ?_, forall2_refl_of fun x hx => ?_,
    forall2_refl_of fun m hm => ?_, forall2_refl_of fun x hx => ?_, RuleV.cuts_left _ (RuleV.cuts_rel _ hs.invariants),
    forall2_refl_of fun r hr => ?_, rfl⟩
  · rcases ServiceV.declaration_cut h hd with ⟨x, hx, hk, rfl⟩ | ⟨x, hx, hk, rfl⟩ | ⟨x, hx, hk, rfl⟩ | ⟨x, hx, hk, rfl⟩
    · exact .command (CommandEntry.cut_left hk (CommandEntry.cut_rel hk (he.command R hx)))
    · exact .query (QueryEntry.cut_left hk (QueryEntry.cut_rel hk (he.query R hx)))
    · exact .ownCommand (CommandEntry.cut_left hk (CommandEntry.cut_rel hk (he.ownCommand R hx)))
    · exact .ownQuery (QueryEntry.cut_left hk (QueryEntry.cut_rel hk (he.ownQuery R hx)))
  · obtain ⟨x, hx', rfl⟩ := List.mem_pmap.1 hx
    have := forall2_self hs.subscriptions x hx'
    have hk := h.funs _ (root_subscribe hx')
    obtain ⟨⟨_, _, _, _⟩, _⟩ := x
    cases this with
    | mk hw => exact .mk (Closure.cut_left hk (Closure.cut_rel hk hw))
  · obtain ⟨m, hm', hk, rfl⟩ := ServiceV.machine_cut h hm
    exact MachineV.cut_left hk (MachineV.cut_rel hk (forall2_self hs.machines m hm'))
  · obtain ⟨x, hx', rfl⟩ := List.mem_pmap.1 hx
    have hk := h.funs _ (root_reaction hx')
    exact ⟨rfl, Closure.cut_left hk (Closure.cut_rel hk (forall2_self hs.reactions x hx').react)⟩
  · obtain ⟨r, hr', rfl⟩ := List.mem_pmap.1 hr
    exact DeadlineV.cut_left _ (DeadlineV.cut_rel _ (forall2_self hs.deadlines r hr'))

/-- The cut service as a spec of its own, checked. -/
def CheckedSpec.cut (c : CheckedSpec T W) (chk : Checked v) (he : v.Equivariant) (ok : v.TysWithin (Ty.Ok T true))
    (hd : ∀ h ∈ T.code.collect handlesC, h.declaredIn v.declared = true) : CheckedSpec K.program (fun _ => True) where
  loaded := K.loaded c.loaded
  spec := ⟨[v.cut h], []⟩
  placedServices _ _ := trivial
  placed := K.placed
  checked _ hm := by cases List.mem_singleton.1 hm; exact chk.cut h he
  handles x hx := by
    show ([v.cut h].all _) = true
    rw [List.all_cons, List.all_nil, Bool.and_true]
    exact hd x (K.handles hx)
  self R _ hm := by cases List.mem_singleton.1 hm; exact he.cut_self h R
  ok _ hm := by cases List.mem_singleton.1 hm; exact (ServiceV.cut_tysWithin h (h.tys.and ok)).mono fun _ hq => hq.2.le K.le hq.1

end

end Tazuna.Ir
