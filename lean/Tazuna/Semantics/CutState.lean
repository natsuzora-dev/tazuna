import Tazuna.Semantics.CutChecked
import Tazuna.Semantics.Kept

/-! A state of a service as one of the cut service. -/

namespace Tazuna.Ir

variable {T : Program} {K : Closed T}

open Step

/-- What a kept function reaches is kept. -/
theorem Closed.keeps_reached {f : AnyClosure T} (hf : K.Keeps f) {s : AnySite T} (hs : s ∈ f.2.row (T.code.reached sitesC)) :
    K.has[s.site.found.place]'s.site.found.place_lt = true := by
  obtain ⟨s', -, h⟩ := forall2_mem_left (Closure.cut_row f.2 hf) s hs
  cases h with
  | @mk Γ t s s' h =>
    obtain ⟨n, hn⟩ := s
    obtain ⟨n', hn'⟩ := s'
    obtain rfl : n = n' := h
    obtain ⟨hj, e⟩ := K.getElem?_signatures.1 hn'.getElem?_place
    have := hn.place_eq (Array.getElem?_eq_some_iff.2 ⟨K.places[hn'.place].2, e⟩)
    simp only [this]
    exact K.mem_places.1 (List.getElem_mem hj)

variable {d e : Ty}

def Ensures.cut {i o : Ty} : {j : Option Ty} → (x : Ensures (Fun T) i o j) → (∀ f ∈ x.get?, K.Keeps f.any) → Ensures (Fun K.program) i o j
  | _, .command, _ => .command
  | _, .query f, h => .query (f.cut (h f rfl))

structure ExternalRequestV.KeptBy (K : Closed T) (r : ExternalRequestV T e) : Prop where
  payload : r.payload.within K.types.has = true
  ensures : ∀ f ∈ r.ensures.get?, K.Keeps f.any
  onResponse : K.Keeps r.onResponse.any

def ExternalRequestV.cut (r : ExternalRequestV T e) (h : r.KeptBy K) : ExternalRequestV K.program e where
  handle := r.handle
  payload := r.payload
  result := r.result
  rejection := r.rejection
  value := Ty.pushV K.le h.payload r.value
  ensures := r.ensures.cut h.ensures
  onResponse := r.onResponse.cut h.onResponse
  structureFree := (Ty.isStructureFree_eq_le K.le h.payload).trans r.structureFree

/-- A value that crosses the wire, in the cut program. -/
def WireVal.cut (K : Closed T) (w : WireVal T) (h : w.1.within K.types.has = true) : WireVal K.program := ⟨w.1, Ty.pushV K.le h w.2⟩

theorem WireVal.cut_rel {R : ValRen} {w : WireVal T} (h : w.1.within K.types.has = true) (hs : WireVal.Rel R w w) : WireVal.Rel R w (w.cut K h) := by
  cases hs with | mk hs => exact .mk ((Ty.rel0_push_right K.le h).2 hs)

theorem WireVal.cut_left {R : ValRen} {T' : Signatures} {w : WireVal T} {u : WireVal T'} (h : w.1.within K.types.has = true)
    (hs : WireVal.Rel R w u) : WireVal.Rel R (w.cut K h) u := by
  cases hs with | mk hs => exact .mk ((Ty.rel0_push_left K.le h).2 hs)

def Requester.KeptBy (K : Closed T) : Requester T → Prop
  | .machine _ k => k.1.within K.types.has = true
  | .reaction _ => True

def Requester.cut (K : Closed T) : (r : Requester T) → r.KeptBy K → Requester K.program
  | .machine n k, h => .machine n (k.cut K h)
  | .reaction n, _ => .reaction n

structure Step.Pending.KeptBy (K : Closed T) (p : Pending T e) : Prop where
  requester : p.requester.KeptBy K
  request : p.request.KeptBy K

def Step.Pending.cut (p : Pending T e) (h : p.KeptBy K) : Pending K.program e :=
  ⟨p.id, p.requester.cut K h.requester, p.external, p.request.cut h.request⟩

def Step.Instance.cut {m : MachineV T d e} (h : m.KeptBy K) (i : Instance m) : Instance (m.cut h) :=
  ⟨Ty.pushV K.le h.tys.1 i.key, Ty.pushV K.le h.tys.2 i.state⟩

def Step.Instances.cut {m : MachineV T d e} (h : m.KeptBy K) (l : Instances m) : Instances (m.cut h) :=
  ⟨l.1.map (·.cut h), by
    have := l.2
    unfold KeysUnique instEntries at this ⊢
    rw [List.map_map]
    refine List.pairwise_map.2 ((List.pairwise_map.1 this).imp fun h' => ?_)
    exact ⟨(Ty.pushV_beq K.le h.tys.1 _ _).trans h'.1, (Ty.pushV_beq K.le h.tys.1 _ _).trans h'.2⟩⟩

def Step.Machines.cut : {ms : List (MachineV T d e)} → (h : ∀ m ∈ ms, m.KeptBy K) → Machines ms → Machines (ms.pmap MachineV.cut h)
  | _, _, .nil => .nil
  | _, h, .cons l rest => .cons (l.cut (h _ List.mem_cons_self)) (Machines.cut (fun m hm => h m (List.mem_cons_of_mem _ hm)) rest)

variable {v : ServiceV T} (h : v.KeptBy K)

def State.cut (s : State v) (hp : ∀ p ∈ s.pending, p.KeptBy K) : State (v.cut h) where
  data := Ty.pushV K.le h.tys.decl.data s.data
  machines := Machines.cut (fun _ => h.machine) s.machines
  pending := s.pending.pmap Pending.cut hp
  now := s.now
  fresh := s.fresh
  nextId := s.nextId
  pending_lt p hm := by obtain ⟨p, hm', rfl⟩ := List.mem_pmap.1 hm; exact s.pending_lt p hm'
  pending_nodup := (congrArg List.Nodup (map_pmap_congr Pending.cut _ _ _ _ fun _ _ => rfl)).mpr s.pending_nodup

include h in
/-- Every request a state keeps is one the cut keeps the functions of. -/
theorem Step.PendingInv.keeps {s : State v} (hs : PendingInv s) : ∀ p ∈ s.pending, p.KeptBy K := by
  intro p hp
  obtain ⟨x, hx⟩ := hs p hp
  obtain ⟨sh, hsh, fx, e⟩ := pendingOf_mem (shapes v) p.id x
  obtain ⟨S, hS, hin⟩ := mem_shapes.1 hsh
  have hk : ∀ s ∈ S, K.has[s.site.found.place]'s.site.found.place_lt = true := by
    simp only [requesterShapes, List.mem_append, List.mem_map] at hS
    rcases hS with ⟨m, hm, e⟩ | ⟨x, hx, e⟩ <;> obtain ⟨-, rfl⟩ := Prod.mk.inj e
    · exact fun _ => Closed.keeps_reached (h.machine hm).entry
    · exact fun _ => Closed.keeps_reached (h.funs _ (root_reaction hx))
  have hq : ∀ t ∈ sh.requester.fields, t.within K.types.has = true := fun t ht => by
    obtain ⟨m, hm, rfl⟩ := key_of_requester_field hsh ht
    exact (h.tys.decl.machines m hm).1
  rw [← hx, e]
  obtain ⟨⟨⟨n, i, o, j, ens, f, hi⟩, x, o⟩, r⟩ := sh
  refine ⟨?_, h.tys.declared _ (ExternalKind.owner_mem o) _ List.mem_cons_self, fun f hf => ?_, hk _ hin.1⟩
  · cases r with
    | machine n k => exact hq k List.mem_cons_self
    | reaction => trivial
  cases ens with
  | command => cases hf
  | query f' => cases hf; exact hk _ (hin.2 _ rfl)

section Rel

theorem Ensures.cut_rel {R : ValRen} {i o : Ty} {j : Option Ty} {x : Ensures (Fun T) i o j} (hk : ∀ f ∈ x.get?, K.Keeps f.any)
    (hs : Ensures.Rel R x x) : Ensures.Rel R x (x.cut hk) := by
  cases x with
  | command => exact .command
  | query f => cases hs with | query hs => exact .query (Closure.cut_rel (hk f rfl) hs)

theorem ExternalRequestV.cut_rel {R : ValRen} {r : ExternalRequestV T e} (hk : r.KeptBy K) (hs : ExternalRequestV.Rel R r r) :
    ExternalRequestV.Rel R r (r.cut hk) := by
  cases hs with
  | mk _ _ _ _ h1 h2 h3 => exact .mk _ _ _ _ ((Ty.rel0_push_right K.le hk.payload).2 h1) (Ensures.cut_rel hk.ensures h2) (Closure.cut_rel hk.onResponse h3)

theorem Requester.cut_rel {R : ValRen} {r : Requester T} (hk : r.KeptBy K) (hs : Requester.Rel R r r) : Requester.Rel R r (r.cut K hk) := by
  cases hs with
  | machine n h => exact .machine n (WireVal.cut_rel hk h)
  | reaction n => exact .reaction n

theorem Step.Pending.cut_rel {R : Renaming} {p : Pending T e} (hk : p.KeptBy K) (hs : Pending.Rel R p p) : Pending.Rel R p (p.cut hk) :=
  ⟨hs.1, Requester.cut_rel hk.requester hs.2.1, rfl, ExternalRequestV.cut_rel hk.request hs.2.2.2⟩

section Left
variable {R : Renaming} {T' : Program}

theorem Requester.cut_left {R : ValRen} {r : Requester T} {q : Requester T'} (hk : r.KeptBy K) (hs : Requester.Rel R r q) :
    Requester.Rel R (r.cut K hk) q := by
  cases hs with
  | machine n h => exact .machine n (WireVal.cut_left hk h)
  | reaction n => exact .reaction n

theorem ExternalRequestV.cut_left {R : ValRen} {r : ExternalRequestV T e} {q : ExternalRequestV T' e} (hk : r.KeptBy K)
    (hs : ExternalRequestV.Rel R r q) : ExternalRequestV.Rel R (r.cut hk) q := by
  cases hs with
  | mk _ _ _ _ h1 h2 h3 =>
    refine .mk _ _ _ _ ((Ty.rel0_push_left K.le hk.payload).2 h1) ?_ (Closure.cut_left hk.onResponse h3)
    cases h2 with
    | command => exact .command
    | query h2 => exact .query (Closure.cut_left (hk.ensures _ rfl) h2)

theorem Step.Pending.cut_left {p : Pending T e} {q : Pending T' e} (hk : p.KeptBy K) (hs : Pending.Rel R p q) : Pending.Rel R (p.cut hk) q :=
  ⟨hs.1, Requester.cut_left hk.requester hs.2.1, hs.2.2.1, ExternalRequestV.cut_left hk.request hs.2.2.2⟩

end Left

theorem Ty.rel0_push {t : Ty} (hw : t.within K.types.has = true) (hc : t.comparable T = true) (x : t.den0 T) :
    Ty.rel0 (T' := K.program) ValRen.refl t x (Ty.pushV K.le hw x) :=
  (Ty.rel0_push_right K.le hw).2 (Ty.rel0_refl t hc x)

theorem Step.Machines.cut_rel : {ms : List (MachineV T d e)} → (hk : ∀ m ∈ ms, m.KeptBy K) → (hc : ∀ m ∈ ms, m.key.comparable T = true ∧ m.state.comparable T = true) →
    (l : Machines ms) → Machines.Renaming ValRen.refl l (Machines.cut hk l)
  | _, _, _, .nil => .nil
  | _, hk, hc, .cons (m := ⟨_, _⟩) l rest =>
    .cons (forall2_map_right (R := Eq) _ (by
        rintro i _ rfl
        have ht := (hk _ List.mem_cons_self).tys
        exact ⟨Ty.rel0_push ht.1 (hc _ List.mem_cons_self).1 i.key, Ty.rel0_push ht.2 (hc _ List.mem_cons_self).2 i.state⟩) (forall2_refl_of fun _ _ => rfl))
      (Machines.cut_rel _ (fun m hm => hc m (List.mem_cons_of_mem _ hm)) rest)

theorem Step.Machines.cut_self {R : ValRen} : {ms : List (MachineV T d e)} → (hk : ∀ m ∈ ms, m.KeptBy K) → (l : Machines ms) →
    Machines.Rel R l l → Machines.Rel R (Machines.cut hk l) (Machines.cut hk l)
  | _, _, .nil, _ => trivial
  | _ :: _, hk, .cons l rest, h => by
    obtain ⟨h, hs⟩ : Instances.Rel R l l ∧ Machines.Rel R rest rest := h
    have hm := hk _ List.mem_cons_self
    have h' : Multi (Instance.Rel R) l.1 l.1 := h
    have : Multi (Instance.Rel R) (l.1.map (Instance.cut hm)) (l.1.map (Instance.cut hm)) := 
      Multi.map (r' := Instance.Rel R) (f := Instance.cut hm) (g := Instance.cut hm) (fun _ _ (h : Instance.Rel R _ _) =>
        ⟨(Ty.rel0_push_left K.le hm.tys.1).2 ((Ty.rel0_push_right K.le hm.tys.1).2 h.1),
          (Ty.rel0_push_left K.le hm.tys.2).2 ((Ty.rel0_push_right K.le hm.tys.2).2 h.2)⟩) h'
    exact ⟨this, Machines.cut_self _ rest hs⟩

theorem State.cut_rel (chk : Checked v) {s : State v} (hs : StateBelowCounter s) (hp : ∀ p ∈ s.pending, p.KeptBy K) :
    StateRen (b := v.toServiceBody) (b' := (v.cut h).toServiceBody) ⟨ValRen.refl, PartialBijection.refl⟩ s (s.cut h hp) :=
  .of ⟨Ty.rel0_push h.tys.decl.data chk.dataComparable s.data, Machines.cut_rel _ chk.machinesComparable s.machines,
    forall2_pmap _ fun p hm hk => Pending.cut_rel hk ((hs PartialBijection.refl fun _ _ => rfl).2.2 p hm),
    PartialBijection.point_of_eq rfl, fun _ => rfl, fun _ => rfl⟩

theorem ServiceV.cut_stepRel (he : v.Equivariant) (R : ValRen) : StepRel R v.toServiceBody (v.cut h).toServiceBody := by
  have hs := he.self R
  refine ⟨K.rel, Closure.cut_rel (h.funs _ root_apply) hs.apply, ?_, ?_, ⟨forall2_pmap _ fun m hm hk => MachineV.cut_rel hk (forall2_self hs.machines m hm),
    he.keys, fun _ hm => ?_⟩, forall2_pmap _ fun x hx hk => ⟨rfl, Closure.cut_rel hk (forall2_self hs.reactions x hx).react⟩,
    RuleV.cuts_rel _ hs.invariants, rfl, he.caller,
    (Ty.comparable_le K.le h.tys.decl.caller).trans he.caller⟩
  · exact (ServiceV.ownCommands_cut h).symm ▸ forall2_pmap _ fun x hx hk => CommandEntry.cut_rel hk (he.ownCommand R hx)
  · exact (ServiceV.ownQueries_cut h).symm ▸ forall2_pmap _ fun x hx hk => QueryEntry.cut_rel hk (he.ownQuery R hx)
  · obtain ⟨m, hm', _, rfl⟩ := ServiceV.machine_cut h hm; exact (Ty.comparable_le K.le (h.tys.decl.machines m hm').1).trans (he.keys m hm')

theorem Ty.cmp_push {t : Ty} (hw : t.within K.types.has = true) (hc : t.comparable T = true) (x y : t.den0 T) :
    Ty.cmp (T := K.program) t (Ty.pushV K.le hw x) (Ty.pushV K.le hw y) = Ty.cmp t x y :=
  (Ty.cmp_shift (T := T) (T' := K.program) (PartialBijection.mono_of_eq (R := PartialBijection.refl) fun h => h) t hc
    (Ty.rel0_push hw hc x) (Ty.rel0_push hw hc y)).symm

theorem MachineV.keysAt_cut {m : MachineV T d e} (hk : m.KeptBy K) (hs : MachineV.Rel ValRen.refl m m) (hd : d.comparable T = true)
    (hw : d.within K.types.has = true) (hc : m.key.comparable T = true) (data : d.den0 T) :
    Forall2 (Ty.rel0 ValRen.refl m.key) (m.keysAt data) ((m.cut hk).keysAt (Ty.pushV K.le hw data)) := by
  have hc' : m.key.comparable K.program = true := (Ty.comparable_le K.le hk.tys.1).trans hc
  have hr := MachineV.cut_rel hk hs
  exact Ty.sortBy_ren (PartialBijection.mono_of_eq (R := PartialBijection.refl) fun h => h) hc hc'
    (instanceKeys_rel (m := m.toMachineBody) (m' := (m.cut hk).toMachineBody) K.rel ((MachineV.rel_iff _).1 hr)
      (Ty.rel0_push hw hd data) hc hc')

/-- Keys that read as the listed ones read, in the cut program, as what the cut program lists. -/
theorem Ty.erls_push {t : Ty} (hw : t.within K.types.has = true) (hc : t.comparable T = true) : {is ks : List (t.den0 T)} → {ks' : List (t.den0 K.program)} →
    is.map (Ty.erl t) = ks.map (Ty.erl t) → Forall2 (Ty.rel0 ValRen.refl t) ks ks' →
    is.map (fun x => Ty.erl (T := K.program) t (Ty.pushV K.le hw x)) = ks'.map (Ty.erl t)
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp at h
  | [], [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => h.elim
  | x :: _, k :: _, k' :: _, h, ⟨hk, hks⟩ => by
    obtain ⟨h1, h2⟩ := List.cons.inj h
    have hc' : t.comparable K.program = true := (Ty.comparable_le K.le hw).trans hc
    have := Ty.cmp_shift (T := T) (T' := K.program) (PartialBijection.mono_of_eq (R := PartialBijection.refl) fun h => h) t hc
      (Ty.rel0_push hw hc x) hk
    refine List.cons_eq_cons.2 ⟨(Ty.erl_iff t hc' _ _).1 ((Ty.cmp_eq_iff hc' _ _).1 (this.symm.trans ?_)), Ty.erls_push hw hc h2 hks⟩
    exact (Ty.cmp_eq_iff hc x k).2 ((Ty.erl_iff t hc x k).2 h1)

theorem Step.keysOk_cut {data : d.den0 T} (hd : d.comparable T = true) (hw : d.within K.types.has = true) : {ms : List (MachineV T d e)} → (hk : ∀ m ∈ ms, m.KeptBy K) →
    (∀ m ∈ ms, MachineV.Rel ValRen.refl m m) → (l : Machines ms) →
    (∀ sm ∈ l.toSigma, sm.1.key.comparable T = true ∧ InstancesOk sm.1 sm.2.1 ∧
      sm.2.1.map (fun i => Ty.erl sm.1.key i.key) = (sm.1.keysAt data).map (Ty.erl sm.1.key)) →
    ∀ sm ∈ (Machines.cut hk l).toSigma, sm.1.key.comparable K.program = true ∧ InstancesOk sm.1 sm.2.1 ∧
      sm.2.1.map (fun i => Ty.erl sm.1.key i.key) = (sm.1.keysAt (Ty.pushV K.le hw data)).map (Ty.erl sm.1.key)
  | [], _, _, .nil, _, _, hm => nomatch hm
  | m :: _, hk, hs, .cons l rest, h, sm, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · obtain ⟨h1, h2, h3⟩ := h _ List.mem_cons_self
      have hkm := hk _ List.mem_cons_self
      refine ⟨(Ty.comparable_le K.le hkm.tys.1).trans h1,
        List.pairwise_map.2 (h2.imp fun h => (congrArg Ordering.isLE (Ty.cmp_push hkm.tys.1 h1 _ _)).trans h), ?_⟩
      have h3 : (l.1.map (·.key)).map (Ty.erl m.key) = _ := List.map_map.trans h3
      refine .trans ?_ (Ty.erls_push hkm.tys.1 h1 h3 (MachineV.keysAt_cut hkm (hs _ List.mem_cons_self) hd hw h1 data))
      rw [List.map_map]; exact List.map_map
    · exact Step.keysOk_cut hd hw (fun m hm => hk m (List.mem_cons_of_mem _ hm)) (fun m hm => hs m (List.mem_cons_of_mem _ hm)) rest
        (fun sm hm => h sm (List.mem_cons_of_mem _ hm)) sm hm

theorem PendingShape.pending_up {T : Signatures} {ds : List (String × ExternalHandle)} (sh : PendingShape T ds e) (id : Nat)
    (y : (Ty.tuple sh.fields).den0 T) : sh.pending id (Ty.up _ sh.fields_isStructureFree y) =
      ⟨id, sh.requester.requester y.1, sh.external, sh.toExternalKind.request y.2⟩ := by
  simp only [PendingShape.pending]; erw [Ty.down_up]

theorem PendingShape.Rel.pending_cut {ds : List (String × ExternalHandle)} {sh : PendingShape T ds e} {sh' : PendingShape K.program ds e}
    (hr : sh.Rel sh') {p : Pending T e} (hk : p.KeptBy K) {y : (Ty.tuple sh.fields).den0 T}
    (hp : p = ⟨p.id, sh.requester.requester y.1, sh.external, sh.toExternalKind.request y.2⟩) :
    ∃ y' : (Ty.tuple sh'.fields).den0 K.program, p.cut hk = ⟨p.id, sh'.requester.requester y'.1, sh'.external, sh'.toExternalKind.request y'.2⟩ := by
  obtain ⟨h1, h2, h3⟩ := hr
  obtain ⟨⟨k, x, o⟩, r⟩ := sh
  obtain ⟨⟨k', x', o'⟩, r'⟩ := sh'
  cases h2
  obtain ⟨i, q, x, req⟩ := p
  obtain ⟨-, rfl, rfl, rfl⟩ := Pending.mk.inj hp
  obtain ⟨kv, val, ev, env, u⟩ := y
  have hv := hk.request.payload
  have hf := hk.request.onResponse.within.1
  cases h3 with
  | mk h3 h4 =>
    cases h4 with
    | @mk Γ s s' h4 =>
      obtain ⟨⟨n, hn⟩, ht⟩ := s
      obtain ⟨⟨n', hn'⟩, ht'⟩ := s'
      cases h4
      have key : ∃ kv' : (Ty.tuple r'.fields).den0 K.program, (r.requester kv).cut K hk.requester = r'.requester kv' := by
        cases h1 with
        | machine => exact ⟨(Ty.pushV K.le hk.requester kv.1, ()), rfl⟩
        | reaction => exact ⟨(), rfl⟩
      obtain ⟨kv', hkv⟩ := key
      cases h3 with
      | command => exact ⟨(kv', Ty.pushV K.le hv val, ev, Ty.pushV K.le hf env, u), Pending.mk.injEq .. ▸ ⟨rfl, hkv, rfl, rfl⟩⟩
      | query h3 => cases h3 with
        | @mk Δ s s' h3 =>
          obtain ⟨⟨n, hn⟩, ht⟩ := s
          obtain ⟨⟨n', hn'⟩, ht'⟩ := s'
          cases h3
          exact ⟨(kv', Ty.pushV K.le hv val, Ty.pushV K.le (hk.request.ensures _ rfl).within.1 ev, Ty.pushV K.le hf env, u),
            Pending.mk.injEq .. ▸ ⟨rfl, hkv, rfl, rfl⟩⟩

theorem State.cut_kept (chk : Checked v) (he : v.Equivariant) {s : State v} (hs : Kept s) : Kept (s.cut h (hs.pending.keeps h)) where
  below := fun P hP => by
    obtain ⟨h1, h2, h3⟩ := hs.below P hP
    refine ⟨(Ty.rel0_push_left K.le h.tys.decl.data).2 ((Ty.rel0_push_right K.le h.tys.decl.data).2 h1), ?_, fun _ hp => ?_⟩
    · exact Machines.cut_self _ s.machines h2
    · obtain ⟨p, hp', rfl⟩ := List.mem_pmap.1 hp
      exact Pending.cut_left _ (Pending.cut_rel _ (h3 p hp'))
  keys := Step.keysOk_cut chk.dataComparable h.tys.decl.data (fun _ => h.machine) (forall2_self (he.self _).machines) s.machines hs.keys
  pending _ hp := by
    obtain ⟨p, hp', rfl⟩ := List.mem_pmap.1 hp
    obtain ⟨x, hx⟩ := hs.pending p hp'
    obtain ⟨sh, hsh, fx, e⟩ := pendingOf_mem (shapes v) p.id x
    obtain ⟨sh', hsh', hr⟩ := forall2_mem_left (shapes_cut h) sh hsh
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hsh'
    obtain ⟨y', hy⟩ := hr.pending_cut (hs.pending.keeps h p hp') (hx.symm.trans e)
    exact ⟨pendingInj _ j hj (Ty.up _ sh'.fields_isStructureFree y'), (pendingOf_inj _ _ j hj _).trans ((sh'.pending_up _ y').trans hy.symm)⟩
  held := (invariants_ren (ServiceV.cut_stepRel h he _) (State.cut_rel h chk hs.below _)).symm.trans hs.held

end Rel

end Tazuna.Ir
