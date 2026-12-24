import Tazuna.Semantics.StepReorder
import Tazuna.Semantics.ShiftOrder

namespace Tazuna.Ir

variable {T T' : Program}

theorem PartialBijection.rel_beq {W : PartialBijection} {a b c d : Nat} (h : W.rel a b) (h' : W.rel c d) : (a == c) = (b == d) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨fun e => by subst e; exact W.func h h', fun e => by subst e; exact W.inj h h'⟩

theorem from_succ {W : PartialBijection} {a b : Nat} (h : ∀ k, W.rel (a + k) (b + k)) : ∀ k, W.rel (a + 1 + k) (b + 1 + k) :=
  fun k => by rw [Nat.add_assoc, Nat.add_assoc]; exact h (1 + k)

theorem from_zero {W : PartialBijection} {a b : Nat} (h : ∀ k, W.rel (a + k) (b + k)) : W.rel a b := h 0

theorem ValRen.point_ms_iff {R : ValRen} {a a' b b' : Int} (ha : R.point .ms a a') (hb : R.point .ms b b') :
    (a = b ↔ a' = b') ∧ (a ≤ b ↔ a' ≤ b') ∧ (a < b ↔ a' < b') := by
  rw [ValRen.point_ms_eq ha, ValRen.point_ms_eq hb]; omega

theorem forall2_findSome? {α β γ δ : Type} {r : α → β → Prop} {q : γ → δ → Prop} {f : α → Option γ} {g : β → Option δ}
    (hfg : ∀ a b, r a b → Option.Rel q (f a) (g b)) : {xs : List α} → {ys : List β} → Forall2 r xs ys →
    Option.Rel q (xs.findSome? f) (ys.findSome? g)
  | [], [], _ => .none
  | a :: _, b :: _, ⟨hab, h⟩ => by
    have hr := hfg a b hab
    simp only [List.findSome?_cons]
    revert hr
    generalize f a = x
    generalize g b = y
    intro hr
    cases hr with
    | none => exact forall2_findSome? hfg h
    | some hr => exact .some hr
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem forall2_attach {α β : Type} {r : α → β → Prop} {xs : List α} {ys : List β} (h : Forall2 r xs ys) :
    Forall2 (fun a b => r a.1 b.1) xs.attach ys.attach :=
  forall2_map_iff.1 (by simpa using h)

theorem optionRel_get {α β : Type} {r : α → β → Prop} : {a : Option α} → {b : Option β} → Option.Rel r a b →
    (ha : a.isSome) → (hb : b.isSome) → r (a.get ha) (b.get hb)
  | _, _, .some h, _, _ => h

theorem forall2_of_map_eq {α γ : Type} {f : α → γ} : {xs ys : List α} → xs.map f = ys.map f →
    Forall2 (fun a b => f a = f b) xs ys
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact ⟨h.1, forall2_of_map_eq h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem forall2_flatMap2 {α β γ δ : Type} {r : α → β → Prop} {r' : γ → δ → Prop} {f : α → List γ} {g : β → List δ}
    (hfg : ∀ a b, r a b → Forall2 r' (f a) (g b)) : {xs : List α} → {ys : List β} → Forall2 r xs ys →
    Forall2 r' (xs.flatMap f) (ys.flatMap g)
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => by
    simp only [List.flatMap_cons]; exact forall2_append (hfg _ _ h) (forall2_flatMap2 hfg hs)

theorem Ty.sortBy_ren {R : ValRen} (hmo : R.Mono) {t : Ty} (hc : t.comparable T = true) (hc' : t.comparable T' = true)
    {xs : List (t.den0 T)} {ys : List (t.den0 T')} (h : Multi (Ty.rel0 R t) xs ys) :
    Forall2 (Ty.rel0 R t) (Ty.sortBy t xs) (Ty.sortBy t ys) := by
  obtain ⟨zs, hz, hp⟩ := h
  have h1 : Forall2 (Ty.rel0 R t) (Ty.sortBy t xs) (Ty.sortBy t zs) :=
    forall2_mergeSort hz fun a b a' b' ha hb => by
      show (ErlangTerm.cmp _ _).isLE = (ErlangTerm.cmp _ _).isLE
      rw [Ty.cmp_shift hmo t hc ha hb]
  have hsort : ∀ l : List (t.den0 T'), (Ty.sortBy t l).map (Ty.erl t) = ErlangTerm.sort (l.map (Ty.erl t)) := fun l => by
    unfold Ty.sortBy ErlangTerm.sort
    exact List.map_mergeSort (fun _ _ _ _ => rfl)
  have h2 : (Ty.sortBy t zs).map (Ty.erl t) = (Ty.sortBy t ys).map (Ty.erl t) := by
    rw [hsort, hsort]; exact (ErlangTerm.sort_eq_iff _ _).2 (hp.map _)
  exact forall2_imp (fun _ _ ⟨_, h, e⟩ => Ty.rel0_deq_right hc' h ((Ty.erl_iff t hc' _ _).2 e))
    (forall2_comp h1 (forall2_of_map_eq h2))

theorem MachineBody.Rel.bound {R : ValRen} {d e : Ty} {μ : MachineTys} {m : MachineBody T d e μ} {m' : MachineBody T' d e μ}
    (h : m.Rel R m') : MachineV.bound ⟨μ, m⟩ = MachineV.bound ⟨μ, m'⟩ := by
  have ht := h.timers
  unfold MachineV.bound
  dsimp only
  revert ht
  generalize m.timers = t
  generalize m'.timers = t'
  intro ht
  cases ht with
  | none => rfl
  | some h => cases h with
    | mk _ hl => cases hl <;> rfl

namespace Step

section Machine
variable {d e : Ty} {R : ValRen}

abbrev Instances.Renaming (R : ValRen) {μ : MachineTys} {m : MachineBody T d e μ} {m' : MachineBody T' d e μ} :
    List (Instance ⟨μ, m⟩) → List (Instance ⟨μ, m'⟩) → Prop :=
  Forall2 (Instance.Rel R)

/-- Machine for machine, of the same types. -/
inductive Machines.Renaming (R : ValRen) : {ms : List (MachineV T d e)} → {ms' : List (MachineV T' d e)} → Machines ms →
    Machines ms' → Prop
  | nil : Machines.Renaming R .nil .nil
  | cons {μ : MachineTys} {m : MachineBody T d e μ} {m' : MachineBody T' d e μ} {ms : List (MachineV T d e)}
      {ms' : List (MachineV T' d e)} {l : Instances (⟨μ, m⟩ : MachineV T d e)} {l' : Instances (⟨μ, m'⟩ : MachineV T' d e)}
      {rest : Machines ms} {rest' : Machines ms'} : Instances.Renaming R l.1 l'.1 → Machines.Renaming R rest rest' →
      Machines.Renaming R (.cons l rest) (.cons l' rest')

theorem Machines.renaming_cons {m : MachineV T d e} {ms : List (MachineV T d e)} {l l' : Instances m} {rest rest' : Machines ms} :
    Machines.Renaming R (.cons l rest) (.cons l' rest') ↔ Instances.Renaming R l.1 l'.1 ∧ Machines.Renaming R rest rest' :=
  ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun ⟨h, hs⟩ => .cons h hs⟩

theorem machineStep_ren (hT : Program.Rel T T') (hmo : R.Mono) {μ : MachineTys} {m : MachineBody T d e μ}
    {m' : MachineBody T' d e μ} (hm : m.Rel R m') (hc : μ.key.comparable T = true) (hc' : μ.key.comparable T' = true)
    {data : d.den0 T} {data' : d.den0 T'} (hdata : Ty.rel0 R d data data') {now now' : Int}
    (hnow : R.point .ms now now') {ev : e.den0 T} {ev' : e.den0 T'} (hev : Ty.rel0 R e ev ev')
    {insts : Instances (⟨μ, m⟩ : MachineV T d e)} {insts' : Instances (⟨μ, m'⟩ : MachineV T' d e)}
    (hl : Instances.Renaming R insts.1 insts'.1) :
    Instances.Renaming R (machineStep data now ev ⟨μ, m⟩ insts).1.1 (machineStep data' now' ev' ⟨μ, m'⟩ insts').1.1 ∧
      Forall2 (Started.Rel R) (machineStep data now ev ⟨μ, m⟩ insts).2 (machineStep data' now' ev' ⟨μ, m'⟩ insts').2 := by
  have hd := instanceKeys_rel hT hm hdata hc hc'
  simp only [Ty.deq0, ← Ty.eqWith_eq] at hd
  have hr := forall2_map2 (r' := Reacted.Rel R) (fun _ _ hk => reactKey_of_find hT hm hdata hnow hev hk
    (forall2_find? (fun _ _ hab => Ty.rel0_deq μ.key hc hc' hk hab.1) hl)) (Ty.sortBy_ren hmo hc hc' hd)
  exact ⟨forall2_map2 (fun _ _ h => h.1) hr, forall2_flatMap2 (fun _ _ h => h.2) hr⟩

/-- Machines that relate one by one, their keys comparable in both programs. -/
structure MachinesRel (R : ValRen) (ms : List (MachineV T d e)) (ms' : List (MachineV T' d e)) : Prop where
  rel : Forall2 (MachineV.Rel R) ms ms'
  keys : ∀ m ∈ ms, m.key.comparable T = true
  keys' : ∀ m ∈ ms', m.key.comparable T' = true

theorem MachinesRel.cons {μ : MachineTys} {m : MachineBody T d e μ} {m' : MachineBody T' d e μ} {ms : List (MachineV T d e)}
    {ms' : List (MachineV T' d e)} (h : MachinesRel R (⟨μ, m⟩ :: ms) (⟨μ, m'⟩ :: ms')) :
    m.Rel R m' ∧ μ.key.comparable T = true ∧ μ.key.comparable T' = true ∧ MachinesRel R ms ms' :=
  ⟨(MachineV.rel_iff R).1 h.rel.1, h.keys _ List.mem_cons_self, h.keys' _ List.mem_cons_self, h.rel.2,
    fun m hm => h.keys m (List.mem_cons_of_mem _ hm), fun m hm => h.keys' m (List.mem_cons_of_mem _ hm)⟩

theorem Machines.Renaming.all_eq {ms : List (MachineV T d e)} {ms' : List (MachineV T' d e)} (hms : MachinesRel R ms ms')
    {l : Machines ms} {l' : Machines ms'} (h : Machines.Renaming R l l') {f : (m : MachineV T d e) × Instances m → Bool}
    {g : (m : MachineV T' d e) × Instances m → Bool}
    (hfg : ∀ {μ : MachineTys} {m : MachineBody T d e μ} {m' : MachineBody T' d e μ}, m.Rel R m' → ∀ {l l'},
      Instances.Renaming R l.1 l'.1 → f ⟨⟨μ, m⟩, l⟩ = g ⟨⟨μ, m'⟩, l'⟩) : l.toSigma.all f = l'.toSigma.all g := by
  induction h with
  | nil => rfl
  | cons hl _ ih =>
    obtain ⟨hm, -, -, hms⟩ := hms.cons
    simp only [PerMachine.toSigma_cons, List.all_cons]
    rw [ih hms, hfg hm hl]

theorem reactMachines_ren (hT : Program.Rel T T') (hmo : R.Mono) {data : d.den0 T} {data' : d.den0 T'}
    (hdata : Ty.rel0 R d data data') {now now' : Int} (hnow : R.point .ms now now') {ev : e.den0 T} {ev' : e.den0 T'}
    (hev : Ty.rel0 R e ev ev') {ms : List (MachineV T d e)} {ms' : List (MachineV T' d e)} (hms : MachinesRel R ms ms')
    {l : Machines ms} {l' : Machines ms'} (h : Machines.Renaming R l l') :
    Machines.Renaming R (reactMachines data now ev l).1 (reactMachines data' now' ev' l').1 ∧
      Forall2 (Started.Rel R) (reactMachines data now ev l).2 (reactMachines data' now' ev' l').2 := by
  induction h with
  | nil => exact ⟨.nil, trivial⟩
  | cons hx _ ih =>
    obtain ⟨hm, hc, hc', hms⟩ := hms.cons
    have h1 := machineStep_ren hT hmo hm hc hc' hdata hnow hev hx
    have h2 := ih hms
    simp only [reactMachines]
    exact ⟨.cons h1.1 h2.1, forall2_append h1.2 h2.2⟩

end Machine

variable {τ : ServiceTys} {b : ServiceBody T (SubscriptionV T String) Nat τ} {b' : ServiceBody T' (SubscriptionV T' String) Nat τ}
  {ds : List (String × ExternalHandle)} {R : Ir.Renaming} {out : List Nat}


/-- What every step reads of a service relates to the other's. A command, a query and a subscription are read only by the
input that names them (`Input.Rel`), so either service may lack those of the other. -/
structure _root_.Tazuna.Ir.StepRel (R : ValRen) (b : ServiceBody T (SubscriptionV T String) Nat τ)
    (b' : ServiceBody T' (SubscriptionV T' String) Nat τ) : Prop where
  program : Program.Rel T T'
  apply : Fun.Rel R b.apply b'.apply
  ownCommands : Forall2 (CommandEntry.Rel R) (ServiceOf.ownCommands ⟨τ, b⟩) (ServiceOf.ownCommands ⟨τ, b'⟩)
  ownQueries : Forall2 (QueryEntry.Rel R) (ServiceOf.ownQueries ⟨τ, b⟩) (ServiceOf.ownQueries ⟨τ, b'⟩)
  machines : MachinesRel R b.machines b'.machines
  reactions : Forall2 (ReactionV.Rel R) b.reactions b'.reactions
  invariants : Forall2 (RuleV.Rel R) b.invariants b'.invariants
  cascadeLimit : b.cascadeLimit = b'.cascadeLimit
  caller : τ.caller.comparable T = true
  caller' : τ.caller.comparable T' = true

theorem _root_.Tazuna.Ir.ServiceV.Equivariant.stepRel {v : ServiceV T} (hv : v.Equivariant) (R : ValRen) :
    StepRel R v.toServiceBody v.toServiceBody :=
  have h := hv.self R
  ⟨.refl T, h.apply, DeclaredV.rel_ownCommands R h.declarations, DeclaredV.rel_ownQueries R h.declarations,
    ⟨h.machines, hv.keys, hv.keys⟩, h.reactions, h.invariants, rfl, hv.caller, hv.caller⟩

/-- The requests relate in order, but for the first list's of the ids `out`, which the second lacks. All of them are below `n`. -/
def PendingBut (R : Renaming) (out : List Nat) (n : Nat) {e : Ty} (ps : List (Pending T e)) (ps' : List (Pending T' e)) : Prop :=
  Forall2 (Pending.Rel R) (ps.filter (!out.contains ·.id)) ps' ∧ ∀ i ∈ out, i < n

theorem PendingBut.append {e : Ty} {n n' : Nat} {ps : List (Pending T e)} {ps' : List (Pending T' e)}
    (h : PendingBut R out n ps ps') {snd : Requester T} {snd' : Requester T'} {x x' : String} {r : ExternalRequestV T e}
    {r' : ExternalRequestV T' e} (hr : Pending.Rel R ⟨n, snd, x, r⟩ ⟨n', snd', x', r'⟩) :
    PendingBut R out (n + 1) (ps ++ [⟨n, snd, x, r⟩]) (ps' ++ [⟨n', snd', x', r'⟩]) := by
  have hn : n ∉ out := fun hm => Nat.lt_irrefl _ (h.2 _ hm)
  refine ⟨?_, fun i hi => Nat.lt_succ_of_lt (h.2 i hi)⟩
  rw [List.filter_append]
  rw [List.filter_cons_of_pos (by simpa using hn)]
  exact forall2_append h.1 ⟨hr, trivial⟩

theorem PendingBut.find {e : Ty} {n to to' : Nat} {ps : List (Pending T e)} {ps' : List (Pending T' e)}
    (h : PendingBut R out n ps ps') (hto : R.wire.rel to to') (ho : to ∉ out) :
    Option.Rel (Pending.Rel R) (ps.find? (·.id == to)) (ps'.find? (·.id == to')) := by
  have := forall2_find? (p := (·.id == to)) (q := (·.id == to')) (fun _ _ h => PartialBijection.rel_beq h.1 hto) h.1
  rw [List.find?_filter] at this
  refine (congrArg (Option.Rel _ · _) (congrArg (List.find? · ps) (funext fun p => ?_))).mp this
  by_cases hp : p.id = to
  · simp [hp, ho]
  · simp [hp]

theorem PendingBut.filter {e : Ty} {n to to' : Nat} {ps : List (Pending T e)} {ps' : List (Pending T' e)}
    (h : PendingBut R out n ps ps') (hto : R.wire.rel to to') :
    PendingBut R out n (ps.filter (·.id != to)) (ps'.filter (·.id != to')) := by
  refine ⟨?_, h.2⟩
  rw [List.filter_filter, List.filter_congr fun _ _ => Bool.and_comm .., ← List.filter_filter]
  exact forall2_filter (fun _ _ h => by simp only [bne, PartialBijection.rel_beq h.1 hto]) h.1

/-- The states relate, but for the first one's requests of the ids `out`, which the second lacks. -/
structure StateBut (R : Renaming) (out : List Nat) (s : State ⟨⟨τ, b⟩, ds⟩) (s' : State ⟨⟨τ, b'⟩, ds⟩) : Prop where
  data : Ty.rel0 R.ctr τ.data s.data s'.data
  machines : Machines.Renaming R.ctr s.machines s'.machines
  requests : PendingBut R out s.nextId s.pending s'.pending
  now : R.ctr.point .ms s.now s'.now
  fresh : ∀ k, R.ctr.rel (s.fresh + k) (s'.fresh + k)
  nextId : ∀ k, R.wire.rel (s.nextId + k) (s'.nextId + k)

abbrev StateRen (R : Renaming) : State ⟨⟨τ, b⟩, ds⟩ → State ⟨⟨τ, b'⟩, ds⟩ → Prop := StateBut R []

theorem StateRen.of {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (h : Ty.rel0 R.ctr τ.data s.data s'.data ∧
    Machines.Renaming R.ctr s.machines s'.machines ∧ Forall2 (Pending.Rel R) s.pending s'.pending ∧
    R.ctr.point .ms s.now s'.now ∧ (∀ k, R.ctr.rel (s.fresh + k) (s'.fresh + k)) ∧
    ∀ k, R.wire.rel (s.nextId + k) (s'.nextId + k)) : StateRen R s s' :=
  ⟨h.1, h.2.1, ⟨(List.filter_eq_self.2 fun _ _ => rfl : s.pending.filter (!([] : List Nat).contains ·.id) = s.pending).symm ▸ h.2.2.1, nofun⟩, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem StateBut.pending {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (h : StateRen R s s') :
    Forall2 (Pending.Rel R) s.pending s'.pending :=
  (List.filter_eq_self.2 fun _ _ => rfl : s.pending.filter (!([] : List Nat).contains ·.id) = s.pending) ▸ h.requests.1

structure AccBut (R : Renaming) (out : List Nat) (a : Acc ⟨⟨τ, b⟩, ds⟩) (a' : Acc ⟨⟨τ, b'⟩, ds⟩) : Prop where
  state : StateBut R out a.state a'.state
  events : Forall2 (Ty.rel0 R.ctr τ.event) a.events a'.events
  out : Forall2 (OutLine.Rel R) a.out a'.out
  own : Forall2 (fun x y => OwnRequestV.Rel R.ctr x.1 y.1) a.own a'.own

def ExBut (R : Renaming) (out : List Nat) : Except Fault (Acc ⟨⟨τ, b⟩, ds⟩) → Except Fault (Acc ⟨⟨τ, b'⟩, ds⟩) → Prop
  | .error f, .error f' => f = f'
  | .ok a, .ok a' => AccBut R out a a'
  | _, _ => False

theorem AccBut.ofState {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (h : StateBut R out s s') :
    AccBut R out ({ state := s } : Acc ⟨⟨τ, b⟩, ds⟩) ({ state := s' } : Acc ⟨⟨τ, b'⟩, ds⟩) :=
  ⟨h, trivial, trivial, trivial⟩

variable (hv : StepRel R.ctr b b') (hmo : R.ctr.Mono)

section
include hv hmo

theorem react_ren {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s') {ev : τ.event.den0 T} {ev' : τ.event.den0 T'}
    (hev : Ty.rel0 R.ctr τ.event ev ev') :
    StateBut R out (react s ev).1 (react s' ev').1 ∧
      Forall2 (Started.Rel R.ctr) (react s ev).2 (react s' ev').2 := by
  obtain ⟨hdata, hmach, hpend, hnow, hf, hn⟩ := hs
  have hdata' : Ty.rel0 R.ctr τ.data (b.apply.fn (.inl (s.data, s.now, ()), ev, ()))
      (b'.apply.fn (.inl (s'.data, s'.now, ()), ev', ())) :=
    hv.apply.app hv.program _ _ ⟨Ty.relWith_prelude.2 ⟨hdata, Ty.relWith_point.2 hnow, trivial⟩, hev, trivial⟩
  have hm := reactMachines_ren hv.program hmo hdata' hnow hev hv.machines hmach
  refine ⟨⟨hdata', hm.1, hpend, hnow, hf, hn⟩, forall2_append hm.2 (forall2_flatMap2 (fun x y h => ?_) hv.reactions)⟩
  have h2 := Ty.relWith_list.1 (RequestFun.apply_rel hv.program h.react
    (xs := (.inl (b.apply.fn (.inl (s.data, s.now, ()), ev, ()), s.now, ()), ev, ()))
    (ys := (.inl (b'.apply.fn (.inl (s'.data, s'.now, ()), ev', ()), s'.now, ()), ev', ()))
    (Ty.relWith_tuple.2 ⟨Ty.relWith_prelude.2 ⟨hdata', Ty.relWith_point.2 hnow, trivial⟩, hev, trivial⟩))
  exact forall2_map2 (fun _ _ hr => ⟨h.name ▸ .reaction x.name, Ty.relWith_dsl.1 hr⟩) h2

omit hv hmo in
theorem start_ren : {reqs : List (Requester T × RequestV T τ.event)} → {reqs' : List (Requester T' × RequestV T' τ.event)} →
    Forall2 (Started.Rel R.ctr) reqs reqs' → (hok : ∀ x ∈ reqs, ReqOk ⟨⟨τ, b⟩, ds⟩ x.2) → (hok' : ∀ x ∈ reqs', ReqOk ⟨⟨τ, b'⟩, ds⟩ x.2) →
    {a : Acc ⟨⟨τ, b⟩, ds⟩} → {a' : Acc ⟨⟨τ, b'⟩, ds⟩} → AccBut R out a a' → AccBut R out (start a reqs hok) (start a' reqs' hok')
  | [], [], _, _, _, _, _, ha => ha
  | (snd, req) :: reqs, (snd', req') :: reqs', ⟨⟨hs, he⟩, h⟩, hok, hok', a, a', ha => by
    cases he with
    | @external r r' hrr =>
      have hx : (r.ownerIn ds).get (hok _ List.mem_cons_self) = (r'.ownerIn ds).get (hok' _ List.mem_cons_self) := by
        cases hrr
        rfl
      obtain ⟨⟨hdata, hmach, hpend, hnow, hf, hn⟩, hev, hout, hown⟩ := ha
      have hline : OutLine.Rel R ⟨a.state.nextId, (r.ownerIn ds).get (hok _ List.mem_cons_self), r.name,
          ⟨r.payload, r.value⟩⟩ ⟨a'.state.nextId, (r'.ownerIn ds).get (hok' _ List.mem_cons_self), r'.name,
          ⟨r'.payload, r'.value⟩⟩ := by
        cases hrr with
        | mk _ _ _ _ hv _ _ => exact ⟨from_zero hn, hx, rfl, .mk hv⟩
      exact start_ren h _ _ ⟨⟨hdata, hmach, hpend.append (snd := snd) (x := (r.ownerIn ds).get (hok _ List.mem_cons_self))
        ⟨from_zero hn, hs, hx, hrr⟩, hnow, hf, from_succ hn⟩, hev, forall2_append hout ⟨hline, trivial⟩, hown⟩
    | own ho =>
      obtain ⟨hst, hev, hout, hown⟩ := ha
      exact start_ren h _ _ ⟨hst, hev, hout, forall2_append hown ⟨ho, trivial⟩⟩
  | [], _ :: _, h, _, _, _, _, _ | _ :: _, [], h, _, _, _, _, _ => h.elim

variable [Runnable ⟨⟨τ, b⟩, ds⟩] [Runnable ⟨⟨τ, b'⟩, ds⟩]

theorem applyEvents_ren : {evs : List (τ.event.den0 T)} → {evs' : List (τ.event.den0 T')} →
    Forall2 (Ty.rel0 R.ctr τ.event) evs evs' → {a : Acc ⟨⟨τ, b⟩, ds⟩} → {a' : Acc ⟨⟨τ, b'⟩, ds⟩} → AccBut R out a a' →
    AccBut R out (applyEvents a evs) (applyEvents a' evs')
  | [], [], _, _, _, ha => ha
  | ev :: evs, ev' :: evs', ⟨hev, h⟩, a, a', ha => by
    rw [applyEvents_cons, applyEvents_cons]
    have hr := react_ren hv hmo ha.1 hev
    obtain ⟨_, hevs, hout, hown⟩ := ha
    exact applyEvents_ren h (start_ren hr.2 _ _ (a := (a.applied ev).1) (a' := (a'.applied ev').1)
      ⟨hr.1, forall2_append hevs ⟨hev, trivial⟩, hout, hown⟩)
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => h.elim

end

def RanBut (R : Renaming) (out : List Nat) {j j' : Ty} : Except Fault (Ran ⟨⟨τ, b⟩, ds⟩ j) → Except Fault (Ran ⟨⟨τ, b'⟩, ds⟩ j') → Prop
  | .error f, .error f' => f = f'
  | .ok (.rejected a x), .ok (.rejected a' x') => AccBut R out a a' ∧ WireVal.Rel R.ctr ⟨j, x⟩ ⟨j', x'⟩
  | .ok (.accepted a), .ok (.accepted a') => AccBut R out a a'
  | _, _ => False

theorem afterCtx_rel {Q : ValRen} {d i : Ty} {s : Side} {cx : (s.commandContext d i).den0 T} {cx' : (s.commandContext d i).den0 T'}
    {x : d.den0 T} {x' : d.den0 T'} (hcx : Ty.rel0 Q (s.commandContext d i) cx cx') (hx : Ty.rel0 Q d x x') :
    Ty.rel0 Q (s.after d i) (afterCtx cx x) (afterCtx cx' x') := by
  cases s <;> exact Ty.relWith_prelude.2 ⟨hcx, hx, trivial⟩

section Contexts
variable {a : Acc ⟨⟨τ, b⟩, ds⟩} {a' : Acc ⟨⟨τ, b'⟩, ds⟩} (ha : AccBut R out a a') {i : Ty} {x : i.den0 T}
    {x' : i.den0 T'} (hi : Ty.rel0 R.ctr i x x')
include ha hi

theorem ctx_ren {c : τ.caller.den0 T} {c' : τ.caller.den0 T'} (hc : Ty.rel0 R.ctr τ.caller c c') :
    Ty.rel0 R.ctr (Ty.commandContext τ.data τ.caller i) (ctx a.state a.state.data c x) (ctx a'.state a'.state.data c' x') :=
  Ty.relWith_prelude.2 ⟨ha.state.data, hc, hi, Ty.relWith_point.2 ha.state.now, Ty.relWith_dsl.2 (from_zero ha.state.fresh), trivial⟩

theorem ownCtx_ren :
    Ty.rel0 R.ctr (Ty.ownCommandContext τ.data i) (ownCtx a.state a.state.data x) (ownCtx a'.state a'.state.data x') :=
  Ty.relWith_prelude.2 ⟨ha.state.data, hi, Ty.relWith_point.2 ha.state.now, Ty.relWith_dsl.2 (from_zero ha.state.fresh), trivial⟩

end Contexts

section Run
variable [Runnable ⟨⟨τ, b⟩, ds⟩] [Runnable ⟨⟨τ, b'⟩, ds⟩]
include hv hmo

theorem execCommand_ren {a : Acc ⟨⟨τ, b⟩, ds⟩} {a' : Acc ⟨⟨τ, b'⟩, ds⟩} (ha : AccBut R out a a') {side : Side}
    {x : CommandEntry T τ.data τ.event side} {y : CommandEntry T' τ.data τ.event side} (hxy : x.Rel R.ctr y)
    {cx : (side.commandContext τ.data x.payload).den0 T} {cx' : (side.commandContext τ.data y.payload).den0 T'}
    (hcx : WireVal.Rel R.ctr ⟨_, cx⟩ ⟨_, cx'⟩) : RanBut R out (execCommand a x cx) (execCommand a' y cx') := by
  cases hxy with
  | @mk handle payload rejection callers callers' validates validates' decide decide' ens ens' _ _ _ _ hdec hens =>
  replace hcx := WireVal.rel_iff.1 hcx
  unfold execCommand
  dsimp only
  have hd := hdec.app hv.program (cx, ()) (cx', ()) ⟨hcx, trivial⟩
  revert hd
  generalize decide.fn (cx, ()) = dc
  generalize decide'.fn (cx', ()) = dc'
  intro hd
  obtain ⟨⟨hdata, hmach, hpend, hnow, hf, hn⟩, hevs0, hout, hown⟩ := ha
  have ha1 : AccBut R out { a with state := { a.state with fresh := a.state.fresh + 1 } }
      { a' with state := { a'.state with fresh := a'.state.fresh + 1 } } :=
    ⟨⟨hdata, hmach, hpend, hnow, from_succ hf, hn⟩, hevs0, hout, hown⟩
  match dc, dc', Ty.relWith_prelude.1 hd with
  | .inl (evs, ()), .inl (evs', ()), ⟨hevs, _⟩ =>
    dsimp only
    have hb := applyEvents_ren hv hmo (Ty.relWith_list.1 hevs) ha1
    revert hb
    generalize applyEvents (T := T) (v := ⟨⟨τ, b⟩, ds⟩) _ evs = c
    generalize applyEvents (T := T') (v := ⟨⟨τ, b'⟩, ds⟩) _ evs' = c'
    intro hb
    show RanBut R out (match broken _ with | _ :: _ => _ | [] => _) (match broken _ with | _ :: _ => _ | [] => _)
    rw [broken_rulesAt_rel hv.program hens (x := afterCtx cx c.state.data) (x' := afterCtx cx' c'.state.data)
      (afterCtx_rel hcx hb.state.data)]
    cases broken (rulesAt ens' (afterCtx cx' c'.state.data)) with
    | cons n ns => rfl
    | nil => exact hb
  | .inr (.inl (j, ())), .inr (.inl (j', ())), ⟨hj, _⟩ => exact ⟨ha1, .mk hj⟩

theorem runCommand_ren {a : Acc ⟨⟨τ, b⟩, ds⟩} {a' : Acc ⟨⟨τ, b'⟩, ds⟩} (ha : AccBut R out a a') {x : OwnCommandV T τ.data τ.event}
    {y : OwnCommandV T' τ.data τ.event} (hxy : x.Rel R.ctr y) {p j : Ty} (hp : p = x.payload) (hj : j = x.rejection)
    (hp' : p = y.payload) (hj' : j = y.rejection) {i : p.den0 T} {i' : p.den0 T'} (hi : Ty.rel0 R.ctr p i i')
    {f : Fun T (Ty.fn [Ty.result Ty.nil j] (.list τ.event))} {f' : Fun T' (Ty.fn [Ty.result Ty.nil j] (.list τ.event))}
    (hf : Fun.Rel R.ctr f f') :
    ExBut R out (runCommand a x (cast (congrArg (Ty.den0 T) hp) i) (hj ▸ f))
      (runCommand a' y (cast (congrArg (Ty.den0 T') hp') i') (hj' ▸ f')) := by
  have hrel := hxy
  subst hp hj
  cases hxy with
  | @mk h p j c c' vs vs' dec dec' ens ens' r r' _ hacc _ _ =>
  have he := execCommand_ren hv hmo ha hrel (.mk (ownCtx_ren ha hi))
  unfold runCommand rulesBroken
  dsimp only [cast_eq]
  rw [broken_rulesAt_rel hv.program hacc hi]
  split
  · rfl
  · revert he
    generalize execCommand (side := .own) a ⟨h, p, j, c, vs, dec, ens, r⟩ (ownCtx a.state a.state.data i) = y
    generalize execCommand (side := .own) a' ⟨h, p, j, c', vs', dec', ens', r'⟩ (ownCtx a'.state a'.state.data i') = y'
    intro he
    match y, y', he with
    | .error _, .error _, h => exact h
    | .ok (.accepted c), .ok (.accepted c'), hb =>
      exact applyEvents_ren hv hmo (Ty.relWith_list.1 (hf.app hv.program (okNil, ()) (okNil, ()) ⟨okNil_rel, trivial⟩)) hb
    | .ok (.rejected c j), .ok (.rejected c' j'), ⟨hb, hj⟩ =>
      exact applyEvents_ren hv hmo (Ty.relWith_list.1 (hf.app hv.program (.inr (.inl (j, ())), ()) (.inr (.inl (j', ())), ())
        ⟨Ty.relWith_prelude.2 ⟨WireVal.rel_iff.1 hj, trivial⟩, trivial⟩)) hb

theorem runQuery_ren {a : Acc ⟨⟨τ, b⟩, ds⟩} {a' : Acc ⟨⟨τ, b'⟩, ds⟩} (ha : AccBut R out a a') {x : OwnQueryV T τ.data} {y : OwnQueryV T' τ.data}
    (hxy : x.Rel R.ctr y) {p o : Ty} (hp : p = x.payload) (ho : o = x.result) (hp' : p = y.payload) (ho' : o = y.result)
    {i : p.den0 T} {i' : p.den0 T'} (hi : Ty.rel0 R.ctr p i i') {f : Fun T (Ty.fn [o] (.list τ.event))}
    {f' : Fun T' (Ty.fn [o] (.list τ.event))} (hf : Fun.Rel R.ctr f f') :
    ExBut R out (runQuery a x (cast (congrArg (Ty.den0 T) hp) i) (ho ▸ f))
      (runQuery a' y (cast (congrArg (Ty.den0 T') hp') i') (ho' ▸ f')) := by
  subst hp ho
  cases hxy with
  | mk _ hacc hres =>
  unfold runQuery rulesBroken
  dsimp only [cast_eq]
  rw [broken_rulesAt_rel hv.program hacc hi]
  split
  · rfl
  · exact applyEvents_ren hv hmo (Ty.relWith_list.1 (hf.app hv.program _ _
      ⟨hres.app hv.program (ownQueryContext a.state a.state.data i, ()) (ownQueryContext a'.state a'.state.data i', ())
        ⟨Ty.relWith_prelude.2 ⟨ha.state.data, hi, Ty.relWith_point.2 ha.state.now, trivial⟩, trivial⟩, trivial⟩)) ha

omit [Runnable ⟨⟨τ, b⟩, ds⟩] [Runnable ⟨⟨τ, b'⟩, ds⟩] hmo in
theorem ownCommand_ren (n : HandleName) (i j : Ty) : Option.Rel (fun x y => CommandEntry.Rel R.ctr x.1 y.1)
    (ownCommand (v := ⟨⟨τ, b⟩, ds⟩) n i j) (ownCommand (v := ⟨⟨τ, b'⟩, ds⟩) n i j) := by
  refine forall2_findSome? (fun ⟨x, hx⟩ ⟨y, hy⟩ h => ?_) (forall2_attach hv.ownCommands)
  have hrel := h
  cases h
  dsimp only
  split
  · split
    · exact .some hrel
    · exact .none
  · exact .none

omit [Runnable ⟨⟨τ, b⟩, ds⟩] [Runnable ⟨⟨τ, b'⟩, ds⟩] hmo in
theorem ownQuery_ren (n : HandleName) (i o : Ty) : Option.Rel (fun x y => QueryEntry.Rel R.ctr x.1 y.1)
    (ownQuery (v := ⟨⟨τ, b⟩, ds⟩) n i o) (ownQuery (v := ⟨⟨τ, b'⟩, ds⟩) n i o) := by
  refine forall2_findSome? (fun ⟨x, hx⟩ ⟨y, hy⟩ h => ?_) (forall2_attach hv.ownQueries)
  have hrel := h
  cases h
  dsimp only
  split
  · split
    · exact .some hrel
    · exact .none
  · exact .none

theorem runOwn_ren {a : Acc ⟨⟨τ, b⟩, ds⟩} {a' : Acc ⟨⟨τ, b'⟩, ds⟩} (ha : AccBut R out a a') {req : OwnSend ⟨⟨τ, b⟩, ds⟩}
    {req' : OwnSend ⟨⟨τ, b'⟩, ds⟩}
    (he : OwnRequestV.Rel R.ctr req.1 req'.1) : ExBut R out (runOwn a req) (runOwn a' req') := by
  obtain ⟨req, h⟩ := req
  obtain ⟨req', h'⟩ := req'
  cases he with
  | command name i j hval hf =>
    have hr := optionRel_get (ownCommand_ren hv name i j) h h'
    dsimp only [runOwn]
    revert hr
    generalize (ownCommand (v := ⟨⟨τ, b⟩, ds⟩) name i j).get h = y
    generalize (ownCommand (v := ⟨⟨τ, b'⟩, ds⟩) name i j).get h' = y'
    intro hr
    exact runCommand_ren hv hmo ha hr y.2.2.1 y.2.2.2 y'.2.2.1 y'.2.2.2 hval hf
  | query name i o hval hf =>
    have hr := optionRel_get (ownQuery_ren hv name i o) h h'
    dsimp only [runOwn]
    revert hr
    generalize (ownQuery (v := ⟨⟨τ, b⟩, ds⟩) name i o).get h = y
    generalize (ownQuery (v := ⟨⟨τ, b'⟩, ds⟩) name i o).get h' = y'
    intro hr
    exact runQuery_ren hv hmo ha hr y.2.2.1 y.2.2.2 y'.2.2.1 y'.2.2.2 hval hf

theorem settle_ren : (fuel : Nat) → {a : Acc ⟨⟨τ, b⟩, ds⟩} → {a' : Acc ⟨⟨τ, b'⟩, ds⟩} → AccBut R out a a' → ExBut R out
    (settle fuel a) (settle fuel a')
  | fuel, a, a', ha => by
    have hown := ha.own
    rw [settle.eq_def, settle.eq_def]
    match h1 : a.own, h2 : a'.own, fuel, hown with
    | [], [], _, _ => exact ha
    | _ :: _, _ :: _, 0, _ => rfl
    | req :: rest, req' :: rest', f + 1, ⟨he, hr⟩ =>
      dsimp only
      have hb := runOwn_ren hv hmo (a := { a with own := rest }) (a' := { a' with own := rest' })
        ⟨ha.state, ha.events, ha.out, hr⟩ he
      revert hb
      generalize runOwn { a with own := rest } req = y
      generalize runOwn { a' with own := rest' } req' = y'
      intro hb
      match y, y', hb with
      | .error _, .error _, hb => exact hb
      | .ok _, .ok _, hb => exact settle_ren f hb
    | [], _ :: _, _, h | _ :: _, [], _, h => exact h.elim

end Run

section Read
include hv

theorem execQuery_ren {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s') {x : QueryV T τ.data τ.caller}
    {y : QueryV T' τ.data τ.caller} (hxy : x.Rel R.ctr y) {c : τ.caller.den0 T} {c' : τ.caller.den0 T'}
    (hc : Ty.rel0 R.ctr τ.caller c c') {i : x.payload.den0 T} {i' : y.payload.den0 T'} (hi : WireVal.Rel R.ctr ⟨_, i⟩ ⟨_, i'⟩) :
    match execQuery s x c i, execQuery s' y c' i' with
    | .error rs, .error rs' => rs = rs'
    | .ok o, .ok o' => WireVal.Rel R.ctr ⟨_, o⟩ ⟨_, o'⟩
    | _, _ => False := by
  cases hxy with
  | @mk _ _ _ callers callers' validates validates' _ _ _ _ hcl hacc hres =>
  replace hi := WireVal.rel_iff.1 hi
  unfold execQuery
  dsimp only
  rw [admit_rel hv.program hv.caller hv.caller' hcl hacc hc hi]
  cases admit callers' validates' c' i' with
  | some _ => rfl
  | none =>
    exact .mk (hres.app hv.program (queryContext s s.data c i, ()) (queryContext s' s'.data c' i', ())
      ⟨Ty.relWith_prelude.2 ⟨hs.data, hc, hi, Ty.relWith_point.2 hs.now, trivial⟩, trivial⟩)

omit hv in
theorem machineInvariants_ren (hT : Program.Rel T T') {d e : Ty} {data : d.den0 T} {data' : d.den0 T'}
    (hdata : Ty.rel0 R.ctr d data data') {now now' : Int} (hnow : R.ctr.point .ms now now') {ms : List (MachineV T d e)}
    {ms' : List (MachineV T' d e)} (hms : MachinesRel R.ctr ms ms') {l : Machines ms} {l' : Machines ms'}
    (h : Machines.Renaming R.ctr l l') :
    (l.toSigma.flatMap fun ⟨m, insts⟩ => (insts.1.flatMap fun i =>
        broken (rulesAt m.invariants (.inl (data, i.key, i.state, now, ())))).map (InvariantRule.mk (some m.name))) =
      (l'.toSigma.flatMap fun ⟨m, insts⟩ => (insts.1.flatMap fun i =>
        broken (rulesAt m.invariants (.inl (data', i.key, i.state, now', ())))).map (InvariantRule.mk (some m.name))) := by
  induction h with
  | nil => rfl
  | cons hi _ ih =>
    obtain ⟨hm, -, -, hms⟩ := hms.cons
    simp only [PerMachine.toSigma_cons, List.flatMap_cons]
    rw [ih hms, hm.name]
    refine congrArg (· ++ _) (congrArg (List.map _) (forall2_flatMap (fun i i' h => ?_) hi))
    exact broken_rulesAt_rel hT hm.invariants (Ty.relWith_prelude.2 ⟨hdata, h.1, h.2, Ty.relWith_point.2 hnow, trivial⟩)

theorem invariants_ren {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s') : invariants s = invariants s' := by
  obtain ⟨hdata, hmach, -, hnow, -, -⟩ := hs
  unfold invariants
  rw [machineInvariants_ren hv.program hdata hnow hv.machines hmach]
  exact congrArg (List.map _ · ++ _) (broken_rulesAt_rel hv.program hv.invariants hdata)

end Read

def Halt.Renaming (R : Renaming) : Halt T → Halt T' → Prop
  | .resolved w, .resolved w' => WireVal.Rel R.ctr w w'
  | .rejected w, .rejected w' => WireVal.Rel R.ctr w w'
  | .invalid w, .invalid w' => w = w'
  | .notEnabled w, .notEnabled w' => w = w'
  | .fault f, .fault f' => f = f'
  | _, _ => False

def Outcome.Renaming (R : Renaming) : Outcome T → Outcome T' → Prop
  | .accepted, .accepted => True
  | .halted h, .halted h' => Halt.Renaming R h h'
  | _, _ => False

structure SteppedBut (R : Renaming) (out : List Nat) (r : Stepped ⟨⟨τ, b⟩, ds⟩) (r' : Stepped ⟨⟨τ, b'⟩, ds⟩) : Prop where
  state : StateBut R out r.state r'.state
  outcome : Outcome.Renaming R r.outcome r'.outcome
  events : Forall2 (Ty.rel0 R.ctr τ.event) r.events r'.events
  out : Forall2 (OutLine.Rel R) r.out r'.out

include hv hmo in
theorem finish_ren [Runnable ⟨⟨τ, b⟩, ds⟩] [Runnable ⟨⟨τ, b'⟩, ds⟩] {s0 : State ⟨⟨τ, b⟩, ds⟩}
    {s0' : State ⟨⟨τ, b'⟩, ds⟩} (hs0 : StateBut R out s0 s0') {a : Acc ⟨⟨τ, b⟩, ds⟩}
    {a' : Acc ⟨⟨τ, b'⟩, ds⟩} (ha : AccBut R out a a') : SteppedBut R out (finish s0 a) (finish s0' a') := by
  have h := settle_ren hv hmo b.cascadeLimit ha
  unfold finish ended
  dsimp only
  rw [← hv.cascadeLimit]
  revert h
  generalize settle b.cascadeLimit a = y
  generalize settle b.cascadeLimit a' = y'
  intro h
  match y, y', h with
  | .error _, .error _, h => exact ⟨hs0, h, trivial, trivial⟩
  | .ok c, .ok c', hb =>
    dsimp only
    rw [invariants_ren hv hb.1]
    cases invariants c'.state with
    | cons n ns => exact ⟨hs0, rfl, trivial, trivial⟩
    | nil => exact ⟨hb.state, trivial, hb.events, hb.out⟩

section Fire
variable {d e : Ty} (hT : Program.Rel T T') {data : d.den0 T} {data' : d.den0 T'} (hdata : Ty.rel0 R.ctr d data data')
  {now now' : Int} (hnow : R.ctr.point .ms now now')
include hT hdata hnow

theorem fireKey_ren {μ : MachineTys} {m : MachineBody T d e μ} {m' : MachineBody T' d e μ} (hm : m.Rel R.ctr m')
    (hc : μ.key.comparable T = true) (hc' : μ.key.comparable T' = true) {k : μ.key.den0 T} {k' : μ.key.den0 T'}
    (hk : Ty.rel0 R.ctr μ.key k k') : {l : List (Instance ⟨μ, m⟩)} → {l' : List (Instance ⟨μ, m'⟩)} →
    Instances.Renaming R.ctr l l' →
    Option.Rel (fun x y => Instances.Renaming R.ctr x.1 y.1 ∧ Forall2 (Started.Rel R.ctr) x.2 y.2)
      (fireKey ⟨μ, m⟩ data now k l) (fireKey ⟨μ, m'⟩ data' now' k' l')
  | [], [], _ => .none
  | i :: is, i' :: is', ⟨hi, h⟩ => by
    unfold fireKey
    rw [Ty.eqWith_eq, Ty.eqWith_eq, show (Ty.semWith Dsl.base T μ.key).2 k i.key = (Ty.semWith Dsl.base T' μ.key).2 k' i'.key from
      Ty.rel0_deq μ.key hc hc' hk hi.1]
    split
    · have ht := timerAt_rel hT hm hdata hi.1 hi.2
      unfold timerOf
      revert ht
      generalize MachineV.timerAt ⟨μ, m⟩ data i.key i.state = a
      generalize MachineV.timerAt ⟨μ, m'⟩ data' i'.key i'.state = b
      intro ht
      cases ht with
      | none => exact .none
      | @some a b hab =>
        obtain ⟨due, tg⟩ := a
        obtain ⟨due', tg'⟩ := b
        have hle := (ValRen.point_ms_iff hab.1 hnow).2.1
        dsimp only
        by_cases hd : due ≤ now
        · have hd' : due' ≤ now' := hle.1 hd
          simp only [hd, hd', ↓reduceIte]
          have he := enter_rel hT hm hdata hnow hi.1 hab.2
          exact .some ⟨⟨he.1, h⟩, he.2⟩
        · have hd' : ¬ due' ≤ now' := fun h' => hd (hle.2 h')
          simp only [hd, hd', ↓reduceIte]
          exact .none
    · have ih := fireKey_ren hm hc hc' hk h
      revert ih
      generalize fireKey ⟨μ, m⟩ data now k is = p
      generalize fireKey ⟨μ, m'⟩ data' now' k' is' = q
      intro ih
      cases ih with
      | none => exact .none
      | some hx => exact .some ⟨⟨hi, hx.1⟩, hx.2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem fireAt_ren {ms : List (MachineV T d e)} {ms' : List (MachineV T' d e)} (hms : MachinesRel R.ctr ms ms') {l : Machines ms}
    {l' : Machines ms'} (hl : Machines.Renaming R.ctr l l') : {j : Fin ms.length} → {j' : Fin ms'.length} → j.1 = j'.1 →
    {k : (ms.get j).key.den0 T} → {k' : (ms'.get j').key.den0 T'} → WireVal.Rel R.ctr ⟨_, k⟩ ⟨_, k'⟩ →
    Option.Rel (fun x y => Machines.Renaming R.ctr x.1 y.1 ∧ Forall2 (Started.Rel R.ctr) x.2 y.2)
      (fireAt data now j k l) (fireAt data' now' j' k' l') := by
  induction hl with
  | nil => intro j; exact j.elim0
  | @cons μ m m' ms ms' l l' rest rest' hl hr ih =>
    obtain ⟨hm, hc, hc', hms⟩ := hms.cons
    rintro ⟨j, hj⟩ ⟨j', hj'⟩ (rfl : j = j') k k' hk
    cases j with
    | zero =>
      have hone := fireKey_ren hT hdata hnow hm hc hc' (WireVal.rel_iff.1 hk) hl
      show Option.Rel _ ((fireIn ⟨μ, m⟩ data now k l).map fun x => (PerMachine.cons x.1 rest, x.2))
        ((fireIn ⟨μ, m'⟩ data' now' k' l').map fun x => (PerMachine.cons x.1 rest', x.2))
      rw [← fireIn_val ⟨μ, m⟩ data now k l, ← fireIn_val ⟨μ, m'⟩ data' now' k' l'] at hone
      revert hone
      generalize fireIn ⟨μ, m⟩ data now k l = p
      generalize fireIn ⟨μ, m'⟩ data' now' k' l' = q
      intro hone
      cases p <;> cases q <;> simp only [Option.map_none, Option.map_some] at hone ⊢
      · exact .none
      · cases hone
      · cases hone
      · cases hone with
        | some hx => exact .some ⟨.cons hx.1 hr, hx.2⟩
    | succ j =>
      have ih := ih hms (j := ⟨j, Nat.lt_of_succ_lt_succ hj⟩) (j' := ⟨j, Nat.lt_of_succ_lt_succ hj'⟩) rfl hk
      simp only [fireAt]
      revert ih
      generalize fireAt data now _ _ rest = p
      generalize fireAt data' now' _ _ rest' = q
      intro ih
      cases ih with
      | none => exact .none
      | some hy => exact .some ⟨.cons hl hy.1, hy.2⟩

end Fire

/-- Timers of the machines at one place, whose keys relate. -/
inductive TimerRen (R : ValRen) {d e : Ty} {ms : List (MachineV T d e)} {ms' : List (MachineV T' d e)} :
    Option (TimerAt ms) → Option (TimerAt ms') → Prop
  | none : TimerRen R none none
  | some {j : Fin ms.length} {j' : Fin ms'.length} {k : (ms.get j).key.den0 T} {k' : (ms'.get j').key.den0 T'} : j.1 = j'.1 →
      WireVal.Rel R ⟨_, k⟩ ⟨_, k'⟩ → TimerRen R (some ⟨j, k⟩) (some ⟨j', k'⟩)

section Tick
include hv

theorem fire_ren {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s')
    {t : Option (TimerRef ⟨⟨τ, b⟩, ds⟩)} {t' : Option (TimerRef ⟨⟨τ, b'⟩, ds⟩)}
    (ht : TimerRen R.ctr t t') :
    Option.Rel (fun x y => StateBut R out x.1 y.1 ∧ Forall2 (Started.Rel R.ctr) x.2 y.2) (fire s t) (fire s' t') := by
  cases ht with
  | none => exact .some ⟨hs, trivial⟩
  | some hj hk =>
  have h := fireAt_ren hv.program hs.data hs.now hv.machines hs.machines hj hk
  simp only [fire]
  revert h
  generalize fireAt s.data s.now _ _ s.machines = p
  generalize fireAt s'.data s'.now _ _ s'.machines = q
  intro h
  cases h with
  | none => exact .none
  | some h =>
    obtain ⟨hdata, -, hpend, hnow, hf, hn⟩ := hs
    exact .some ⟨⟨hdata, h.1, hpend, hnow, hf, hn⟩, h.2⟩

theorem timely_rel {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s') {t t' : Int}
    (ht : R.ctr.point .ms t t') : timely s t = timely s' t' := by
  unfold timely
  refine Machines.Renaming.all_eq hv.machines hs.machines fun {μ m m'} hm {l l'} hl => ?_
  dsimp only
  rw [hm.bound]
  cases MachineV.bound ⟨μ, m'⟩ with
  | none => rfl
  | some b =>
    refine forall2_all_eq (fun i i' hi => ?_) hl
    have htm := timerAt_rel hv.program hm hs.data hi.1 hi.2
    unfold timerOf
    revert htm
    generalize MachineV.timerAt ⟨μ, m⟩ s.data i.key i.state = a
    generalize MachineV.timerAt ⟨μ, m'⟩ s'.data i'.key i'.state = c
    intro htm
    cases htm with
    | none => rfl
    | some hab =>
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
      have e1 := ValRen.point_ms_eq ht
      have e2 := ValRen.point_ms_eq hab.1
      have e3 := ValRen.point_ms_eq hs.now
      omega

end Tick

/-- Inputs of states at `now` and `now'` that the renaming relates: they run related handlers on related values. A clock
line is related by the time it moves to, since a renaming maps instants, not the lengths between them. -/
inductive Input.Rel (R : Renaming) (now now' : Int) : Input ⟨⟨τ, b⟩, ds⟩ → Input ⟨⟨τ, b'⟩, ds⟩ → Prop
  | command {i : Fin (ServiceOf.commands ⟨τ, b⟩).length} {i' : Fin (ServiceOf.commands ⟨τ, b'⟩).length} {c : τ.caller.den0 T}
      {c' : τ.caller.den0 T'} {x : ((ServiceOf.commands ⟨τ, b⟩).get i).payload.den0 T}
      {x' : ((ServiceOf.commands ⟨τ, b'⟩).get i').payload.den0 T'} :
      CommandEntry.Rel R.ctr ((ServiceOf.commands ⟨τ, b⟩).get i) ((ServiceOf.commands ⟨τ, b'⟩).get i') →
      Ty.rel0 R.ctr τ.caller c c' → WireVal.Rel R.ctr ⟨_, x⟩ ⟨_, x'⟩ → Input.Rel R now now' (.command i c x) (.command i' c' x')
  | query {i : Fin (ServiceOf.queries ⟨τ, b⟩).length} {i' : Fin (ServiceOf.queries ⟨τ, b'⟩).length} {c : τ.caller.den0 T}
      {c' : τ.caller.den0 T'} {x : ((ServiceOf.queries ⟨τ, b⟩).get i).payload.den0 T}
      {x' : ((ServiceOf.queries ⟨τ, b'⟩).get i').payload.den0 T'} :
      QueryEntry.Rel R.ctr ((ServiceOf.queries ⟨τ, b⟩).get i) ((ServiceOf.queries ⟨τ, b'⟩).get i') →
      Ty.rel0 R.ctr τ.caller c c' → WireVal.Rel R.ctr ⟨_, x⟩ ⟨_, x'⟩ → Input.Rel R now now' (.query i c x) (.query i' c' x')
  | response {to to' : Nat} {w : WireVal T} {w' : WireVal T'} : R.wire.rel to to' → WireVal.Rel R.ctr w w' →
      Input.Rel R now now' (.response to w) (.response to' w')
  | event {i : Fin b.subscriptions.length} {i' : Fin b'.subscriptions.length} {x : (b.subscriptions.get i).event.den0 T}
      {x' : (b'.subscriptions.get i').event.den0 T'} :
      SubscriptionDecl.Rel R.ctr (b.subscriptions.get i).toSubscriptionDecl (b'.subscriptions.get i').toSubscriptionDecl →
      WireVal.Rel R.ctr ⟨_, x⟩ ⟨_, x'⟩ → Input.Rel R now now' (.event i x) (.event i' x')
  | clock {n n' : Nat} : R.ctr.point .ms (now + n) (now' + n') → Input.Rel R now now' (.clock n) (.clock n')
  | timer {t : TimerRef ⟨⟨τ, b⟩, ds⟩} {t' : TimerRef ⟨⟨τ, b'⟩, ds⟩} : TimerRen R.ctr (some t) (some t') →
      Input.Rel R now now' (.timer t) (.timer t')

def BegunBut (R : Renaming) (out : List Nat) : Begun ⟨⟨τ, b⟩, ds⟩ → Begun ⟨⟨τ, b'⟩, ds⟩ → Prop
  | .done h, .done h' => Halt.Renaming R h h'
  | .cascade a, .cascade a' => AccBut R out a a'
  | _, _ => False

theorem haltState_ren {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s') {h : Halt T}
    {h' : Halt T'} (hh : Halt.Renaming R h h') :
    StateBut R out (haltState s h) (haltState s' h') := by
  cases h <;> cases h' <;> (try cases hh) <;> (try exact hs)
  obtain ⟨hdata, hmach, hpend, hnow, hfr, hn⟩ := hs
  exact ⟨hdata, hmach, hpend, hnow, from_succ hfr, hn⟩

section Begin
variable [Runnable ⟨⟨τ, b⟩, ds⟩] [Runnable ⟨⟨τ, b'⟩, ds⟩] {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (hs : StateBut R out s s')
include hv hs

theorem tick_ren {t t' : Int} (ht : R.ctr.point .ms t t') {tm : Option (TimerRef ⟨⟨τ, b⟩, ds⟩)} {tm' : Option (TimerRef ⟨⟨τ, b'⟩, ds⟩)}
    (htm : TimerRen R.ctr tm tm') : BegunBut R out (tick s t tm) (tick s' t' tm') := by
  simp only [tick]
  rw [timely_rel hv hs ht]
  cases timely s' t' with
  | false => rfl
  | true =>
    simp only [ite_true]
    have hf := fire_ren hv (s := { s with now := t }) (s' := { s' with now := t' })
      ⟨hs.data, hs.machines, hs.requests, ht, hs.fresh, hs.nextId⟩ htm
    split <;> split
    · rfl
    · rename_i h1 _ _ h2; rw [h1, h2] at hf; cases hf
    · rename_i _ _ h1 h2; rw [h1, h2] at hf; cases hf
    · rename_i _ _ h1 _ _ h2
      rw [h1, h2] at hf
      cases hf with
      | some h => exact start_ren h.2 _ _ (AccBut.ofState h.1)

include hmo

theorem response_ren {to to' : Nat} (hto : R.wire.rel to to') (ho : to ∉ out) {t : Ty} {x : t.den0 T} {x' : t.den0 T'}
    (hx : Ty.rel0 R.ctr t x x') : BegunBut R out (begin s (.response to ⟨t, x⟩)) (begin s' (.response to' ⟨t, x'⟩)) := by
  have hf := hs.requests.find hto ho
  simp only [begin]
  revert hf
  generalize s.pending.find? _ = p
  generalize s'.pending.find? _ = q
  intro hf
  cases hf with
  | none => rfl
  | @some p p' hp =>
    obtain ⟨pid, psnd, pext, preq⟩ := p
    obtain ⟨pid', psnd', pext', preq'⟩ := p'
    obtain ⟨-, -, -, hrq⟩ := hp
    cases hrq with
    | @mk name payload result rejection value value' holds holds' onResponse onResponse' hfree hfree' hval hholds hon =>
      dsimp only
      cases Ty.same t (responseTy result rejection) with
      | none => rfl
      | some e =>
        obtain ⟨e⟩ := e
        subst e
        dsimp only
        have hb : ExternalRequestV.holds ⟨name, payload, result, rejection, value, holds, onResponse, hfree⟩ x =
            ExternalRequestV.holds ⟨name, payload, result, rejection, value', holds', onResponse', hfree'⟩ x' := by
          unfold ExternalRequestV.holds
          cases hholds with
          | command => rfl
          | query hh => exact toBool_rel (hh.app hv.program (value, x, ()) (value', x', ()) ⟨hval, hx, trivial⟩)
        rw [hb]
        cases ExternalRequestV.holds ⟨name, payload, result, rejection, value', holds', onResponse', hfree'⟩ x' with
        | false => rfl
        | true =>
          obtain ⟨hdata, hmach, hpend, hnow, hfr, hn⟩ := hs
          refine applyEvents_ren hv hmo (Ty.relWith_list.1 (hon.app hv.program (x, ()) (x', ()) ⟨hx, trivial⟩))
              (AccBut.ofState (s := s.filterPending (·.id != to))
                (s' := s'.filterPending (·.id != to')) ⟨hdata, hmach, hpend.filter hto, hnow, hfr, hn⟩)

theorem begin_ren {x : Input ⟨⟨τ, b⟩, ds⟩} {x' : Input ⟨⟨τ, b'⟩, ds⟩} (hx : Input.Rel R s.now s'.now x x')
    (ho : ∀ to w, x = .response to w → to ∉ out) : BegunBut R out (begin s x) (begin s' x') := by
  cases hx with
  | @command i i' c c' x x' hxy hc hi =>
    clear ho
    have he := execCommand_ren hv hmo (AccBut.ofState hs) hxy (cx := ctx s s.data c x) (cx' := ctx s' s'.data c' x')
    simp only [begin]
    revert hxy he x x'
    generalize (ServiceOf.commands ⟨τ, b⟩).get i = y
    generalize (ServiceOf.commands ⟨τ, b'⟩).get i' = y'
    intro x x' hxy hi he
    cases hxy with
    | @mk _ _ _ callers callers' validates validates' _ _ _ _ _ _ hcl hacc _ _ =>
    replace hi := WireVal.rel_iff.1 hi
    replace he := he (.mk (ctx_ren (AccBut.ofState hs) hi hc))
    dsimp only
    rw [admit_rel hv.program hv.caller hv.caller' hcl hacc hc hi]
    cases admit callers' validates' _ _ with
    | some _ => rfl
    | none =>
    dsimp only
    revert he
    generalize execCommand (v := ⟨⟨τ, b⟩, ds⟩) _ _ _ = y
    generalize execCommand (v := ⟨⟨τ, b'⟩, ds⟩) _ _ _ = y'
    intro he
    match y, y', he with
    | .error _, .error _, h => exact h
    | .ok (.rejected _ _), .ok (.rejected _ _), ⟨_, hj⟩ => exact hj
    | .ok (.accepted _), .ok (.accepted _), hb => exact hb
  | query hxy hc hi =>
    have he := execQuery_ren hv hs hxy hc hi
    simp only [begin]
    revert he
    generalize execQuery s _ _ _ = y
    generalize execQuery s' _ _ _ = y'
    intro he
    match y, y', he with
    | .error _, .error _, h => exact h
    | .ok _, .ok _, h => exact h
  | response hto hw =>
    cases hw with
    | mk hx => exact response_ren hv hmo hs hto (ho _ _ rfl) hx
  | @event i i' x x' hxy hx =>
    clear ho
    simp only [begin]
    refine applyEvents_ren hv hmo (evs := [_]) (evs' := [_]) ⟨?_, trivial⟩ (AccBut.ofState hs)
    revert hxy x x'
    show ∀ {x x'}, _ → _ → Ty.rel0 R.ctr τ.event ((b.subscriptions.get i).toSubscriptionDecl.wrap.fn (x, ()))
      ((b'.subscriptions.get i').toSubscriptionDecl.wrap.fn (x', ()))
    generalize (b.subscriptions.get i).toSubscriptionDecl = y
    generalize (b'.subscriptions.get i').toSubscriptionDecl = y'
    intro x x' hxy hx
    cases hxy with
    | mk h => exact h.app hv.program (x, ()) (x', ()) ⟨WireVal.rel_iff.1 hx, trivial⟩
  | clock ht => exact tick_ren hv hs ht .none
  | timer htm => exact tick_ren hv hs hs.now htm

/-- Steps of two services from related states on related inputs end related, where the second state holds the request a
response answers. -/
theorem step_rel {x : Input ⟨⟨τ, b⟩, ds⟩} {x' : Input ⟨⟨τ, b'⟩, ds⟩} (hx : Input.Rel R s.now s'.now x x')
    (ho : ∀ to w, x = .response to w → to ∉ out) : SteppedBut R out (step ⟨⟨τ, b⟩, ds⟩ s x) (step ⟨⟨τ, b'⟩, ds⟩ s' x') := by
  have h := begin_ren hv hmo hs hx ho
  simp only [step]
  revert h
  generalize begin s x = c
  generalize begin s' x' = c'
  intro h
  match c, c', h with
  | .done _, .done _, h => exact ⟨haltState_ren hs h, h, trivial, trivial⟩
  | .cascade _, .cascade _, ha => exact finish_ren hv hmo hs ha

end Begin

section Inverse

theorem machines_ren_inv {d e : Ty} {P : ValRen} {ms : List (MachineV T d e)} {ms' : List (MachineV T' d e)} {l : Machines ms}
    {l' : Machines ms'} (h : Machines.Renaming P l l') : Machines.Renaming P.inv l' l := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (h.inv fun _ _ hi => hi.inv) ih

theorem stateRen_inv {s : State ⟨⟨τ, b⟩, ds⟩} {s' : State ⟨⟨τ, b'⟩, ds⟩} (h : StateRen R s s') : StateRen R.inv s' s := by
  have hp := h.pending
  obtain ⟨hdata, hm, -, hnow, hf, hn⟩ := h
  exact .of ⟨Ty.rel0_inv.1 hdata, machines_ren_inv hm, hp.inv fun _ _ h => h.inv,
    ValRen.point_inv.1 hnow, hf, hn⟩

theorem mono_inv {P : ValRen} (h : P.Mono) : P.inv.Mono := fun h1 h2 => (h h1 h2).symm

end Inverse

/-! One service on both sides. -/
section One
variable {v : ServiceV T}

/-- Inputs of one service that name one handler, with values the renaming relates. -/
inductive Input.Renaming (R : Ir.Renaming) (now now' : Int) : Input v → Input v → Prop
  | command (i : Fin v.commands.length) {c c' : v.caller.den0 T} {x x' : (v.commands.get i).payload.den0 T} :
      Ty.rel0 R.ctr v.caller c c' → Ty.rel0 R.ctr _ x x' →
      Input.Renaming R now now' (.command i c x) (.command i c' x')
  | query (i : Fin v.queries.length) {c c' : v.caller.den0 T} {x x' : (v.queries.get i).payload.den0 T} :
      Ty.rel0 R.ctr v.caller c c' → Ty.rel0 R.ctr _ x x' →
      Input.Renaming R now now' (.query i c x) (.query i c' x')
  | response {to to' : Nat} {w w' : WireVal T} : R.wire.rel to to' → WireVal.Rel R.ctr w w' →
      Input.Renaming R now now' (.response to w) (.response to' w')
  | event (i : Fin v.subscriptions.length) {x x' : (v.subscriptions.get i).event.den0 T} :
      Ty.rel0 R.ctr _ x x' → Input.Renaming R now now' (.event i x) (.event i x')
  | clock {n n' : Nat} : R.ctr.point .ms (now + n) (now' + n') → Input.Renaming R now now' (.clock n) (.clock n')
  | timer (j : Fin v.machines.length) {k k' : (v.machines.get j).key.den0 T} : Ty.rel0 R.ctr _ k k' →
      Input.Renaming R now now' (.timer ⟨j, k⟩) (.timer ⟨j, k'⟩)

theorem Input.Renaming.rel (hv : v.Equivariant) {now now' : Int} {x x' : Input v} (h : Input.Renaming R now now' x x') :
    Input.Rel R now now' x x' := by
  cases h with
  | command i hc hx => exact .command (hv.command R.ctr (List.get_mem _ _)) hc (.mk hx)
  | query i hc hx => exact .query (hv.query R.ctr (List.get_mem _ _)) hc (.mk hx)
  | response hto hw => exact .response hto hw
  | event i hx => exact .event (forall2_self (hv.self R.ctr).subscriptions _ (List.get_mem _ _)) (.mk hx)
  | clock h => exact .clock h
  | timer j hk => exact .timer (.some rfl (.mk hk))

abbrev SteppedRen (R : Ir.Renaming) : Stepped v → Stepped v → Prop := SteppedBut R []

theorem step_ren [Runnable v] (hv : v.Equivariant) (hmo : R.ctr.Mono) {s s' : State v} (hs : StateRen R s s') {x x' : Input v}
    (hx : Input.Renaming R s.now s'.now x x') : SteppedRen R (step v s x) (step v s' x') :=
  step_rel (hv.stepRel R.ctr) hmo hs (hx.rel hv) fun _ _ _ => List.not_mem_nil

end One

end Step

end Tazuna.Ir
