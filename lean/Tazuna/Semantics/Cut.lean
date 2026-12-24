import Tazuna.Ir.Cut
import Tazuna.Semantics.Retable
import Tazuna.Semantics.TysWithin
import Tazuna.Semantics.StepShift
import Tazuna.Semantics.StepKind

/-! A service cut to a part of its program that has all the service's functions and what they run. -/

namespace Tazuna.Ir

variable {T : Program} {K : Closed T} {R : ValRen}

def Closed.Keeps (K : Closed T) (f : AnyClosure T) : Prop := K.has[f.2.site.found.place]'f.2.site.found.place_lt = true

theorem Closed.Keeps.within {f : AnyClosure T} (h : K.Keeps f) :
    (Ty.tuple f.2.Γ).within K.types.has = true ∧ f.1.within K.types.has = true :=
  K.site_within ⟨f.2.site.name, K.atSize f.2.site.found h⟩

def Closure.cut {t : Ty} (f : Closure T t) (h : K.Keeps f.any) : Closure K.program t :=
  ⟨f.Γ, ⟨f.site.name, K.atSize f.site.found h⟩, Ty.pushV K.le h.within.1 f.env⟩

theorem Closure.cut_rel {t : Ty} {f : Closure T t} (h : K.Keeps f.any) (hs : Closure.Rel R f f) : Closure.Rel R f (f.cut h) := by
  cases hs with
  | mk _ he => exact .mk rfl ((Ty.rel0_push_right K.le h.within.1).2 he)

/-- What a relation asks of a function is its site's name and what it captured, which the cut keeps. -/
theorem Closure.cut_left {T' : Signatures} {t : Ty} {f : Closure T t} {g : Closure T' t} (h : K.Keeps f.any) (hs : Closure.Rel R f g) :
    Closure.Rel R (f.cut h) g := by
  cases hs with
  | mk hn he => exact .mk hn ((Ty.rel0_push_left K.le h.within.1).2 he)

def Fun.cut {t : Ty} (f : Fun T t) (h : K.Keeps f.any) : Fun K.program t :=
  ⟨f.toClosure.cut h, (Ty.isStructureFree_eq_le K.le h.within.2).trans f.ht⟩

def RequestFun.cut {ps : List Ty} {r : Ty} (f : RequestFun T ps r) (h : K.Keeps f.any) : RequestFun K.program ps r :=
  ⟨f.toClosure.cut h, (Ty.isStructureFree_eq_le K.le (Ty.within_tuple.2 (Ty.within_fn.1 h.within.2).1)).trans f.hps,
    (Ty.isStructureFree_eq_le K.le (Ty.within_fn.1 h.within.2).2).trans f.hr⟩

theorem forall2_pmap {α β : Type} {r : α → β → Prop} {p : α → Prop} {f : (a : α) → p a → β} : {xs : List α} →
    (h : ∀ a ∈ xs, p a) → (∀ a ∈ xs, ∀ ha, r a (f a ha)) → Forall2 r xs (xs.pmap f h)
  | [], _, _ => trivial
  | _ :: _, _, hr => ⟨hr _ List.mem_cons_self _, forall2_pmap _ fun a ha => hr a (List.mem_cons_of_mem _ ha)⟩

theorem forall2_pmap_left {α β γ : Type} {r : α → γ → Prop} {r' : β → γ → Prop} {p : α → Prop} {f : (a : α) → p a → β}
    (hr : ∀ a h c, r a c → r' (f a h) c) : {xs : List α} → {ys : List γ} → (h : ∀ a ∈ xs, p a) → Forall2 r xs ys →
    Forall2 r' (xs.pmap f h) ys
  | [], [], _, _ => trivial
  | _ :: _, _ :: _, h, ⟨hx, hxs⟩ => ⟨hr _ _ _ hx, forall2_pmap_left hr (fun a ha => h a (List.mem_cons_of_mem _ ha)) hxs⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => h.elim

theorem filterMap_none {α β : Type} (xs : List α) : xs.filterMap (fun _ => (none : Option β)) = [] :=
  List.filterMap_eq_nil_iff.2 fun _ _ => rfl

section Parts
variable {d e : Ty} {T' : Signatures}

def RuleV.cut {t : Ty} (x : RuleV T t) (h : K.Keeps x.holds.any) : RuleV K.program t := ⟨x.name, x.holds.cut h, default⟩

abbrev RuleV.cuts {t : Ty} (rs : List (RuleV T t)) (h : ∀ r ∈ rs, K.Keeps r.holds.any) : List (RuleV K.program t) :=
  rs.pmap RuleV.cut h

theorem RuleV.cuts_rel {t : Ty} {rs : List (RuleV T t)} (h : ∀ r ∈ rs, K.Keeps r.holds.any) (hs : Forall2 (RuleV.Rel R) rs rs) :
    Forall2 (RuleV.Rel R) rs (RuleV.cuts rs h) :=
  forall2_pmap h fun r hr hk => ⟨rfl, Closure.cut_rel hk (forall2_self hs r hr).holds⟩

theorem RuleV.cuts_left {t : Ty} {rs : List (RuleV T t)} {ys : List (RuleV T' t)} (h : ∀ r ∈ rs, K.Keeps r.holds.any)
    (hs : Forall2 (RuleV.Rel R) rs ys) : Forall2 (RuleV.Rel R) (RuleV.cuts rs h) ys :=
  forall2_pmap_left (fun _ hk _ hr => ⟨hr.name, Closure.cut_left hk hr.holds⟩) h hs

/-- The callers a side lists, in the cut. -/
def Side.Callers.cut (K : Closed T) : (s : Side) → s.Callers T → (∀ c, s = .outside c → c.within K.types.has = true) → s.Callers K.program
  | .outside c, xs, h => ⟨xs.1.map (Ty.pushV K.le (h c rfl)), fun e => xs.2 (List.map_eq_nil_iff.1 e)⟩
  | .own, _, _ => ()

theorem Side.Callers.cut_rel : {s : Side} → {x : s.Callers T} → (h : ∀ c, s = .outside c → c.within K.types.has = true) →
    s.CallersRel R x x → s.CallersRel R x (Side.Callers.cut K s x h)
  | .outside _, _, h, hs =>
    Ty.relWith_list.2 (forall2_map_right _ (fun _ _ hr => (Ty.rel0_push_right K.le (h _ rfl)).2 hr) (Ty.relWith_list.1 hs))
  | .own, _, _, _ => trivial

theorem Side.Callers.cut_left : {s : Side} → {x : s.Callers T} → {y : s.Callers T'} → (h : ∀ c, s = .outside c → c.within K.types.has = true) →
    s.CallersRel R x y → s.CallersRel R (Side.Callers.cut K s x h) y
  | .outside _, _, _, h, hs =>
    Ty.relWith_list.2 (forall2_map_left_iff.2 (forall2_imp (fun _ _ hr => (Ty.rel0_push_left K.le (h _ rfl)).2 hr) (Ty.relWith_list.1 hs)))
  | .own, _, _, _, _ => trivial

structure CommandEntry.KeptBy (K : Closed T) {s : Side} (x : CommandEntry T d e s) : Prop where
  validates : ∀ r ∈ x.validates, K.Keeps r.holds.any
  decide : K.Keeps x.decide.any
  ensures : ∀ r ∈ x.ensures, K.Keeps r.holds.any

theorem CommandEntry.KeptBy.caller {s : Side} {x : CommandEntry T d e s} (h : x.KeptBy K) (c : Ty) (e : s = .outside c) :
    c.within K.types.has = true := by
  subst e; exact (Ty.within_adt.1 ((Ty.within_fn.1 h.decide.within.2).1 _ List.mem_cons_self)).2 c (by simp)

def CommandEntry.cut {s : Side} (x : CommandEntry T d e s) (h : x.KeptBy K) : CommandEntry K.program d e s :=
  ⟨x.handle, x.payload, x.rejection, x.callers.cut K s h.caller,
    RuleV.cuts x.validates h.validates, x.decide.cut h.decide, RuleV.cuts x.ensures h.ensures, default⟩

theorem CommandEntry.cut_rel {s : Side} {x : CommandEntry T d e s} (h : x.KeptBy K) (hs : x.Rel R x) : x.Rel R (x.cut h) := by
  obtain ⟨h1, h2, h3, h4⟩ := (CommandEntry.rel_self R).1 hs
  exact .mk (Side.Callers.cut_rel h.caller h1) (RuleV.cuts_rel h.validates h2) (Closure.cut_rel h.decide h3) (RuleV.cuts_rel h.ensures h4)

theorem CommandEntry.cut_left {s : Side} {x : CommandEntry T d e s} {y : CommandEntry T' d e s} (h : x.KeptBy K) (hs : x.Rel R y) :
    (x.cut h).Rel R y := by
  cases hs with
  | mk h1 h2 h3 h4 => exact .mk (Side.Callers.cut_left h.caller h1) (RuleV.cuts_left h.validates h2) (Closure.cut_left h.decide h3) (RuleV.cuts_left h.ensures h4)

structure QueryEntry.KeptBy (K : Closed T) {s : Side} (x : QueryEntry T d s) : Prop where
  validates : ∀ r ∈ x.validates, K.Keeps r.holds.any
  resolve : K.Keeps x.resolve.any

theorem QueryEntry.KeptBy.caller {s : Side} {x : QueryEntry T d s} (h : x.KeptBy K) (c : Ty) (e : s = .outside c) :
    c.within K.types.has = true := by
  subst e; exact (Ty.within_adt.1 ((Ty.within_fn.1 h.resolve.within.2).1 _ List.mem_cons_self)).2 c (by simp)

def QueryEntry.cut {s : Side} (x : QueryEntry T d s) (h : x.KeptBy K) : QueryEntry K.program d s :=
  ⟨x.handle, x.payload, x.result, x.callers.cut K s h.caller,
    RuleV.cuts x.validates h.validates, x.resolve.cut h.resolve, default⟩

theorem QueryEntry.cut_rel {s : Side} {x : QueryEntry T d s} (h : x.KeptBy K) (hs : x.Rel R x) : x.Rel R (x.cut h) := by
  obtain ⟨h1, h2, h3⟩ := (QueryEntry.rel_self R).1 hs
  exact .mk (Side.Callers.cut_rel h.caller h1) (RuleV.cuts_rel h.validates h2) (Closure.cut_rel h.resolve h3)

theorem QueryEntry.cut_left {s : Side} {x : QueryEntry T d s} {y : QueryEntry T' d s} (h : x.KeptBy K) (hs : x.Rel R y) :
    (x.cut h).Rel R y := by
  cases hs with
  | mk h1 h2 h3 => exact .mk (Side.Callers.cut_left h.caller h1) (RuleV.cuts_left h.validates h2) (Closure.cut_left h.resolve h3)

structure MachineV.KeptBy (K : Closed T) (m : MachineV T d e) : Prop where
  instances : K.Keeps m.instances.any
  on : K.Keeps m.on.any
  due : ∀ t ∈ m.timers, K.Keeps t.due.any
  invariants : ∀ r ∈ m.invariants, K.Keeps r.holds.any
  entry : K.Keeps m.entry.any

theorem MachineV.KeptBy.tys {m : MachineV T d e} (h : m.KeptBy K) : m.key.within K.types.has = true ∧ m.state.within K.types.has = true :=
  have hw := (Ty.within_adt.1 ((Ty.within_fn.1 h.on.within.2).1 _ List.mem_cons_self)).2
  ⟨hw _ (by simp), hw _ (by simp)⟩

def LatenessV.unplaced : LatenessV → LatenessV
  | .lateByAtMost b _ => .lateByAtMost b default
  | .unbounded => .unbounded

theorem LatenessV.rel_unplaced {x y : LatenessV} (h : x.Rel y) : x.Rel y.unplaced := by cases h <;> constructor

theorem LatenessV.unplaced_rel {x y : LatenessV} (h : x.Rel y) : x.unplaced.Rel y := by cases h <;> constructor

def MachineV.cut (m : MachineV T d e) (h : m.KeptBy K) : MachineV K.program d e :=
  ⟨m.toMachineTys, m.name, m.instances.cut h.instances, Ty.pushV K.le h.tys.2 m.initial, m.on.cut h.on,
    m.timers.pmap (fun t ht => ⟨t.due.cut ht, t.lateness.unplaced⟩) h.due, m.entry.cut h.entry, RuleV.cuts m.invariants h.invariants, default⟩

theorem MachineV.cut_rel {m : MachineV T d e} (h : m.KeptBy K) (hs : m.Rel R m) : m.Rel R (m.cut h) := by
  obtain ⟨μ, m⟩ := m
  have hs := (MachineV.rel_iff R).1 hs
  refine (MachineV.rel_iff R).2 ⟨rfl, Closure.cut_rel h.instances hs.instances, (Ty.rel0_push_right K.le h.tys.2).2 hs.initial, Closure.cut_rel h.on hs.on, ?_,
    Closure.cut_rel h.entry hs.entry, RuleV.cuts_rel h.invariants hs.invariants⟩
  have hd := h.due
  have ht := hs.timers
  revert hd ht
  show ∀ (hd : ∀ t ∈ m.timers, K.Keeps t.due.any), Option.Rel (TimersV.Rel R) m.timers m.timers →
    Option.Rel (TimersV.Rel R) m.timers (m.timers.pmap (fun t ht => ⟨t.due.cut ht, t.lateness.unplaced⟩) hd)
  generalize m.timers = o
  intro hd ht
  cases ht with
  | none => exact .none
  | some ht => cases ht with | mk h1 h2 => exact .some (.mk (Closure.cut_rel (hd _ rfl) h1) (LatenessV.rel_unplaced h2))

theorem MachineV.cut_left {m : MachineV T d e} {m' : MachineV T' d e} (h : m.KeptBy K) (hs : m.Rel R m') : (m.cut h).Rel R m' := by
  cases hs with
  | @mk μ m m' hs =>
  refine (MachineV.rel_iff R).2 ⟨hs.name, Closure.cut_left h.instances hs.instances, (Ty.rel0_push_left K.le h.tys.2).2 hs.initial, Closure.cut_left h.on hs.on, ?_,
    Closure.cut_left h.entry hs.entry, RuleV.cuts_left h.invariants hs.invariants⟩
  have hd := h.due
  have ht := hs.timers
  revert hd ht
  show ∀ (hd : ∀ t ∈ m.timers, K.Keeps t.due.any), Option.Rel (TimersV.Rel R) m.timers m'.timers →
    Option.Rel (TimersV.Rel R) (m.timers.pmap (fun t ht => ⟨t.due.cut ht, t.lateness.unplaced⟩) hd) m'.timers
  generalize m.timers = o
  generalize m'.timers = o'
  intro hd ht
  cases ht with
  | none => exact .none
  | some ht => cases ht with | mk h1 h2 => exact .some (.mk (Closure.cut_left (hd _ rfl) h1) (LatenessV.unplaced_rel h2))

def ReactionV.cut (x : ReactionV T d e) (h : K.Keeps x.react.any) : ReactionV K.program d e := ⟨x.name, x.react.cut h, default⟩

structure DeadlineV.KeptBy (K : Closed T) (r : DeadlineV T Nat d e) : Prop where
  after : K.Keeps r.after.any
  then_ : K.Keeps r.then_.any
  at_ : K.Keeps r.at_.any

def DeadlineV.cut (r : DeadlineV T Nat d e) (h : r.KeptBy K) : DeadlineV K.program Nat d e :=
  ⟨r.name, r.after.cut h.after, r.then_.cut h.then_, r.within, r.at_.cut h.at_, default⟩

theorem DeadlineV.cut_rel {r : DeadlineV T Nat d e} (h : r.KeptBy K) (hs : r.Rel R r) : r.Rel R (r.cut h) :=
  ⟨rfl, Closure.cut_rel h.after hs.after, Closure.cut_rel h.then_ hs.then_, rfl, Closure.cut_rel h.at_ hs.at_⟩

theorem DeadlineV.cut_left {r : DeadlineV T Nat d e} {r' : DeadlineV T' Nat d e} (h : r.KeptBy K) (hs : r.Rel R r') : (r.cut h).Rel R r' :=
  ⟨hs.name, Closure.cut_left h.after hs.after, Closure.cut_left h.then_ hs.then_, hs.within, Closure.cut_left h.at_ hs.at_⟩

def SubscriptionV.cut (x : SubscriptionV T String e) (h : K.Keeps x.wrap.any) : SubscriptionV K.program String e :=
  ⟨⟨x.handle, x.event, x.wrap.cut h, default⟩, x.declaredBy⟩

end Parts

section Service
variable (v : ServiceV T)

/-- The service with no command, query or subscription but the one of the kind `k`. Steps of the kind read no other, and
what a step reads of a declaration of an external or a topic is in what the externals declare. -/
def ServiceV.only (k : StepKind v) : ServiceV T :=
  { v with
    declarations := v.ownCommands.map .ownCommand ++ v.ownQueries.map .ownQuery ++ match k with
      | .command i => [.command (v.commands.get i)]
      | .query i => [.query (v.queries.get i)]
      | .response _ | .event _ | .clock | .timer .. => []
    subscriptions := match k with
      | .event i => [v.subscriptions.get i]
      | .command _ | .query _ | .response _ | .clock | .timer .. => [] }

/-- `K` keeps the service's functions and types. -/
structure ServiceV.KeptBy (K : Closed T) : Prop where
  funs : ∀ f ∈ rootFuns v, K.Keeps f
  tys : v.TysWithin (·.within K.types.has = true)

variable {v}

namespace ServiceV.KeptBy
variable (h : v.KeptBy K)
include h

theorem command {x : CommandV T v.data v.event v.caller} (hx : x ∈ v.commands) : x.KeptBy K :=
  have hr := root_command hx
  ⟨fun r hm => h.funs _ (hr.1 r hm), h.funs _ hr.2.1, fun r hm => h.funs _ (hr.2.2 r hm)⟩

theorem query {x : QueryV T v.data v.caller} (hx : x ∈ v.queries) : x.KeptBy K :=
  have hr := root_query hx
  ⟨fun r hm => h.funs _ (hr.1 r hm), h.funs _ hr.2⟩

theorem ownCommand {x : OwnCommandV T v.data v.event} (hx : x ∈ v.ownCommands) : x.KeptBy K :=
  have hr := root_ownCommand hx
  ⟨fun r hm => h.funs _ (hr.1 r hm), h.funs _ hr.2.1, fun r hm => h.funs _ (hr.2.2 r hm)⟩

theorem ownQuery {x : OwnQueryV T v.data} (hx : x ∈ v.ownQueries) : x.KeptBy K :=
  have hr := root_ownQuery hx
  ⟨fun r hm => h.funs _ (hr.1 r hm), h.funs _ hr.2⟩

theorem machine {m : MachineV T v.data v.event} (hm : m ∈ v.machines) : m.KeptBy K :=
  have hr := root_machine hm
  ⟨h.funs _ hr.1, h.funs _ hr.2.1, fun t ht => h.funs _ (hr.2.2.1 t ht), fun r hm => h.funs _ (hr.2.2.2.1 r hm), h.funs _ hr.2.2.2.2⟩

theorem deadline {r : DeadlineV T Nat v.data v.event} (hm : r ∈ v.deadlines) : r.KeptBy K :=
  have hr := root_deadline hm
  ⟨h.funs _ hr.1, h.funs _ hr.2.1, h.funs _ hr.2.2⟩

end ServiceV.KeptBy

/-- The service over the program `K` keeps. -/
def ServiceV.cut (v : ServiceV T) (h : v.KeptBy K) : ServiceV K.program where
  toServiceTys := v.toServiceTys
  name := v.name
  initial := Ty.pushV K.le h.tys.decl.data v.initial
  apply := v.apply.cut (h.funs _ root_apply)
  declarations :=
    (v.commands.pmap CommandEntry.cut fun _ => h.command).map .command ++ (v.queries.pmap QueryEntry.cut fun _ => h.query).map .query ++
      (v.ownCommands.pmap CommandEntry.cut fun _ => h.ownCommand).map .ownCommand ++
      (v.ownQueries.pmap QueryEntry.cut fun _ => h.ownQuery).map .ownQuery
  subscriptions := v.subscriptions.pmap SubscriptionV.cut fun _ hx => h.funs _ (root_subscribe hx)
  machines := v.machines.pmap MachineV.cut fun _ => h.machine
  reactions := v.reactions.pmap ReactionV.cut fun _ hx => h.funs _ (root_reaction hx)
  invariants := RuleV.cuts v.invariants fun r hr => h.funs _ (root_invariants r hr)
  deadlines := v.deadlines.pmap DeadlineV.cut fun _ => h.deadline
  cascadeLimit := v.cascadeLimit
  ref := default
  declared := v.declared

section
variable (h : v.KeptBy K)

theorem ServiceV.commands_cut : (v.cut h).commands = v.commands.pmap CommandEntry.cut fun _ => h.command := by
  simp [ServiceOf.commands, ServiceV.cut, List.filterMap_append, List.filterMap_map, Function.comp_def, filterMap_none,
    DeclaredV.command?]

theorem ServiceV.queries_cut : (v.cut h).queries = v.queries.pmap QueryEntry.cut fun _ => h.query := by
  simp [ServiceOf.queries, ServiceV.cut, List.filterMap_append, List.filterMap_map, Function.comp_def, filterMap_none,
    DeclaredV.query?]

theorem ServiceV.ownCommands_cut : (v.cut h).ownCommands = v.ownCommands.pmap CommandEntry.cut fun _ => h.ownCommand := by
  simp [ServiceOf.ownCommands, ServiceV.cut, List.filterMap_append, List.filterMap_map, Function.comp_def, filterMap_none,
    DeclaredV.ownCommand?]

theorem ServiceV.ownQueries_cut : (v.cut h).ownQueries = v.ownQueries.pmap QueryEntry.cut fun _ => h.ownQuery := by
  simp [ServiceOf.ownQueries, ServiceV.cut, List.filterMap_append, List.filterMap_map, Function.comp_def, filterMap_none,
    DeclaredV.ownQuery?]

end

section
variable (k : StepKind v)

theorem ServiceV.ownCommands_only : (v.only k).ownCommands = v.ownCommands := by
  cases k <;> simp [ServiceOf.ownCommands, ServiceV.only, List.filterMap_append, List.filterMap_map, Function.comp_def, filterMap_none,
    DeclaredV.ownCommand?]

theorem ServiceV.ownQueries_only : (v.only k).ownQueries = v.ownQueries := by
  cases k <;> simp [ServiceOf.ownQueries, ServiceV.only, List.filterMap_append, List.filterMap_map, Function.comp_def, filterMap_none,
    DeclaredV.ownQuery?]

end

end Service

end Tazuna.Ir
