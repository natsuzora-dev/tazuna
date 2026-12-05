import Tazuna.Semantics.Data
import Tazuna.Enum

/-! What the structure types mean: the values the `tazuna` built-ins build from a spec's definitions. A structure value
holds data (`Ty.den0`) and the types of that data, so a list of commands can hold commands of different input types. -/

namespace Tazuna.Ir

/-- Where a program writes a kept function, and its source there: `body` over the program's definitions `defs`, with
the types `Γ` of the values it captures, all data. -/
structure Source (Γ : List Ty) (t : Ty) where
  /-- Where the function is written, as `ExprAt.close` names it. -/
  site : SiteId
  G : List Ty
  defs : Defs G
  hΓ : (Ty.tuple Γ).isData = true
  /-- No captured value holds a function, so each has a constant. -/
  hF : (Ty.tuple Γ).holdsFn = false
  body : Expr G Γ t

/-- A site (`ExprAt.close`): a source whose function is data. -/
structure DataSite (Γ : List Ty) (t : Ty) extends Source Γ t where
  ht : t.isData = true

/-- The closure record of defunctionalization: which function it is (its source) and the data values `env` it
captured. Its meaning is the source's value there (`Closure.eval`) and its code the source's encoding. -/
structure Closure (t : Ty) where
  Γ : List Ty
  source : Source Γ t
  env : (Ty.tuple Γ).den0

/-- A function a structure value keeps, written at a site: a closure record whose function is data (`Fun.fn`). -/
structure Fun (t : Ty) extends Closure t where
  ht : t.isData = true

/-- A function a structure value keeps that takes data, of the types `ps`, and returns `r`, which holds effects, so
it has no data meaning: its meaning is its source's value (`EffectFun.apply`). -/
structure EffectFun (ps : List Ty) (r : Ty) extends Closure (.fn ps r) where
  hps : (Ty.tuple ps).isData = true
  hr : r.isData = false

/-- The site a kept function is written at. -/
abbrev Fun.toDataSite {t : Ty} (f : Fun t) : DataSite f.Γ t := ⟨f.source, f.ht⟩

/-- The kept function written at the site `s` with the captured values `env`. -/
def DataSite.fn {Γ : List Ty} {t : Ty} (s : DataSite Γ t) (env : (Ty.tuple Γ).den0) : Fun t := ⟨⟨Γ, s.toSource, env⟩, s.ht⟩

/-- A site of either kind (`ExprAt.close`, `ExprAt.closeEffect`): where a kept function is written, with its type and
source. The kinds differ only in typing evidence, which the type itself decides (`dataSites`). -/
structure AnySite where
  Γ : List Ty
  t : Ty
  source : Source Γ t

/-- The site record of a kept function. -/
def Closure.asSite {t : Ty} (f : Closure t) : AnySite := ⟨f.Γ, t, f.source⟩

/-- A data site as a site of either kind. -/
abbrev DataSite.any {Γ : List Ty} {t : Ty} (s : DataSite Γ t) : AnySite := ⟨Γ, t, s.toSource⟩

/-- The sites whose function is data, each as a `DataSite`: the kept functions an answer can reach and a pending entry
can hold. A kept function returning effects is no data (`ExprAt.closeEffect`), so its sites are not among them. -/
def dataSites (sites : List AnySite) : List ((Γ : List Ty) × (t : Ty) × DataSite Γ t) :=
  sites.filterMap fun ⟨Γ, t, s⟩ => if ht : t.isData then some ⟨Γ, t, ⟨s, ht⟩⟩ else none

theorem mem_dataSites {sites : List AnySite} {x : (Γ : List Ty) × (t : Ty) × DataSite Γ t} :
    x ∈ dataSites sites ↔ x.2.2.any ∈ sites := by
  obtain ⟨Γ, t, ⟨s, ht⟩⟩ := x
  simp only [dataSites, List.mem_filterMap]
  constructor
  · rintro ⟨⟨Γ', u, s'⟩, hm, hs⟩
    split at hs
    · simp only [Option.some.injEq, Sigma.mk.injEq] at hs
      obtain ⟨rfl, hs⟩ := hs
      simp only [heq_eq_eq, Sigma.mk.injEq] at hs
      obtain ⟨rfl, hs⟩ := hs
      cases hs
      exact hm
    · cases hs
  · intro h
    exact ⟨_, h, by simp [ht]⟩

/-- A value with its type, as it crosses the wire. -/
abbrev WireVal := (t : Ty) × t.den0

/-- What started an effect: an instance of a machine, by the machine's name and the instance's key, or a reaction. -/
inductive Requester where
  | machine (name : String) (key : WireVal)
  | reaction (name : String)

/-- What an answer to a request to an external carries: the output or the rejection for a command, which has a
rejection type, and the output for a query, which has none. -/
@[reducible] def answerTy (output : Ty) : Option Ty → Ty
  | some rejection => Ty.result output rejection
  | none => output

/-- A request's `ensures`, which its rejection type decides: an external command, which has a rejection type, has
none, its answers keeping no rules; an external query has one, at its input and the answer. `F` is how the `ensures`
is held: a kept function in a request, a site in a request's shape, a site's key in an effect kind. -/
inductive Ensures (F : Ty → Type) (input output : Ty) : Option Ty → Type where
  | command {rejection : Ty} : Ensures F input output (some rejection)
  | query (f : F (Ty.fn [input, output] Ty.rules)) : Ensures F input output none

/-- The query's `ensures`, at its input and the answer; none for a command. -/
def Ensures.get? {F : Ty → Type} {i o : Ty} : {j : Option Ty} → Ensures F i o j →
    Option (F (Ty.fn [i, answerTy o j] Ty.rules))
  | _, .command => none
  | _, .query f => some f

/-- A request to an external's command or query; the answer becomes events. The external is the one that lists the
command or query, which the step finds. -/
structure RequestV (e : Ty) where
  name : String
  input : Ty
  output : Ty
  /-- A command's rejection type; a query has none. -/
  rejection : Option Ty
  value : input.den0
  ensures : Ensures Fun input output rejection
  /-- The events an answer becomes: with `value`, the pending request is the closure record of this function. -/
  onAnswer : Fun (Ty.fn [answerTy output rejection] (.list e))

/-- A command; the service that lists it owns it. -/
structure CommandV (r e c : Ty) where
  name : String
  input : Ty
  rejection : Ty
  callers : List (Ty.origin c).den0
  accepts : Fun (Ty.fn [input] Ty.rules)
  decide : Fun (Ty.fn [Ty.commandContext r c input] (Ty.result (.list e) rejection))
  ensures : Fun (Ty.fn [Ty.commandContext r c input, r] Ty.rules)

/-- A query; the service that lists it owns it. -/
structure QueryV (r c : Ty) where
  name : String
  input : Ty
  output : Ty
  callers : List (Ty.origin c).den0
  accepts : Fun (Ty.fn [input] Ty.rules)
  resolve : Fun (Ty.fn [Ty.queryContext r c input] output)

/-- A command whose input and rejection types are `i` and `j`: the value of `Command(records, event, caller, input,
rejection)`, so a handle's types are the command's. -/
abbrev CommandOf (r e c i j : Ty) := { x : CommandV r e c // x.input = i ∧ x.rejection = j }

abbrev QueryOf (r c i o : Ty) := { x : QueryV r c // x.input = i ∧ x.output = o }

/-- A command or query of the step's own service, run inside the same step: what waits in the own queue. It is named,
with its types, as a handle's code names it: the step runs the one its service lists, as the origin `Own`, so it
carries no caller. An own command's answer is `Ok(Nil)` once its events are applied, or its rejection. -/
inductive OwnEffectV (e : Ty) where
  | command (name : String) (c input rejection : Ty) (value : input.den0)
      (onAnswer : Fun (Ty.fn [Ty.result Ty.nil rejection] (.list e)))
  | query (name : String) (c input output : Ty) (value : input.den0)
      (onAnswer : Fun (Ty.fn [output] (.list e)))

/-- What a machine or reaction starts: a request to an external, or a command or query of its own service. -/
inductive EffectV (e : Ty) where
  | request (x : RequestV e)
  | own (x : OwnEffectV e)

/-- The own command or query an effect is, or none for a request. -/
def EffectV.own? {e : Ty} : EffectV e → Option (OwnEffectV e)
  | .request _ => none
  | .own o => some o

theorem EffectV.own?_eq_some {e : Ty} {x : EffectV e} {o : OwnEffectV e} (h : x.own? = some o) : .own o = x := by
  cases x with
  | request => cases h
  | own => cases h; rfl

/-- How late after its deadline a machine's timer fires, as the spec states it: by at most `bound` milliseconds, or
with no bound. -/
inductive FiringV where
  | lateByAtMost (bound : Int)
  | noBound
deriving DecidableEq

/-- The timers of a machine whose instances wait for them: the timer each waits for, and how late it fires. -/
structure TimersV (key state r : Ty) where
  due : Fun (Ty.fn [Ty.timerContext r key state] (Ty.option (Ty.timer state)))
  firing : FiringV

/-- A machine. Its functions are kept, so the step encoding applies their codes. A machine without timers has no
firing bound to state. -/
structure MachineV (r e : Ty) where
  name : String
  key : Ty
  state : Ty
  instances : Fun (Ty.fn [r] (.bag key))
  initial : state.den0
  on : Fun (Ty.fn [Ty.machineContext r key state, e] (Ty.next state))
  timers : Option (TimersV key state r)
  effect : EffectFun [Ty.machineContext r key state] (.list (.dsl .effect [e]))
  invariants : Fun (Ty.fn [Ty.machineContext r key state] Ty.rules)

/-- How late after its deadline the machine's timer fires at most: none for a machine without timers or one whose timer
has no bound. -/
def MachineV.bound {r e : Ty} (m : MachineV r e) : Option Int :=
  match m.timers with
  | some ⟨_, .lateByAtMost b⟩ => some b
  | _ => none

structure ReactionV (r e : Ty) where
  name : String
  react : EffectFun [Ty.reactionContext r, e] (.list (.dsl .effect [e]))

/-- A declaration, for the service or external that owns it: the handle, with the types that make it that handle. It is
typed by its owner's records, event and caller, so a service's list holds only commands and queries of its own types. -/
inductive DeclaredV (r e c : Ty) where
  | command (x : CommandV r e c)
  | query (x : QueryV r c)
  | externalCommand (name : String) (input output rejection : Ty)
  | externalQuery (name : String) (input output : Ty) (holds : Fun (Ty.fn [input, output] Ty.rules))
  | source (name : String) (event : Ty)

def DeclaredV.name {r e c : Ty} : DeclaredV r e c → String
  | .command x => x.name
  | .query x => x.name
  | .externalCommand n .. | .externalQuery n .. | .source n _ => n

/-- A list a spec writes as a set, in the order of its names. Which order the spec writes its declarations, machines,
reactions, services and externals in is no meaning (concepts.md), so the order the engine computes in follows names
and no output depends on the written order. -/
def byName {α : Type} (name : α → String) (xs : List α) : List α := xs.mergeSort fun a b => decide (name a ≤ name b)

/-- `byName` for a list whose items one name does not tell apart, such as subscriptions to same-named sources of two
owners: items of one name follow `tie`, so no two items check keeps apart are left in the written order. -/
def byNameThen {α β : Type} [Ord β] (name : α → String) (tie : α → β) (xs : List α) : List α :=
  xs.mergeSort fun a b => decide (name a < name b) || (name a == name b && compare (tie a) (tie b) != .gt)

/-- A declaration of an external, whose list holds `Declared(ExternalOwner, ExternalOwner, ExternalOwner)`. -/
abbrev ExternalDeclaredV := DeclaredV Ty.externalOwner Ty.externalOwner Ty.externalOwner

/-- An external: the commands, queries and sources it declares. -/
structure ExternalV where
  name : String
  declarations : List ExternalDeclaredV

/-- Another service's or an external's source, whose events this service receives as its own, as `subscribe` writes
it. -/
structure SubscriptionDecl (e : Ty) where
  name : String
  event : Ty
  wrap : Fun (Ty.fn [event] e)

/-- A subscription in a spec. -/
structure SubscriptionV (e : Ty) extends SubscriptionDecl e where
  /-- The service or external that lists the source with this name and event type, which `spec` finds; check rejects
  a subscription with none (`Illegal.unknownSource`). -/
  source : Option String

/-- A collection of a service's state that a bound names: the table, bag or list field of the records `field` reads,
or the table of instances of the machine named `machine`. `field` is kept, so check reads which field its source
projects (`CollectionV.reads`). -/
inductive CollectionV (r : Ty) where
  | table (key value : Ty) (field : Fun (Ty.fn [r] (.table key value)))
  | bag (item : Ty) (field : Fun (Ty.fn [r] (.bag item)))
  | list (item : Ty) (field : Fun (Ty.fn [r] (.list item)))
  | instances (machine : String) (key state : Ty)

/-- The collection's type. -/
def CollectionV.ty {r : Ty} : CollectionV r → Ty
  | .table k w _ => .table k w
  | .bag a _ => .bag a
  | .list a _ => .list a
  | .instances _ k s => .table k s

/-- At most `atMost` items in the collection `of` at any time. -/
structure BoundV (r : Ty) where
  of : CollectionV r
  atMost : Int

/-- The bounds and run length a model's scope gives a service whose records are `r`, in Gleam's Int: what prove and
search read beside the service, which holds only its meaning (`ScopeV.boundsOf`). -/
structure BoundsV (r : Ty) where
  /-- `bounds`' `at_most`: the items of each collection no bound names. -/
  atMost : Int
  except : List (BoundV r)
  steps : Int

/-! The bounds as counts, for everything after check. Check rejects a bound below 0 (`Illegal.minimum`), so `toNat`
loses nothing there; these are the only places that convert. -/

def BoundV.atMostNat {r : Ty} (c : BoundV r) : Nat := c.atMost.toNat
def BoundsV.atMostNat {r : Ty} (b : BoundsV r) : Nat := b.atMost.toNat
def BoundsV.stepsNat {r : Ty} (b : BoundsV r) : Nat := b.steps.toNat

structure ResponseV (r e : Ty) where
  name : String
  after : Fun (Ty.fn [e] Ty.bool)
  then_ : Fun (Ty.fn [e, e] Ty.bool)
  within : Int
  /-- The deadline the records keep for a trigger, while it waits for its answer; none once it waits no more. -/
  deadline : Fun (Ty.fn [r, e] (Ty.option (.point .ms)))

/-- A response's time limit as a count, for everything after check, which rejects a negative one
(`Illegal.minimum`); the only place that converts. -/
def ResponseV.withinNat {r e : Ty} (resp : ResponseV r e) : Nat := resp.within.toNat

/-- One step of a scenario, typed by its service's records, event and caller. -/
inductive StepV (r e c : Ty) where
  /-- The command, then the steps `next` gives for the counter its new ids came from (`CommandContext.fresh`). -/
  | command (x : CommandV r e c) (caller : c.den0) (input : x.input.den0) (next : Nat → List (StepV r e c))
  | query (x : QueryV r c) (caller : c.den0) (input : x.input.den0)
  /-- Time moves on by `ms`: a clock line that names no timer. -/
  | wait (ms : Int)
  /-- The timer of the instance of the machine `m` whose key is `key` fires at the scenario's time: a clock line that
  names it. -/
  | timer (m : MachineV r e) (key : m.key.den0)
  /-- The answer to the one pending request that `requester` sent to the external command or query `name` of these
  types (a query has no rejection type). -/
  | answer (name : String) (input output : Ty) (rejection : Option Ty) (requester : Requester) (value : WireVal)
  /-- An event of the source `name`, whose event type is the value's. -/
  | event (name : String) (value : WireVal)

/-- A scenario: steps from its service's initial records at time 0. -/
structure ScenarioV (r e c : Ty) where
  name : String
  steps : List (StepV r e c)

/-- The values of one leaf type that `explore` tries: Ints, Strings, Dates as day numbers, or how many ids from outside
that the spec never names. -/
inductive DomainV where
  | ints (xs : List Int)
  | strings (xs : List Str)
  | dates (xs : List Int)
  | outsideIds (count : Int)

/-- A type whose values a model lists for `explore`. -/
inductive Leaf where
  | int | string | date | id
deriving DecidableEq

/-- The type's name in the DSL. -/
def Leaf.name : Leaf → String
  | .int => "Int"
  | .string => "String"
  | .date => "Date"
  | .id => "Id"

def DomainV.leaf : DomainV → Leaf
  | .ints _ => .int
  | .strings _ => .string
  | .dates _ => .date
  | .outsideIds _ => .id

/-- The values `explore` tries for one input kind's Int, String, Date and Id fields, as the model lists them. `values`
is typed by no service, so the entry keeps the types it was declared with. -/
structure ValuesV where
  records : Ty
  event : Ty
  caller : Ty
  input : DeclaredV records event caller
  domains : List DomainV

/-- The Ints the value set tries, ascending and each once: `ints` gives a set, so the order a model writes it in
reaches neither the inputs explore tries nor a line. -/
def ValuesV.ints (vs : ValuesV) : List Int :=
  ((vs.domains.flatMap fun | .ints xs => xs | _ => []).mergeSort (· ≤ ·)).eraseDups

/-- The Strings the value set tries, in the order of their text and each once, as `ints`. -/
def ValuesV.strings (vs : ValuesV) : List Str :=
  ((vs.domains.flatMap fun | .strings xs => xs | _ => []).mergeSort fun a b => decide (a.1 ≤ b.1)).eraseDups

/-- The Dates the value set tries, as day numbers, ascending and each once, as `ints`. -/
def ValuesV.dates (vs : ValuesV) : List Int :=
  ((vs.domains.flatMap fun | .dates xs => xs | _ => []).mergeSort (· ≤ ·)).eraseDups

/-- How many ids from outside that the spec never names the value set tries. -/
def ValuesV.outsideIds (vs : ValuesV) : Nat :=
  (vs.domains.map fun | .outsideIds n => n.toNat | _ => 0).sum

/-- What `explore` covers in one service, as its model writes it, in Gleam's Int. -/
structure ExploreV where
  depth : Int
  states : Int
  itemsAtMost : Int
  waits : List Int
  values : List ValuesV

/-- How far prove, explore and search look in one service, as its model writes it, in Gleam's Int: `service` is the
service's name, and the bounds `except` names read records of the type `records`, which check requires to be the
service's. -/
structure ScopeV where
  service : String
  records : Ty
  atMost : Int
  except : List (BoundV records)
  exploreDepth : Int
  exploreStates : Int
  itemsAtMost : Int
  waits : List Int
  values : List ValuesV
  steps : Int

/-- A service, whose subscriptions are `Sub`: as `service` writes it (`ServiceDecl`), or in a spec (`ServiceV`). -/
structure ServiceOf (Sub : Ty → Type) where
  name : String
  records : Ty
  event : Ty
  caller : Ty
  initial : records.den0
  apply : Fun (Ty.fn [Ty.applyContext records, event] records)
  /-- What it declares, as written. -/
  declarations : List (DeclaredV records event caller)
  subscriptions : List (Sub event)
  machines : List (MachineV records event)
  reactions : List (ReactionV records event)
  invariants : Fun (Ty.fn [records] Ty.rules)
  responses : List (ResponseV records event)
  /-- The most internal steps (own commands and queries) one input may run; part of the meaning, since a step past
  it faults. -/
  cascade : Int
  scenarios : List (ScenarioV records event caller)

/-- A service as `service` writes it, before `spec` sees the services and externals around it. -/
abbrev ServiceDecl := ServiceOf SubscriptionDecl

/-- The command it declares, if it is one. -/
def DeclaredV.command? {r e c : Ty} : DeclaredV r e c → Option (CommandV r e c)
  | .command x => some x
  | _ => none

/-- The query it declares, if it is one. -/
def DeclaredV.query? {r e c : Ty} : DeclaredV r e c → Option (QueryV r c)
  | .query x => some x
  | _ => none

/-- The source it lists, if it is one: name and event type. -/
def DeclaredV.source? {r e c : Ty} : DeclaredV r e c → Option (String × Ty)
  | .source n t => some (n, t)
  | _ => none

/-- The commands it declares, in the order written. -/
def ServiceOf.commands {Sub : Ty → Type} (v : ServiceOf Sub) : List (CommandV v.records v.event v.caller) :=
  v.declarations.filterMap DeclaredV.command?

/-- The queries it declares, in the order written. -/
def ServiceOf.queries {Sub : Ty → Type} (v : ServiceOf Sub) : List (QueryV v.records v.caller) :=
  v.declarations.filterMap DeclaredV.query?

/-- The sources it lists: names and event types. -/
def ServiceOf.sources {Sub : Ty → Type} (v : ServiceOf Sub) : List (String × Ty) :=
  v.declarations.filterMap DeclaredV.source?

/-- A service in a spec: each subscription with its source's owner, and what the spec's externals declare. -/
structure ServiceV extends ServiceOf SubscriptionV where
  /-- The commands and queries the spec's externals list, each with its external: an effect may request only these. -/
  declared : List (String × ExternalDeclaredV)

/-- The service `spec` builds from the one written, given what the spec's externals declare and the owner of each
source by its name and event type. -/
def ServiceDecl.resolve (d : ServiceDecl) (declared : List (String × ExternalDeclaredV))
    (ownerOf : String → Ty → Option String) : ServiceV :=
  { d with subscriptions := d.subscriptions.map fun s => { s with source := ownerOf s.name s.event }, declared }

/-- The service as written, without what `spec` resolved. -/
def ServiceV.decl (v : ServiceV) : ServiceDecl :=
  { v.toServiceOf with subscriptions := v.subscriptions.map (·.toSubscriptionDecl) }

/-- `resolve` keeps the service as written, so equal specs come from equal services as written. -/
theorem ServiceDecl.decls_resolve (ds : List ServiceDecl) (declared : List (String × ExternalDeclaredV))
    (ownerOf : String → Ty → Option String) : (ds.map (·.resolve declared ownerOf)).map ServiceV.decl = ds := by
  simp [ServiceV.decl, ServiceDecl.resolve, Function.comp_def]

/-- The cascade bound as a count; check rejects a negative one (`Illegal.minimum`). -/
def ServiceV.cascadeNat (v : ServiceV) : Nat := v.cascade.toNat

/-- The machines with a timer, by index: a clock line naming another machine's instance is never due. -/
def ServiceV.timed (v : ServiceV) : List (Fin v.machines.length) :=
  (List.finRange v.machines.length).filter fun j => (v.machines.get j).timers.isSome

/-- The sources the service lists, each with its name as the owner: (owner, name, event type). -/
def ServiceOf.sourceEntries {Sub : Ty → Type} (v : ServiceOf Sub) : List (String × String × Ty) :=
  v.sources.map fun (n, t) => (v.name, n, t)

/-- The sources the external declares, each with its name as the owner: (owner, name, event type). -/
def ExternalV.sourceEntries (x : ExternalV) : List (String × String × Ty) :=
  x.declarations.filterMap fun d => d.source?.map fun (n, t) => (x.name, n, t)

structure SpecV where
  services : List ServiceV
  externals : List ExternalV
  /-- Each subscription's owner lists a source of its name and event type, as `spec` resolved it. -/
  sourced : ∀ v ∈ services, ∀ sub ∈ v.subscriptions, ∀ o ∈ sub.source,
    (o, sub.name, sub.event) ∈ services.flatMap (·.sourceEntries) ++ externals.flatMap (·.sourceEntries)
  /-- Each service's `declared` lists what the externals declare, as `spec` built it, in some order. -/
  declared : ∀ v ∈ services, v.declared.Perm (externals.flatMap fun x => x.declarations.map (x.name, ·))

@[simp] theorem mem_byName {α : Type} {name : α → String} {xs : List α} {x : α} : x ∈ byName name xs ↔ x ∈ xs :=
  List.mem_mergeSort

@[simp] theorem mem_byNameThen {α β : Type} [Ord β] {name : α → String} {tie : α → β} {xs : List α} {x : α} :
    x ∈ byNameThen name tie xs ↔ x ∈ xs :=
  List.mem_mergeSort

/-- What kind of declaration it is, as a number: a command and a source may share a name. -/
def DeclaredV.rank {r e c : Ty} : DeclaredV r e c → Nat
  | .command _ => 0
  | .query _ => 1
  | .externalCommand .. => 2
  | .externalQuery .. => 3
  | .source .. => 4

/-- The service with each list it writes as a set in the order of names (`byName`), its subscriptions in the order
`subs` gives. -/
def ServiceOf.canon {Sub : Ty → Type} (subs : ∀ {e : Ty}, List (Sub e) → List (Sub e)) (v : ServiceOf Sub) :
    ServiceOf Sub :=
  { v with subscriptions := subs v.subscriptions, declarations := byNameThen (·.name) (·.rank) v.declarations,
           machines := byName (·.name) v.machines,
           reactions := byName (·.name) v.reactions, responses := byName (·.name) v.responses,
           scenarios := byName (·.name) v.scenarios }

/-- The service in the order of names, where check keys subscriptions by source and name and what the externals declare
by external and name, so those break ties of names by the owner. -/
def ServiceV.canon (v : ServiceV) : ServiceV :=
  { v with toServiceOf := v.toServiceOf.canon (byNameThen (·.name) (·.source)),
           declared := byNameThen (·.2.name) (·.1) v.declared }

def ExternalV.canon (x : ExternalV) : ExternalV := { x with declarations := byNameThen (·.name) (·.rank) x.declarations }

theorem ServiceOf.mem_sourceEntries_canon {Sub : Ty → Type} {subs : ∀ {e : Ty}, List (Sub e) → List (Sub e)}
    {v : ServiceOf Sub} {y : String × String × Ty} : y ∈ (v.canon subs).sourceEntries ↔ y ∈ v.sourceEntries := by
  simp [ServiceOf.sourceEntries, ServiceOf.sources, ServiceOf.canon]

theorem ServiceOf.mem_commands_canon {Sub : Ty → Type} {subs : ∀ {e : Ty}, List (Sub e) → List (Sub e)}
    {v : ServiceOf Sub} {x : CommandV v.records v.event v.caller} : x ∈ (v.canon subs).commands ↔ x ∈ v.commands := by
  show x ∈ (byNameThen _ _ v.declarations).filterMap DeclaredV.command? ↔ x ∈ v.declarations.filterMap DeclaredV.command?
  simp only [List.mem_filterMap, mem_byNameThen]

theorem ServiceOf.mem_queries_canon {Sub : Ty → Type} {subs : ∀ {e : Ty}, List (Sub e) → List (Sub e)}
    {v : ServiceOf Sub} {x : QueryV v.records v.caller} : x ∈ (v.canon subs).queries ↔ x ∈ v.queries := by
  show x ∈ (byNameThen _ _ v.declarations).filterMap DeclaredV.query? ↔ x ∈ v.declarations.filterMap DeclaredV.query?
  simp only [List.mem_filterMap, mem_byNameThen]

theorem ExternalV.mem_sourceEntries_canon {x : ExternalV} {y : String × String × Ty} :
    y ∈ x.canon.sourceEntries ↔ y ∈ x.sourceEntries := by
  simp [ExternalV.sourceEntries, ExternalV.canon]

theorem perm_flatMap {α β : Type} {f g : α → List β} : (l : List α) → (∀ x ∈ l, (f x).Perm (g x)) →
    (l.flatMap f).Perm (l.flatMap g)
  | [], _ => .refl _
  | a :: l, h => by
    simp only [List.flatMap_cons]
    exact (h a List.mem_cons_self).append (perm_flatMap l fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- The spec with its services, its externals and each of their lists in the order of names: the spec the engine
checks, so that no output depends on the order the spec writes its lists in. -/
def SpecV.canon (s : SpecV) : SpecV where
  services := byName (·.name) (s.services.map ServiceV.canon)
  externals := byName (·.name) (s.externals.map ExternalV.canon)
  sourced := by
    intro v hv sub hsub o ho
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (mem_byName.1 hv)
    have hsub' : sub ∈ w.subscriptions := mem_byNameThen.1 hsub
    have h := s.sourced w hw sub hsub' o ho
    simp only [List.mem_append, List.mem_flatMap, mem_byName, List.mem_map] at h ⊢
    rcases h with ⟨u, hu, hy⟩ | ⟨x, hx, hy⟩
    · exact .inl ⟨u.canon, ⟨u, hu, rfl⟩, ServiceOf.mem_sourceEntries_canon.2 hy⟩
    · exact .inr ⟨x.canon, ⟨x, hx, rfl⟩, ExternalV.mem_sourceEntries_canon.2 hy⟩
  declared := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (mem_byName.1 hv)
    refine ((List.mergeSort_perm _ _).trans (s.declared w hw)).trans ?_
    refine List.Perm.trans ?_ ((List.mergeSort_perm _ _).flatMap_right _).symm
    rw [List.flatMap_map]
    exact perm_flatMap _ fun x _ => ((List.mergeSort_perm _ _).map _).symm

inductive Measure where
  | questions | scriptBytes | largestScriptBytes | states | transitions | undecided
deriving DecidableEq

enum_table Measure

def Measure.dslName : Measure → String
  | .questions => "questions"
  | .scriptBytes => "script_bytes"
  | .largestScriptBytes => "largest_script_bytes"
  | .states => "states"
  | .transitions => "transitions"
  | .undecided => "undecided"

structure BudgetV where
  measure : Measure
  atMost : Int

structure ModelV where
  scopes : List ScopeV
  resourceLimit : Int
  budgets : List BudgetV

/-- The scope's bounds, where they read records of the service's type (check requires it of a scope that has any);
none otherwise. -/
def ScopeV.boundsFor (sc : ScopeV) (v : ServiceV) : List (BoundV v.records) :=
  match Ty.same sc.records v.records with
  | some ⟨h⟩ => h ▸ sc.except
  | none => []

/-- The bounds and run length the scope gives the service. -/
def ScopeV.boundsOf (sc : ScopeV) (v : ServiceV) : BoundsV v.records :=
  { atMost := sc.atMost, except := sc.boundsFor v, steps := sc.steps }

/-- The explore caps and the resource limit as counts, for everything after check, which rejects a depth below 0 and
a state cap or resource limit below 1 (`Illegal.minimum`); the only places that convert. -/
def ScopeV.exploreDepthNat (sc : ScopeV) : Nat := sc.exploreDepth.toNat
def ScopeV.exploreStatesNat (sc : ScopeV) : Nat := sc.exploreStates.toNat
def ModelV.resourceLimitNat (m : ModelV) : Nat := m.resourceLimit.toNat

/-- The scope the model gives the service, by its name. -/
def ModelV.scopeOf (m : ModelV) (v : ServiceV) : Option ScopeV := m.scopes.find? (·.service == v.name)

/-- What each structure type means. Structure values have no `==`. -/
def Dsl.val : Dsl → List Ty → Carrier
  | .fresh, _ => Dsl.base .fresh []
  | k, args =>
    let carrier : Type := match k, args with
      | .spec, _ => SpecV
      | .service, [r] => { v : ServiceDecl // v.records = r }
      | .anyService, _ => ServiceDecl
      | .command, [r, e, c, i, j] => CommandOf r e c i j
      | .query, [r, c, i, o] => QueryOf r c i o
      | .machine, [r, e, k, s] => { m : MachineV r e // m.key = k ∧ m.state = s }
      | .anyMachine, [r, e] => MachineV r e
      | .firing, _ => FiringV
      | .timers, [r, k, s] => Option (TimersV k s r)
      | .reaction, [r, e] => ReactionV r e
      | .external, _ => ExternalV
      | .externalCommand, [_, _, _] => String
      | .externalQuery, [i, o] => String × Fun (Ty.fn [i, o] Ty.rules)
      | .source, [_] => String
      | .declared, [r, e, c] => DeclaredV r e c
      | .inputKind, [r] => (e : Ty) × (c : Ty) × DeclaredV r e c
      | .effect, [e] => EffectV e
      | .subscription, [e] => SubscriptionDecl e
      | .model, _ => ModelV
      | .scope, _ => ScopeV
      | .explore, _ => ExploreV
      | .search, _ => Int
      | .values, _ => ValuesV
      | .domain, _ => DomainV
      | .budget, _ => BudgetV
      | .bounds, [r] => Int × List (BoundV r)
      | .bound, [r] => BoundV r
      | .collection, [r] => CollectionV r
      | .response, [r, e] => ResponseV r e
      | .scenario, [r, e, c] => ScenarioV r e c
      | .step, [r, e, c] => StepV r e c
      | .requester, _ => Requester
      | .closure, [t] => Fun t
      | .effectClosure, [.fn ps r] => EffectFun ps r
      | _, _ => Unit
    ⟨carrier, fun _ _ => false⟩

theorem Dsl.val_fresh (a : List Ty) : Dsl.val .fresh a = Dsl.base .fresh a := rfl

/-- A data value read at the structure level: the same value, since data means the same at both. -/
def Ty.up (t : Ty) (h : t.isData = true) (x : t.den0) : (Ty.semWith Dsl.val t).1 :=
  cast (congrArg Sigma.fst (Ty.semWith_data Dsl.val_fresh t h)).symm x

def Ty.down (t : Ty) (h : t.isData = true) (x : (Ty.semWith Dsl.val t).1) : t.den0 :=
  cast (congrArg Sigma.fst (Ty.semWith_data Dsl.val_fresh t h)) x

theorem Ty.up_down (t : Ty) (h : t.isData = true) (x : (Ty.semWith Dsl.val t).1) : Ty.up t h (Ty.down t h x) = x := by
  simp [Ty.up, Ty.down]

theorem Ty.down_up (t : Ty) (h : t.isData = true) (x : t.den0) : Ty.down t h (Ty.up t h x) = x := by
  simp [Ty.up, Ty.down]

/-! How `up` meets the shapes of data: it moves into functions, pairs, lists and equality. -/

theorem cast_fn {A A' B B' : Type} (eA : A = A') (eB : B = B') (e : (A → B) = (A' → B')) (f : A → B) (x : A) :
    cast e f (cast eA x) = cast eB (f x) := by subst eA; subst eB; rfl

theorem cast_prod {A A' B B' : Type} (eA : A = A') (eB : B = B') (e : (A × B) = (A' × B')) (a : A) (b : B) :
    cast e (a, b) = (cast eA a, cast eB b) := by subst eA; subst eB; rfl

theorem cast_sumL {A A' B B' : Type} (eA : A = A') (eB : B = B') (e : (A ⊕ B) = (A' ⊕ B')) (a : A) :
    cast e (Sum.inl a : A ⊕ B) = Sum.inl (cast eA a) := by subst eA; subst eB; rfl

theorem cast_sumR {A A' B B' : Type} (eA : A = A') (eB : B = B') (e : (A ⊕ B) = (A' ⊕ B')) (b : B) :
    cast e (Sum.inr b : A ⊕ B) = Sum.inr (cast eB b) := by subst eA; subst eB; rfl

theorem cast_list {A A' : Type} (eA : A = A') (e : List A = List A') (xs : List A) :
    cast e xs = xs.map (cast eA) := by
  subst eA
  have : (cast (rfl : A = A) : A → A) = id := funext fun _ => rfl
  simp [this]

theorem cast_sem (S S' : Carrier) (e : S = S') (a b : S.1) :
    S'.2 (cast (congrArg Sigma.fst e) a) (cast (congrArg Sigma.fst e) b) = S.2 a b := by subst e; rfl

theorem Ty.up_fn (ps : List Ty) (r : Ty) (h : (Ty.fn ps r).isData = true) (hps : (Ty.tuple ps).isData = true)
    (hr : r.isData = true) (f : (Ty.fn ps r).den0) (xs : (Ty.tuple ps).den0) :
    Ty.up (.fn ps r) h f (Ty.up (.tuple ps) hps xs) = Ty.up r hr (f xs) := by
  unfold Ty.up; exact cast_fn _ _ _ f xs

theorem Ty.up_tuple (t : Ty) (ts : List Ty) (h : (Ty.tuple (t :: ts)).isData = true) (ht : t.isData = true)
    (hts : (Ty.tuple ts).isData = true) (x : (Ty.tuple (t :: ts)).den0) :
    Ty.up (.tuple (t :: ts)) h x = (Ty.up t ht x.1, Ty.up (.tuple ts) hts x.2) := by
  obtain ⟨a, b⟩ := x
  unfold Ty.up; exact cast_prod _ _ _ a b

theorem Ty.up_inl (k : Nat) (a : List Ty) (fs : List Ty) (vs : List (List Ty)) (h : (Ty.adt k a (fs :: vs)).isData = true)
    (hfs : (Ty.tuple fs).isData = true) (x : (Ty.tuple fs).den0) :
    Ty.up (.adt k a (fs :: vs)) h (.inl x) = .inl (Ty.up (.tuple fs) hfs x) := by
  have hvs : Ty.isDatass vs = true := by simp_all [Ty.isData, Ty.isDatass]
  unfold Ty.up
  exact cast_sumL _ (congrArg Sigma.fst (Ty.semAltsWith_data Dsl.val_fresh vs hvs)).symm _ x

theorem Ty.up_inr (k : Nat) (a : List Ty) (fs : List Ty) (vs : List (List Ty)) (h : (Ty.adt k a (fs :: vs)).isData = true)
    (hvs : (Ty.adt k a vs).isData = true) (y : (Ty.semAltsWith Dsl.base vs).1) :
    Ty.up (.adt k a (fs :: vs)) h (.inr y) = .inr (Ty.up (.adt k a vs) hvs y) := by
  have hfs : Ty.isDatas fs = true := by simp_all [Ty.isData, Ty.isDatass]
  unfold Ty.up
  exact cast_sumR (congrArg Sigma.fst (Ty.semsWith_data Dsl.val_fresh fs hfs)).symm _ _ y

theorem Ty.up_nil (h : (Ty.tuple []).isData = true) (x : (Ty.tuple []).den0) : Ty.up (.tuple []) h x = () := rfl

theorem Ty.up_list (t : Ty) (h : (Ty.list t).isData = true) (ht : t.isData = true) (xs : (Ty.list t).den0) :
    Ty.up (.list t) h xs = xs.map (Ty.up t ht) := by
  unfold Ty.up; exact cast_list _ _ xs

theorem Ty.up_bag (t : Ty) (h : (Ty.bag t).isData = true) (ht : t.isData = true) (xs : (Ty.bag t).den0) :
    Ty.up (.bag t) h xs = xs.map (Ty.up t ht) := by
  unfold Ty.up; exact cast_list _ _ xs

theorem cast_table_val (K K' V V' : Carrier) (hk : K = K') (hv : V = V') (e : (Carrier.table K V).1 = (Carrier.table K' V').1)
    (x : (Carrier.table K V).1) :
    (cast e x).1 = x.1.map fun p => (cast (congrArg Sigma.fst hk) p.1, cast (congrArg Sigma.fst hv) p.2) := by
  subst hk; subst hv
  simp

theorem Ty.up_table (k w : Ty) (h : (Ty.table k w).isData = true) (hk : k.isData = true) (hw : w.isData = true)
    (x : (Ty.table k w).den0) : (Ty.up (.table k w) h x).1 = x.1.map fun p => (Ty.up k hk p.1, Ty.up w hw p.2) := by
  unfold Ty.up
  exact cast_table_val _ _ _ _ (Ty.semWith_data Dsl.val_fresh k hk).symm (Ty.semWith_data Dsl.val_fresh w hw).symm _ x

theorem Ty.deq_up (t : Ty) (h : t.isData = true) (a b : t.den0) :
    (Ty.semWith Dsl.val t).2 (Ty.up t h a) (Ty.up t h b) = (Ty.semWith Dsl.base t).2 a b := by
  unfold Ty.up; exact cast_sem _ _ (Ty.semWith_data Dsl.val_fresh t h).symm a b

/-- The table a machine's instances are: key to state. -/
def MachineV.table {r e : Ty} (m : MachineV r e) : Ty := .table m.key m.state

theorem Fun.args_data {ps : List Ty} {r : Ty} (f : Fun (.fn ps r)) : (Ty.tuple ps).isData = true := by
  have := f.ht
  simp only [Ty.isData, Bool.and_eq_true] at this ⊢
  exact this.1

section
variable {r e : Ty}

theorem MachineV.key_data (m : MachineV r e) : m.key.isData = true := by
  have h := m.on.ht
  simp only [Ty.machineContext, Ty.isData, Ty.isDatas, Ty.isDatass, Bool.and_eq_true] at h
  exact h.1.1.1.2.1
theorem MachineV.state_data (m : MachineV r e) : m.state.isData = true := by
  have h := m.on.ht
  simp only [Ty.machineContext, Ty.isData, Ty.isDatas, Ty.isDatass, Bool.and_eq_true] at h
  exact h.1.1.1.2.2.1
theorem MachineV.records_data (m : MachineV r e) : r.isData = true := by
  have h := m.on.ht
  simp only [Ty.machineContext, Ty.isData, Ty.isDatas, Ty.isDatass, Bool.and_eq_true] at h
  exact h.1.1.1.1
theorem MachineV.table_data (m : MachineV r e) : m.table.isData = true := by
  simp [MachineV.table, Ty.isData, m.key_data, m.state_data]

theorem MachineV.inv_data (m : MachineV r e) : (Ty.fn [Ty.machineContext r m.key m.state] Ty.rules).isData = true :=
  m.invariants.ht

theorem MachineV.ctx_data (m : MachineV r e) : (Ty.machineContext r m.key m.state).isData = true := by
  have h := m.invariants.ht
  simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true] at h
  exact h.1.1

theorem MachineV.timer_data (m : MachineV r e) : (Ty.option (Ty.timer m.state)).isData = true := by
  simp [Ty.option, Ty.timer, Ty.isData, Ty.isDatas, Ty.isDatass, m.state_data]

theorem MachineV.next_data (m : MachineV r e) : (Ty.next m.state).isData = true := by
  simp [Ty.next, Ty.isData, Ty.isDatas, Ty.isDatass, m.state_data]

theorem MachineV.event_data (m : MachineV r e) : e.isData = true := by
  have h := m.on.ht
  simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true] at h
  exact h.1.2.1

theorem MachineV.tctx_data (m : MachineV r e) : (Ty.timerContext r m.key m.state).isData = true := by
  simp [Ty.timerContext, Ty.isData, Ty.isDatas, Ty.isDatass, m.key_data, m.state_data, m.records_data]

theorem ServiceV.records_data (v : ServiceV) : v.records.isData = true := by
  have h := v.apply.ht
  simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true] at h
  exact h.2
theorem ServiceV.event_data (v : ServiceV) : v.event.isData = true := by
  have h := v.apply.ht
  simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true] at h
  exact h.1.2.1
theorem CommandV.input_data {r e c : Ty} (x : CommandV r e c) : x.input.isData = true := by
  have h := x.accepts.ht
  simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true] at h
  exact h.1.1
theorem QueryV.input_data {r c : Ty} (q : QueryV r c) : q.input.isData = true := by
  have h := q.accepts.ht
  simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true] at h
  exact h.1.1
theorem SubscriptionV.event_data {e : Ty} (x : SubscriptionV e) : x.event.isData = true := by
  have h := x.wrap.ht
  simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true] at h
  exact h.1.1

end

end Tazuna.Ir
