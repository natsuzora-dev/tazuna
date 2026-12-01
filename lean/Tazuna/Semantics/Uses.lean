import Tazuna.Semantics.Step

/-! What a program's expressions use: the kept functions they write (`Expr.sites`), the handles they make
(`Expr.handles`) and the sends they make (`Expr.sends`), each gathered through called globals by one fold
(`Expr.uses`, over a `Collect`), and the kept functions a service's step starts from (`rootFuns`), whose uses are
everything the step can run. -/

namespace Tazuna.Ir

section
variable {G : List Ty}

mutual
/-- The handles an expression makes, nested functions included. -/
def Expr.handles {Γ : List Ty} {t : Ty} : Expr G Γ t → List HandleSite
  | .int _ | .str _ | .bool _ | .var _ | .global _ => []
  -- A handle built-in passed as a value names whatever its caller gives it, which check cannot see.
  | .prim p ts _ => (handleOf p ts none).toList
  | .ctor _ es | .tuple es => Exprs.handles es
  | .field _ _ _ e | .index e _ | .not e | .neg e | .lam e => Expr.handles e
  | .update e p => Expr.handles e ++ Patch.handles p
  | .call f args => match handleAt f args with
    | some h => h :: Exprs.handles args
    | none => Expr.handles f ++ Exprs.handles args
  | .let_ e body | .bin _ e body => Expr.handles e ++ Expr.handles body
  | .case e cs _ => Expr.handles e ++ Clauses.handles cs
  | .list items => Items.handles items
  | .close _ env _ _ body | .closeEffect _ env _ _ _ body => Exprs.handles env ++ Expr.handles body
def Exprs.handles {Γ ts : List Ty} : Exprs G Γ ts → List HandleSite
  | .nil => []
  | .cons e es => Expr.handles e ++ Exprs.handles es
def Items.handles {Γ : List Ty} {t : Ty} : Items G Γ t → List HandleSite
  | .nil => []
  | .cons e es => Expr.handles e ++ Items.handles es
def Patch.handles {Γ ts : List Ty} : Patch G Γ ts → List HandleSite
  | .nil => []
  | .keep rest => Patch.handles rest
  | .set e rest => Expr.handles e ++ Patch.handles rest
def Clauses.handles {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses G Γ t r sh ne → List HandleSite
  | .nil => []
  | .cons _ body rest => Expr.handles body ++ Clauses.handles rest
  | .guarded _ g body rest => Expr.handles g ++ Expr.handles body ++ Clauses.handles rest
end

end

section
variable {G : List Ty} (D : Defs G)

mutual
/-- The kept functions an expression writes, nested ones included, each over the definitions `D`. -/
def Expr.sites {Γ : List Ty} {t : Ty} : Expr G Γ t → List AnySite
  | .int _ | .str _ | .var _ | .global _ | .prim .. | .bool _ => []
  | .ctor _ es | .tuple es => Exprs.sites es
  | .field _ _ _ e | .index e _ | .not e | .neg e | .lam e => Expr.sites e
  | .update e p => Expr.sites e ++ Patch.sites p
  | .call f args => Expr.sites f ++ Exprs.sites args
  | .let_ e body | .bin _ e body => Expr.sites e ++ Expr.sites body
  | .case e cs _ => Expr.sites e ++ Clauses.sites cs
  | .list items => Items.sites items
  | @Expr.close _ _ Γ' t' site env hΓ _ body => ⟨Γ', t', ⟨site, G, D, hΓ, body⟩⟩ :: Exprs.sites env ++ Expr.sites body
  | @Expr.closeEffect _ _ Γ' ps r site env hΓ _ _ body =>
    ⟨Γ', .fn ps r, ⟨site, G, D, hΓ, body⟩⟩ :: Exprs.sites env ++ Expr.sites body
def Exprs.sites {Γ ts : List Ty} : Exprs G Γ ts → List AnySite
  | .nil => []
  | .cons e es => Expr.sites e ++ Exprs.sites es
def Items.sites {Γ : List Ty} {t : Ty} : Items G Γ t → List AnySite
  | .nil => []
  | .cons e es => Expr.sites e ++ Items.sites es
def Patch.sites {Γ ts : List Ty} : Patch G Γ ts → List AnySite
  | .nil => []
  | .keep rest => Patch.sites rest
  | .set e rest => Expr.sites e ++ Patch.sites rest
def Clauses.sites {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses G Γ t r sh ne → List AnySite
  | .nil => []
  | .cons _ body rest => Expr.sites body ++ Clauses.sites rest
  | .guarded _ g body rest => Expr.sites g ++ Expr.sites body ++ Clauses.sites rest
end

end

section
variable {G : List Ty}

mutual
/-- The globals an expression reads, by position from the innermost, nested functions included. -/
def Expr.globals {Γ : List Ty} {t : Ty} : Expr G Γ t → List Nat
  | .int _ | .str _ | .var _ | .prim .. | .bool _ => []
  | .global v => [v.idx]
  | .ctor _ es | .tuple es => Exprs.globals es
  | .field _ _ _ e | .index e _ | .not e | .neg e | .lam e => Expr.globals e
  | .update e p => Expr.globals e ++ Patch.globals p
  | .call f args => Expr.globals f ++ Exprs.globals args
  | .let_ e body | .bin _ e body => Expr.globals e ++ Expr.globals body
  | .case e cs _ => Expr.globals e ++ Clauses.globals cs
  | .list items => Items.globals items
  | .close _ env _ _ body | .closeEffect _ env _ _ _ body => Exprs.globals env ++ Expr.globals body
def Exprs.globals {Γ ts : List Ty} : Exprs G Γ ts → List Nat
  | .nil => []
  | .cons e es => Expr.globals e ++ Exprs.globals es
def Items.globals {Γ : List Ty} {t : Ty} : Items G Γ t → List Nat
  | .nil => []
  | .cons e es => Expr.globals e ++ Items.globals es
def Patch.globals {Γ ts : List Ty} : Patch G Γ ts → List Nat
  | .nil => []
  | .keep rest => Patch.globals rest
  | .set e rest => Expr.globals e ++ Patch.globals rest
def Clauses.globals {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses G Γ t r sh ne → List Nat
  | .nil => []
  | .cons _ body rest => Expr.globals body ++ Clauses.globals rest
  | .guarded _ g body rest => Expr.globals g ++ Expr.globals body ++ Clauses.globals rest
end

end

/-- What an expression collects of its own source (`f`), its sites, handles or sends, over the definitions `D`. -/
abbrev Collect (α : Type) := {G Γ : List Ty} → {t : Ty} → Defs G → Expr G Γ t → List α

-- A global's position is below the table's length, so the empty list is never read.
set_option linter.tazuna.silentDefault false in
/-- What `f` collects of an expression and, by the table `tbl` of each global's, of every global it reads. -/
def Expr.usesWith {α : Type} (f : Collect α) {G Γ : List Ty} {t : Ty} (D : Defs G) (tbl : List (List α))
    (e : Expr G Γ t) : List α :=
  f D e ++ e.globals.flatMap fun i => tbl.getD i []

/-- For each global, innermost first, what `f` collects of it and of every global it reads, transitively: the kept
functions, handles or sends its value can hold or make. -/
def Defs.uses {α : Type} (f : Collect α) : {G : List Ty} → Defs G → List (List α)
  | [], .nil => []
  | _ :: _, .snoc defs _ body => body.usesWith f defs (defs.uses f) :: defs.uses f

-- A global's position is below the table's length, so the empty list is never read.
set_option linter.tazuna.silentDefault false in
/-- What `f` collects of the global at position `i` and of every global it reads. -/
def Defs.usesAt {α : Type} (f : Collect α) {G : List Ty} (D : Defs G) (i : Nat) : List α := (D.uses f).getD i []

/-- What `f` collects of an expression and of every global it reads, transitively. -/
def Expr.uses {α : Type} (f : Collect α) {G Γ : List Ty} {t : Ty} (D : Defs G) (e : Expr G Γ t) : List α :=
  e.usesWith f D (D.uses f)

/-- What `f` collects of every global. -/
def Defs.collect {α : Type} (f : Collect α) : {G : List Ty} → Defs G → List α
  | [], .nil => []
  | _ :: _, .snoc defs _ body => defs.collect f ++ f defs body

/-- The kept functions an expression writes. -/
def sitesC : Collect AnySite := fun D e => e.sites D

/-- The handles an expression makes. -/
def handlesC : Collect HandleSite := fun _ e => e.handles

/-- Every kept function a program writes: each global's, over the definitions before it, as `Defs.eval` evaluates
it. -/
abbrev Defs.sites {G : List Ty} (D : Defs G) : List AnySite := D.collect sitesC

/-- Every handle a program makes. -/
abbrev Defs.handles {G : List Ty} (D : Defs G) : List HandleSite := D.collect handlesC

/-- An own command or query a call sends: the handles its first argument can make, when that argument calls a global
with no arguments (`none`: any of the function's), and the site of its `on_answer`, when written in place (`none`: any
of its type). The encoder codes a send by the handle's name and that site, so these bound its own kinds. -/
structure SendSite where
  handles : Option (List HandleSite)
  site : Option SiteId

/-- The global a call of no arguments calls. -/
def Expr.globalCall? {G Γ : List Ty} {t : Ty} : Expr G Γ t → Option Nat
  | .call (.global v) .nil => some v.idx
  | _ => none

/-- The site of a kept function written in place. -/
def Expr.closeSite? {G Γ : List Ty} {t : Ty} : Expr G Γ t → Option SiteId
  | .close site .. => some site
  | _ => none

/-- The global the `k`th expression calls with no arguments. -/
def Exprs.globalCallAt? {G Γ : List Ty} : {ts : List Ty} → Exprs G Γ ts → Nat → Option Nat
  | _, .nil, _ => none
  | _, .cons e _, 0 => e.globalCall?
  | _, .cons _ es, k + 1 => es.globalCallAt? k

/-- The site of the `k`th expression, a kept function written in place. -/
def Exprs.closeSiteAt? {G Γ : List Ty} : {ts : List Ty} → Exprs G Γ ts → Nat → Option SiteId
  | _, .nil, _ => none
  | _, .cons e _, 0 => e.closeSite?
  | _, .cons _ es, k + 1 => es.closeSiteAt? k

def Prim.sends : Prim → Bool
  | .sendCommand | .sendQuery => true
  | _ => false

/-- Whether the function is `send_command` or `send_query`. -/
def sendPrim {G Γ ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r)) : Bool :=
  match f with
  | .prim p _ _ => p.sends
  | _ => false

/-- What a call sends, when it calls `send_command` or `send_query`: the command or query is its first argument, the
`on_answer` its third. -/
def sendAt {G Γ ps : List Ty} {r : Ty} (D : Defs G) (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps) :
    Option SendSite :=
  if sendPrim f then some ⟨(args.globalCallAt? 0).map (D.usesAt handlesC), args.closeSiteAt? 2⟩ else none

section
variable {G : List Ty} (D : Defs G)

mutual
/-- The own commands and queries an expression sends, nested functions included. A send built-in passed as a value
sends whatever its caller gives it. -/
def Expr.sends {Γ : List Ty} {t : Ty} : Expr G Γ t → List SendSite
  | .int _ | .str _ | .var _ | .global _ | .bool _ => []
  | .prim p _ _ => if p.sends then [⟨none, none⟩] else []
  | .ctor _ es | .tuple es => Exprs.sends es
  | .field _ _ _ e | .index e _ | .not e | .neg e | .lam e => Expr.sends e
  | .update e p => Expr.sends e ++ Patch.sends p
  | .call f args => match sendAt D f args with
    | some w => w :: Exprs.sends args
    | none => Expr.sends f ++ Exprs.sends args
  | .let_ e body | .bin _ e body => Expr.sends e ++ Expr.sends body
  | .case e cs _ => Expr.sends e ++ Clauses.sends cs
  | .list items => Items.sends items
  | .close _ env _ _ body | .closeEffect _ env _ _ _ body => Exprs.sends env ++ Expr.sends body
def Exprs.sends {Γ ts : List Ty} : Exprs G Γ ts → List SendSite
  | .nil => []
  | .cons e es => Expr.sends e ++ Exprs.sends es
def Items.sends {Γ : List Ty} {t : Ty} : Items G Γ t → List SendSite
  | .nil => []
  | .cons e es => Expr.sends e ++ Items.sends es
def Patch.sends {Γ ts : List Ty} : Patch G Γ ts → List SendSite
  | .nil => []
  | .keep rest => Patch.sends rest
  | .set e rest => Expr.sends e ++ Patch.sends rest
def Clauses.sends {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses G Γ t r sh ne → List SendSite
  | .nil => []
  | .cons _ body rest => Expr.sends body ++ Clauses.sends rest
  | .guarded _ g body rest => Expr.sends g ++ Expr.sends body ++ Clauses.sends rest
end

end

/-- The own commands and queries an expression sends. -/
def sendsC : Collect SendSite := fun D e => e.sends D

theorem Defs.uses_sub {α : Type} (f : Collect α) : {G : List Ty} → (D : Defs G) → (i : Nat) →
    ∀ x ∈ D.usesAt f i, x ∈ D.collect f
  | [], .nil, _, x, h => by simp [Defs.usesAt, Defs.uses] at h
  | _ :: _, .snoc defs _ body, 0, x, h => by
    simp only [Defs.usesAt, Defs.uses, List.getD_cons_zero, Expr.usesWith, List.mem_append, List.mem_flatMap] at h
    simp only [Defs.collect, List.mem_append]
    rcases h with h | ⟨j, -, h⟩
    · exact .inr h
    · exact .inl (Defs.uses_sub f defs j x h)
  | _ :: _, .snoc defs _ _, i + 1, x, h => by
    simp only [Defs.usesAt, Defs.uses, List.getD_cons_succ] at h
    simp only [Defs.collect, List.mem_append]
    exact .inl (Defs.uses_sub f defs i x h)

/-- A kept function of any type. -/
abbrev AnyClosure := (t : Ty) × Closure t

/-- The kept function with its type. -/
abbrev Closure.any {t : Ty} (f : Closure t) : AnyClosure := ⟨t, f⟩

/-- What `c` collects of a kept function's source and of every global it reads, transitively: the kept functions its
values can hold (`sitesC`), the handles it makes (`handlesC`) or the sends it runs (`sendsC`). -/
def Closure.uses {α : Type} (c : Collect α) {t : Ty} (f : Closure t) : List α := f.source.body.uses c f.source.defs

/-- Each function a step of the service runs, each response function a run's goal applies and each create's table
function: every kept function of the service (`rootFuns_eq`). A site such a function uses (a pending
request's `on_answer`, an own command's) uses no more (`Expr.uses_closed`), so these are all the codes a script
meets. -/
def rootFuns (v : ServiceV) : List AnyClosure :=
  [v.apply.any, v.invariants.any] ++
    v.commands.flatMap (fun x => [x.accepts.any, x.decide.any, x.ensures.any]) ++
    v.queries.flatMap (fun q => [q.accepts.any, q.resolve.any]) ++
    v.machines.flatMap (fun m =>
      [m.instances.any, m.on.any] ++ m.timer.toList.map (·.due.any) ++ [m.invariants.any, m.effect.any]) ++
    v.reactions.map (·.react.any) ++ v.subscribes.map (·.wrap.any) ++
    v.responses.flatMap (fun r => [r.after.any, r.then_.any, r.deadline.any])

/-- Every kept function of a service, by field. Each structure is matched whole, so a field added to one of them stops
this from compiling until it is listed or matched as `_`; `rootFuns_eq` then holds only once `rootFuns` reads it too.
`_` marks a field that holds no function a script runs: data, names and types; `declares` and `declared` hold the
commands and queries the service lists and the externals' declarations, whose functions a step reaches through the
program's sites; `scenarios` run in `test` alone. -/
def keptFuns : ServiceV → List AnyClosure
  | ⟨⟨_name, _records, _event, _caller, _init, apply, subscribes, _declares, commands, queries, _sources, machines,
      reactions, invariants, responses, _cascade, _scenarios⟩, _declared⟩ =>
    [apply.any, invariants.any] ++
      commands.flatMap (fun (⟨_name, _input, _rejection, _callers, accepts, decide, ensures⟩ : CommandV _records _event _caller) =>
        [accepts.any, decide.any, ensures.any]) ++
      queries.flatMap (fun (⟨_name, _input, _output, _callers, accepts, resolve⟩ : QueryV _records _caller) =>
        [accepts.any, resolve.any]) ++
      machines.flatMap (fun (⟨_name, _key, _state, instances, _initial, on, timer, effect, invariants⟩ :
          MachineV _records _event) =>
        [instances.any, on.any] ++ timer.toList.map (fun (⟨due, _firing⟩ : TimerV _ _ _) => due.any) ++
          [invariants.any, effect.any]) ++
      reactions.map (fun (⟨_name, react⟩ : ReactionV _records _event) => react.any) ++
      subscribes.map (fun (⟨⟨_name, _sourceEvent, wrap⟩, _source⟩ : SubscriptionV _event) => wrap.any) ++
      responses.flatMap (fun (⟨_name, after, then_, _within, deadline⟩ : ResponseV _records _event) =>
        [after.any, then_.any, deadline.any])

/-- `rootFuns` reads every kept function of the service. -/
theorem rootFuns_eq (v : ServiceV) : rootFuns v = keptFuns v := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _⟩ := v
  rfl

/-- The handles of `H` a send can make. -/
def SendSite.handlesIn (w : SendSite) (H : List HandleSite) : List HandleSite :=
  match w.handles with
  | some hs => hs
  | none => H

/-- The sends a function of the step can run: its own, and those of each kept function it uses that an answer or an
own command's result can reach: one whose function is data, as an `on_answer` is. -/
def rootSends (r : AnyClosure) : List SendSite :=
  r.2.uses sendsC ++ (dataSites (r.2.uses sitesC)).flatMap fun s => s.2.2.body.uses sendsC s.2.2.defs

/-- The handles the service's own sends can name: each send's own, or for a send whose handle is no global called in
place, every handle of the function it is in. Every own effect of the service names one of these. -/
def ServiceV.sentHandles (v : ServiceV) : List HandleSite :=
  (rootFuns v).flatMap fun r =>
    let hs := r.2.uses handlesC
    (rootSends r).flatMap (·.handlesIn hs)

/-- The handles the service's own sends name for certain: each send whose handle is a global called in place that
makes exactly one handle. -/
def ServiceV.definiteSends (v : ServiceV) : List HandleSite :=
  (rootFuns v).flatMap fun r => (rootSends r).filterMap fun w => match w.handles with
    | some [h] => some h
    | _ => none

/-- Whether a handle names the command, by the name and types an own effect of it carries. -/
def _root_.Tazuna.Ir.CommandV.namedBy {r e c : Ty} (x : CommandV r e c) (h : HandleSite) : Bool :=
  match h with
  | .command n _ _ _ i j => n == some x.name && (Ty.same i x.input).isSome && (Ty.same j x.rejection).isSome
  | _ => false

/-- Whether a handle names the query, by the name and types an own effect of it carries. -/
def _root_.Tazuna.Ir.QueryV.namedBy {r c : Ty} (x : QueryV r c) (h : HandleSite) : Bool :=
  match h with
  | .query n _ _ i o => n == some x.name && (Ty.same i x.input).isSome && (Ty.same o x.output).isSome
  | _ => false

/-- The findings of `Illegal.callers` for a service: `Own` listed exactly when one of its sends may name the request,
read on `sentHandles` (every handle a send may name, so a request it lacks is never sent) and `definiteSends` (the
handles a send names for certain). -/
def ServiceV.callerRules (v : ServiceV) : List (Illegal × String) :=
  let rule (kind name : String) (callers : List (Ty.origin v.caller).den0) (named : HandleSite → Bool) :=
    let own := callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 Step.own)
    if callers.isEmpty then
      [(Illegal.callers, s!"{v.name}.{name}: callers is empty, so nothing may run the {kind}; list Outside for each outside caller that may send it, and Own if the service sends it")]
    else if own && !v.sentHandles.any named then
      [(Illegal.callers, s!"{v.name}.{name} lists Own, but nothing in {v.name} sends it; remove Own")]
    else if !own && v.definiteSends.any named then
      [(Illegal.callers, s!"{v.name} sends the {kind} {name}, whose callers lack Own; add Own to its callers")]
    else []
  v.commands.flatMap (fun x => rule "command" x.name x.callers x.namedBy) ++
    v.queries.flatMap fun q => rule "query" q.name q.callers q.namedBy

end Tazuna.Ir
