import Tazuna.Smt.Machines
import Tazuna.Smt.Command
import Tazuna.Smt.Query
import Tazuna.Smt.ServiceCode

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir BuildE

structure CommandEnv (L : Layout T) (v : ServiceV T) (x : CommandV T v.data v.event v.caller) where
  code : CommandCode L x
  callers : List (Tm (L.sort v.caller))

section
variable {L : Layout T} {v : ServiceV T}
open TermTable

/-- What a command's once-built values mean in `X`: its definitions', and its callers' terms each built there and
related to its caller. -/
structure CommandEnv.Ok (X : TermTable) {x : CommandV T v.data v.event v.caller} (ce : CommandEnv L v x) : Prop where
  code : ce.code.Ok X
  callers : CallersOk x.caller_isStructureFree x.callers X ce.callers

theorem CommandEnv.Ok.le {X X' : TermTable} {x : CommandV T v.data v.event v.caller} {ce : CommandEnv L v x}
    (h : ce.Ok X) (hle : X.Le X') : ce.Ok X' := ⟨h.code.le hle, h.callers.le hle⟩

instance {x : CommandV T v.data v.event v.caller} {φ : Prop} : Stays fun X (c : CommandEnv L v x × Tm .bool) => c.1.Ok X ∧ Decides φ X c.2 :=
  ⟨fun h hle => ⟨h.1.le hle, h.2.le hle⟩⟩

def CommandEnv.of {L : Layout T} {t : TermTable} (gs : GlobalTable L t) (v : ServiceV T)
    (x : CommandV T v.data v.event v.caller) (hp : x.payload.termCoded = true) :
    BuildE t (In fun X (e : CommandEnv L v x × Tm .bool) => e.1.Ok X ∧ Decides (x.fits L.count) X e.2) :=
  bindE (CommandCode.of gs x hp) fun _ cc => bindE (callersOf x.caller_isStructureFree x.callers) fun h ks =>
  .pure (.ok ⟨(⟨cc.val.1, ks.val⟩, cc.val.2), ⟨cc.valid.1.le h, ks.valid⟩, cc.valid.2.le h⟩)

end

structure TermTys (v : ServiceV T) : Prop where
  data : v.data.termCoded = true
  event : v.event.termCoded = true
  caller : v.caller.termCoded = true
  keys : ∀ m ∈ v.machines, m.key.termCoded = true
  commands : ∀ x ∈ v.commands, x.payload.termCoded = true
  queries : ∀ q ∈ v.queries, q.payload.termCoded = true ∧ q.result.termCoded = true
  ownCommands : ∀ x ∈ v.ownCommands, x.payload.termCoded = true
  ownQueries : ∀ q ∈ v.ownQueries, q.payload.termCoded = true ∧ q.result.termCoded = true
  subscriptions : ∀ s ∈ v.subscriptions, s.event.termCoded = true
  shapes : ∀ sh ∈ shapes v, sh.payload.termCoded = true ∧ sh.result.termCoded = true

/-- A deadline's functions, each defined once. -/
structure DeadlineCode (L : Layout T) {d e : Ty} (deadline : DeadlineV T Nat d e) where
  after : HandlerDef L [e] .bool
  then_ : HandlerDef L [e, e] .bool
  at_ : HandlerDef L [d, e] (.option (.point .ms))

section
variable {L : Layout T} {v : ServiceV T}
open TermTable

/-- What a deadline's definitions built in `X` mean: each its function's. -/
structure DeadlineCode.Ok (X : TermTable) {d e : Ty} {deadline : DeadlineV T Nat d e} (dc : DeadlineCode L deadline) : Prop where
  after : HandlerDef.Ok X deadline.after.toClosure dc.after
  then_ : HandlerDef.Ok X deadline.then_.toClosure dc.then_
  at_ : HandlerDef.Ok X deadline.at_.toClosure dc.at_

theorem DeadlineCode.Ok.le {X X' : TermTable} {d e : Ty} {deadline : DeadlineV T Nat d e} {dc : DeadlineCode L deadline}
    (h : dc.Ok X) (hle : X.Le X') : dc.Ok X' := ⟨h.after.le hle, h.then_.le hle, h.at_.le hle⟩

instance {d e : Ty} {deadline : DeadlineV T Nat d e} : Stays fun X (dc : DeadlineCode L deadline) => dc.Ok X := ⟨.le⟩

def DeadlineCode.of {t : TermTable} (gs : GlobalTable L t) {d e : Ty} (hd : d.termCoded = true)
    (he : e.termCoded = true) (deadline : DeadlineV T Nat d e) :
    Report t (In fun X (dc : DeadlineCode L deadline) => dc.Ok X) :=
  ((Report.one (deadline.after.define gs (by simp [he]) rfl)).both fun h => .one (deadline.then_.define (gs.lift h) (by simp [he]) rfl)).both
    (fun h => .one (deadline.at_.define (gs.lift h) (by simp [hd, he]) rfl))
  |>.map (fun ((a, t), x) => ⟨a, t, x⟩) fun h => ⟨h.1.1, h.1.2, h.2⟩

end

/-- The service's handlers outside its machines, each defined once from its closure: a question reads their codes here,
so a service's question set encodes each handler once. -/
structure HandlerCodes (L : Layout T) (v : ServiceV T) where
  service : ServiceCode L v
  commands : PerItem (fun x => CommandEnv L v x × Tm .bool) v.commands
  queries : PerItem (fun q => QueryEnv L q × Tm .bool) v.queries
  ownCommands : PerItem (fun x => CommandCode L x × Tm .bool) v.ownCommands
  ownQueries : PerItem (fun q => QueryCode L q × Tm .bool) v.ownQueries
  wraps : PerItem (fun s => HandlerDef L [s.event] v.event) v.subscriptions
  reactions : PerItem (ReactionDef L) v.reactions
  deadlines : PerItem (DeadlineCode L) v.deadlines

section
variable {L : Layout T} {v : ServiceV T}
open TermTable

/-- What the service's handlers outside its machines, built in `X`, mean: each its function's, each condition valid
there and exact for its fittings. -/
structure HandlerCodes.Ok (X : TermTable) (hc : HandlerCodes L v) : Prop where
  service : hc.service.Ok X
  commands : ∀ p ∈ hc.commands.toSigma, p.2.1.Ok X ∧ Decides (p.1.fits L.count) X p.2.2
  queries : ∀ p ∈ hc.queries.toSigma, p.2.1.Ok X ∧ Decides (p.1.fits L.count) X p.2.2
  ownCommands : ∀ p ∈ hc.ownCommands.toSigma, p.2.1.Ok X ∧ Decides (p.1.fits L.count) X p.2.2
  ownQueries : ∀ p ∈ hc.ownQueries.toSigma, p.2.1.Ok X ∧ Decides (p.1.fits L.count) X p.2.2
  wraps : ∀ p ∈ hc.wraps.toSigma, HandlerDef.Ok X p.1.wrap.toClosure p.2
  reactions : ∀ p ∈ hc.reactions.toSigma, HandlerDef.Ok X p.1.react.toClosure p.2
  deadlines : ∀ p ∈ hc.deadlines.toSigma, p.2.Ok X

theorem HandlerCodes.Ok.le {X X' : TermTable} {hc : HandlerCodes L v} (h : hc.Ok X) (hle : X.Le X') : hc.Ok X' :=
  ⟨h.service.le hle, fun p hp => (h.commands p hp).imp (·.le hle) (·.le hle), fun p hp => (h.queries p hp).imp (·.le hle) (·.le hle),
    fun p hp => (h.ownCommands p hp).imp (·.le hle) (·.le hle), fun p hp => (h.ownQueries p hp).imp (·.le hle) (·.le hle),
    fun p hp => (h.wraps p hp).le hle, fun p hp => (h.reactions p hp).le hle,
    fun p hp => (h.deadlines p hp).le hle⟩

instance : Stays fun X (hc : HandlerCodes L v) => hc.Ok X := ⟨.le⟩

/-- Each handler defined, or the gap of each one whose body has no terms, in the order the service lists them: check's
lines, whether or not a question calls the handler. -/
def HandlerCodes.of {t : TermTable} (gs : GlobalTable L t) (v : ServiceV T) (tys : TermTys v) :
    Report t (In fun X (hc : HandlerCodes L v) => hc.Ok X) :=
  (((((((Report.one (ServiceCode.of gs v tys.data tys.event)).both
    fun h0 => .ofMemAll (P := fun X x (c : CommandEnv L v x × Tm .bool) => c.1.Ok X ∧ Decides (x.fits L.count) X c.2)
      fun h x hx => .one (CommandEnv.of (gs.lift (h0.trans h)) v x (tys.commands x hx))).both
    fun h0 => .ofMemAll (P := fun X q (c : QueryEnv L q × Tm .bool) => c.1.Ok X ∧ Decides (q.fits L.count) X c.2)
      fun h q hq => .one (QueryEnv.of (gs.lift (h0.trans h)) q (tys.queries q hq))).both
    fun h0 => .ofMemAll (P := fun X x (c : CommandCode L x × Tm .bool) => c.1.Ok X ∧ Decides (x.fits L.count) X c.2)
      fun h x hx => .one (CommandCode.of (gs.lift (h0.trans h)) x (tys.ownCommands x hx))).both
    fun h0 => .ofMemAll (P := fun X q (c : QueryCode L q × Tm .bool) => c.1.Ok X ∧ Decides (q.fits L.count) X c.2)
      fun h q hq => .one (QueryCode.of (gs.lift (h0.trans h)) q (tys.ownQueries q hq))).both
    fun h0 => .ofMemAll (P := fun X (s : SubscriptionV T String v.event) (d : HandlerDef L [s.event] v.event) => HandlerDef.Ok X s.wrap.toClosure d)
      fun h s hs => .one (s.wrap.define (gs.lift (h0.trans h)) (by simp [tys.subscriptions s hs]) tys.event)).both
    fun h0 => .ofMemAll (P := fun X x (d : ReactionDef L x) => HandlerDef.Ok X x.react.toClosure d)
      fun h x _ => .one (x.react.define (gs.lift (h0.trans h)) (by simp only [List.all_cons, List.all_nil, tys.event, Bool.and_true]; rfl) rfl)).both
    (fun h0 => .ofMemAll (P := fun X x (d : DeadlineCode L x) => d.Ok X)
      fun h deadline _ => DeadlineCode.of (gs.lift (h0.trans h)) tys.data tys.event deadline)
  |>.map (fun (((((((s, cs), qs), ocs), oqs), ws), rs), ds) => ⟨s, cs, qs, ocs, oqs, ws, rs, ds⟩)
    fun h => ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

end

end Tazuna.Smt
