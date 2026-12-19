import Tazuna.Smt.Machines
import Tazuna.Smt.Command
import Tazuna.Smt.Query
import Tazuna.Smt.ServiceCode

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure CommandEnv (L : Layout) (v : ServiceV T) (x : CommandV T v.data v.event v.caller) where
  code : CommandCode L x
  callers : List (Tm (L.sort v.caller))

def CommandEnv.of (L : Layout) (v : ServiceV T) (x : CommandV T v.data v.event v.caller) (hp : x.payload.termCoded = true) :
    EncM (CommandEnv L v x × Tm .bool) := do
  let (cc, cx) ← CommandCode.of L x hp
  let ks ← ((← needB (.unencodable (.slots v.caller)) (callerTerms (T := T) L x.caller_isStructureFree x.callers)) : B _)
  pure (⟨cc, ks⟩, cx)

section
variable {L : Layout} {v : ServiceV T}
open TermTable

/-- What a command's once-built values mean in `X`: its definitions', and its callers' terms each built there and
related to its caller. -/
def CommandEnv.Ok (X : TermTable) {x : CommandV T v.data v.event v.caller} (ce : CommandEnv L v x) : Prop :=
  ce.code.Ok X ∧ (∀ k ∈ ce.callers, k.Valid X) ∧
    ∀ M, Forall2 (fun c k => RelV (T := T) L v.caller (Ty.up _ x.caller_isStructureFree c) (X.den M k.id)) x.callers
      ce.callers

theorem CommandEnv.Ok.le {X X' : TermTable} {x : CommandV T v.data v.event v.caller} {ce : CommandEnv L v x}
    (h : ce.Ok X) (hle : X.Le X') : ce.Ok X' :=
  ⟨h.1.le hle, fun k hk => (h.2.1 k hk).le hle, fun M => forall2_imp_mem (fun _ _ _ hk hr => by
    rw [TermTable.den_le hle M (h.2.1 _ hk).1]; exact hr) (h.2.2 M)⟩

theorem CommandEnv.of_made (x : CommandV T v.data v.event v.caller) (hp : x.payload.termCoded = true)
    (st : TermTable) :
    MadeOk st ((CommandEnv.of L v x hp).run st) fun X a => a.1.Ok X ∧ a.2.Valid X ∧ ∀ M, (X.Holds M a.2 ↔
      RuleV.fits L.count x.validates ∧ (x.decide.fits L.count).1 ∧ RuleV.fits L.count x.ensures) := by
  simp only [CommandEnv.of]
  refine MadeOk.bind (CommandCode.of_made x hp st) fun ccx st1 h1 hcc => ?_
  obtain ⟨cc, cx⟩ := ccx
  refine MadeOk.bind (MadeOk.needB (P := fun _ b => callerTerms (T := T) L x.caller_isStructureFree x.callers = some b)
    fun b hb _ _ => hb) fun bks st2 h2 hb => ?_
  refine MadeOk.bind (MadeOk.ofB (callerTerms_made x.caller_isStructureFree (hb _ (TermTable.Le.refl _))))
    fun ks st3 h3 hks => MadeOk.pure fun X hX => ?_
  have hc1 := hcc X (h2.trans (h3.trans hX))
  exact ⟨⟨hc1.1, (hks X hX).1, (hks X hX).2⟩, hc1.2.1, hc1.2.2⟩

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
structure DeadlineCode (L : Layout) {d e : Ty} (hd : d.termCoded = true) (he : e.termCoded = true)
    (deadline : DeadlineV T Nat d e) where
  after : DefOf (deadline.after.define L (by simp [he]) rfl)
  then_ : DefOf (deadline.then_.define L (by simp [he]) rfl)
  at_ : DefOf (deadline.at_.define L (by simp [hd, he]) rfl)

def DeadlineCode.of (L : Layout) {d e : Ty} (hd : d.termCoded = true) (he : e.termCoded = true)
    (deadline : DeadlineV T Nat d e) : B (Except (List EncodeGaps) (DeadlineCode L hd he deadline)) := do
  let r ← bothAll (bothAll (singleB (deadline.after.define L (by simp [he]) rfl))
    (singleB (deadline.then_.define L (by simp [he]) rfl))) (singleB (deadline.at_.define L (by simp [hd, he]) rfl))
  pure ((fun ((a, t), x) => ⟨a, t, x⟩) <$> r)

/-- The service's handlers outside its machines, each defined once from its closure: a question reads their codes here,
so a service's question set encodes each handler once. -/
structure HandlerCodes (L : Layout) (v : ServiceV T) (tys : TermTys v) where
  service : DefOf (ServiceCode.of L v tys.data tys.event)
  commands : PerItem (fun x => Σ' h : x.payload.termCoded = true, DefOf (CommandEnv.of L v x h)) v.commands
  queries : PerItem (fun q => Σ' h : q.payload.termCoded = true ∧ q.result.termCoded = true, DefOf (QueryEnv.of L q h))
    v.queries
  ownCommands : PerItem (fun x => Σ' h : x.payload.termCoded = true, DefOf (CommandCode.of L x h)) v.ownCommands
  ownQueries : PerItem (fun q => Σ' h : q.payload.termCoded = true ∧ q.result.termCoded = true, DefOf (QueryCode.of L q h))
    v.ownQueries
  wraps : PerItem (fun s => Σ' h : s.event.termCoded = true, DefOf (s.wrap.define L (by simp [h]) tys.event)) v.subscriptions
  reactions : PerItem (ReactionDef L tys.event) v.reactions
  deadlines : PerItem (DeadlineCode L tys.data tys.event) v.deadlines

/-- Each handler defined, or the gap of each one whose body has no terms, in the order the service lists them: check's
lines, whether or not a question calls the handler. -/
def HandlerCodes.of (L : Layout) (v : ServiceV T) (tys : TermTys v) : B (Except (List EncodeGaps) (HandlerCodes L v tys)) := do
  let r ← bothAll (bothAll (bothAll (bothAll (bothAll (bothAll (bothAll (singleB (ServiceCode.of L v tys.data tys.event))
      (PerItem.ofMemAllB fun x h => do pure ((⟨tys.commands x h, ·⟩) <$> (← singleB (CommandEnv.of L v x (tys.commands x h))))))
      (PerItem.ofMemAllB fun q h => do pure ((⟨tys.queries q h, ·⟩) <$> (← singleB (QueryEnv.of L q (tys.queries q h))))))
      (PerItem.ofMemAllB fun x h => do pure ((⟨tys.ownCommands x h, ·⟩) <$> (← singleB (CommandCode.of L x (tys.ownCommands x h))))))
      (PerItem.ofMemAllB fun q h => do pure ((⟨tys.ownQueries q h, ·⟩) <$> (← singleB (QueryCode.of L q (tys.ownQueries q h))))))
      (PerItem.ofMemAllB fun s h => do pure ((⟨tys.subscriptions s h, ·⟩) <$>
        (← singleB (s.wrap.define L (by simp [tys.subscriptions s h]) tys.event)))))
      (PerItem.ofMemAllB fun x _ => singleB (x.react.define L (by simp only [List.all_cons, List.all_nil, tys.event, Bool.and_true]; rfl) rfl)))
      (PerItem.ofMemAllB fun deadline _ => DeadlineCode.of L tys.data tys.event deadline)
  pure ((fun (((((((s, cs), qs), ocs), oqs), ws), rs), ds) => ⟨s, cs, qs, ocs, oqs, ws, rs, ds⟩) <$> r)

section
variable {L : Layout} {v : ServiceV T}
open TermTable

/-- What a deadline's definitions built in `X` mean: each its function's. -/
def DeadlineCode.Ok (X : TermTable) {d e : Ty} {hd : d.termCoded = true} {he : e.termCoded = true}
    {deadline : DeadlineV T Nat d e} (dc : DeadlineCode L hd he deadline) : Prop :=
  HandlerDef.Ok X deadline.after.toClosure dc.after ∧ HandlerDef.Ok X deadline.then_.toClosure dc.then_ ∧
    HandlerDef.Ok X deadline.at_.toClosure dc.at_

theorem DeadlineCode.Ok.le {X X' : TermTable} {d e : Ty} {hd : d.termCoded = true} {he : e.termCoded = true}
    {deadline : DeadlineV T Nat d e} {dc : DeadlineCode L hd he deadline} (h : dc.Ok X) (hle : X.Le X') : dc.Ok X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.le hle⟩

theorem DeadlineCode.of_made {d e : Ty} (hd : d.termCoded = true) (he : e.termCoded = true)
    (deadline : DeadlineV T Nat d e) (st : TermTable) :
    MadeAll st (DeadlineCode.of L hd he deadline st) fun X dc => dc.Ok X := by
  simp only [DeadlineCode.of]
  exact MadeAll.map ((MadeAll.bothAll (MadeAll.bothAll
    (MadeAll.singleB (deadline.after.toClosure.define_made _ rfl st))
    fun st' _ => MadeAll.singleB (deadline.then_.toClosure.define_made _ rfl st'))
    fun st' _ => MadeAll.singleB (deadline.at_.toClosure.define_made _ rfl st')).mono fun _ _ _ h =>
      ⟨h.1.1, h.1.2, h.2⟩)

/-- What the service's handlers outside its machines, built in `X`, mean: each its function's, each condition valid
there and exact for its fittings. -/
def HandlerCodes.Ok (X : TermTable) {tys : TermTys v} (hc : HandlerCodes L v tys) : Prop :=
  hc.service.Ok X ∧
  (∀ p ∈ hc.commands.toSigma, p.2.2.1.Ok X ∧ p.2.2.2.Valid X ∧ ∀ M, (X.Holds M p.2.2.2 ↔
    RuleV.fits L.count p.1.validates ∧ (p.1.decide.fits L.count).1 ∧ RuleV.fits L.count p.1.ensures)) ∧
  (∀ p ∈ hc.queries.toSigma, p.2.2.1.Ok X ∧ p.2.2.2.Valid X ∧ ∀ M, (X.Holds M p.2.2.2 ↔
    RuleV.fits L.count p.1.validates ∧ (p.1.resolve.fits L.count).1)) ∧
  (∀ p ∈ hc.ownCommands.toSigma, p.2.2.1.Ok X ∧ p.2.2.2.Valid X ∧ ∀ M, (X.Holds M p.2.2.2 ↔
    RuleV.fits L.count p.1.validates ∧ (p.1.decide.fits L.count).1 ∧ RuleV.fits L.count p.1.ensures)) ∧
  (∀ p ∈ hc.ownQueries.toSigma, p.2.2.1.Ok X ∧ p.2.2.2.Valid X ∧ ∀ M, (X.Holds M p.2.2.2 ↔
    RuleV.fits L.count p.1.validates ∧ (p.1.resolve.fits L.count).1)) ∧
  (∀ p ∈ hc.wraps.toSigma, HandlerDef.Ok X p.1.wrap.toClosure p.2.2) ∧
  (∀ p ∈ hc.reactions.toSigma, HandlerDef.Ok X p.1.react.toClosure p.2) ∧
  (∀ p ∈ hc.deadlines.toSigma, p.2.Ok X)

theorem HandlerCodes.Ok.le {X X' : TermTable} {tys : TermTys v} {hc : HandlerCodes L v tys} (h : hc.Ok X)
    (hle : X.Le X') : hc.Ok X' := by
  have hq : ∀ {b : Tm .bool} {P : Prop}, b.Valid X → (∀ M, (X.Holds M b ↔ P)) → ∀ M, (X'.Holds M b ↔ P) :=
    fun hb hP M => (Holds.le hle hb.1).trans (hP M)
  exact ⟨h.1.le hle,
    fun p hp => ⟨(h.2.1 p hp).1.le hle, (h.2.1 p hp).2.1.le hle, hq (h.2.1 p hp).2.1 (h.2.1 p hp).2.2⟩,
    fun p hp => ⟨(h.2.2.1 p hp).1.le hle, (h.2.2.1 p hp).2.1.le hle, hq (h.2.2.1 p hp).2.1 (h.2.2.1 p hp).2.2⟩,
    fun p hp => ⟨(h.2.2.2.1 p hp).1.le hle, (h.2.2.2.1 p hp).2.1.le hle,
      hq (h.2.2.2.1 p hp).2.1 (h.2.2.2.1 p hp).2.2⟩,
    fun p hp => ⟨(h.2.2.2.2.1 p hp).1.le hle, (h.2.2.2.2.1 p hp).2.1.le hle,
      hq (h.2.2.2.2.1 p hp).2.1 (h.2.2.2.2.1 p hp).2.2⟩,
    fun p hp => (h.2.2.2.2.2.1 p hp).le hle, fun p hp => (h.2.2.2.2.2.2.1 p hp).le hle,
    fun p hp => (h.2.2.2.2.2.2.2 p hp).le hle⟩

theorem HandlerCodes.of_made (tys : TermTys v) (st : TermTable) :
    MadeAll st (HandlerCodes.of L v tys st) fun X hc => hc.Ok X := by
  simp only [HandlerCodes.of]
  refine MadeAll.map ((MadeAll.bothAll (MadeAll.bothAll (MadeAll.bothAll (MadeAll.bothAll (MadeAll.bothAll
    (MadeAll.bothAll (MadeAll.bothAll (MadeAll.singleB (ServiceCode.of_made tys.data tys.event st))
    fun st' _ => PerItem.ofMemAllB_made (P := fun X (x : CommandV T v.data v.event v.caller)
        (b : Σ' h : x.payload.termCoded = true, DefOf (CommandEnv.of L v x h)) =>
          b.2.1.Ok X ∧ b.2.2.Valid X ∧ ∀ M, (X.Holds M b.2.2 ↔
            RuleV.fits L.count x.validates ∧ (x.decide.fits L.count).1 ∧ RuleV.fits L.count x.ensures)) _
      fun x h st'' _ => MadeAll.map (MadeAll.singleB (CommandEnv.of_made x (tys.commands x h) st'')))
    fun st' _ => PerItem.ofMemAllB_made (P := fun X (q : QueryV T v.data v.caller)
        (b : Σ' h : q.payload.termCoded = true ∧ q.result.termCoded = true, DefOf (QueryEnv.of L q h)) =>
          b.2.1.Ok X ∧ b.2.2.Valid X ∧ ∀ M, (X.Holds M b.2.2 ↔
            RuleV.fits L.count q.validates ∧ (q.resolve.fits L.count).1)) _
      fun q h st'' _ => MadeAll.map (MadeAll.singleB (QueryEnv.of_made q (tys.queries q h) st'')))
    fun st' _ => PerItem.ofMemAllB_made (P := fun X (x : OwnCommandV T v.data v.event)
        (b : Σ' h : x.payload.termCoded = true, DefOf (CommandCode.of L x h)) =>
          b.2.1.Ok X ∧ b.2.2.Valid X ∧ ∀ M, (X.Holds M b.2.2 ↔
            RuleV.fits L.count x.validates ∧ (x.decide.fits L.count).1 ∧ RuleV.fits L.count x.ensures)) _
      fun x h st'' _ => MadeAll.map (MadeAll.singleB (CommandCode.of_made x (tys.ownCommands x h) st'')))
    fun st' _ => PerItem.ofMemAllB_made (P := fun X (q : OwnQueryV T v.data)
        (b : Σ' h : q.payload.termCoded = true ∧ q.result.termCoded = true, DefOf (QueryCode.of L q h)) =>
          b.2.1.Ok X ∧ b.2.2.Valid X ∧ ∀ M, (X.Holds M b.2.2 ↔
            RuleV.fits L.count q.validates ∧ (q.resolve.fits L.count).1)) _
      fun q h st'' _ => MadeAll.map (MadeAll.singleB (QueryCode.of_made q (tys.ownQueries q h) st'')))
    fun st' _ => PerItem.ofMemAllB_made (P := fun X (s : SubscriptionV T String v.event)
        (b : Σ' h : s.event.termCoded = true, DefOf (s.wrap.define L (by simp [h]) tys.event)) =>
          HandlerDef.Ok X s.wrap.toClosure b.2) _ fun s h st'' _ =>
      MadeAll.map (MadeAll.singleB (s.wrap.toClosure.define_made (L := L) _ tys.event st'')))
    fun st' _ => PerItem.ofMemAllB_made (P := fun X (x : ReactionV T v.data v.event) (b : ReactionDef L tys.event x) =>
        HandlerDef.Ok X x.react.toClosure b) _ fun x _ st'' _ =>
      MadeAll.singleB (x.react.toClosure.define_made (L := L) _ rfl st''))
    fun st' _ => PerItem.ofMemAllB_made (P := fun X (deadline : DeadlineV T Nat v.data v.event)
        (b : DeadlineCode L tys.data tys.event deadline) => b.Ok X) _ fun deadline _ st'' _ =>
      DeadlineCode.of_made tys.data tys.event deadline st'').mono fun _ _ _ h => ?_)
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
end

end Tazuna.Smt
