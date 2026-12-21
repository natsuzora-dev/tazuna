import Tazuna.Smt.InternalStep
import Tazuna.Semantics.FaultSends
import Tazuna.Smt.Cone

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

def ownCodesFit {v : ServiceV T} {key : OwnKey} (S : Ty → Nat) : Option (OwnShape v key) → Prop
  | some (.command x _ _ _ _) => RuleV.fits S x.validates ∧ (x.decide.fits S).1 ∧ RuleV.fits S x.ensures
  | some (.query x _ _ _ _) => RuleV.fits S x.validates ∧ (x.resolve.fits S).1
  | none => True

def ownCodesT (L : Layout) (P : List (AnySite T)) (v : ServiceV T) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (key : OwnKey) (hk : key ∈ L.ownsOf v.event) : Tm .bool :=
  (senv.owns key hk).code.2

inductive OwnKindOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) where
  | command (name : String) {rej : Ty} (o : OwnCommandOut L v lf rej)
  | query (name : String) (o : OwnQueryOut L v lf)

noncomputable def OwnKindOut.fault? {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (X : TermTable) (M : SolverModel) :
    OwnKindOut L v lf → Option Fault
  | .command name o =>
    match brokenIn X M o.rules with
    | n :: ns => some (.invalidOwnRequest name (n :: ns))
    | [] =>
      match (X.den M o.decided.ok.id).toBool, brokenIn X M o.decided.ensures with
      | true, n :: ns => some (.ensures name (n :: ns))
      | _, _ => none
  | .query name o =>
    match brokenIn X M o.rules with
    | n :: ns => some (.invalidOwnRequest name (n :: ns))
    | [] => none

structure StepTerms (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) where
  fault : Tm .bool
  done : EventsOut L v lf
  fresh : Tm .int

structure OwnKindStep (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) where
  kind : OwnKindOut L v lf
  terms : StepTerms L v lf

def pickTerms {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (c : Tm .bool) (a b : StepTerms L v lf) :
    B (StepTerms L v lf) := do
  pure ⟨← B.ite c a.fault b.fault,
    ⟨← B.ite c a.done.data b.done.data, ← PerMachine.zipWithM (fun x y => B.ite c x y) a.done.tables b.done.tables,
      ← B.ite c a.done.nextId b.done.nextId, (← gatePending c a.done.news) ++ b.done.news,
      (← gateOwns c a.done.owns) ++ b.done.owns, ← B.ite c a.done.queued b.done.queued,
      (← gateSlots c a.done.events) ++ b.done.events⟩,
    ← B.ite c a.fresh b.fresh⟩

structure OwnStepOut (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) where
  kinds : List (Tm .bool × OwnKindOut L v lf)
  terms : StepTerms L v lf

noncomputable def OwnStepOut.fault? {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (X : TermTable) (M : SolverModel)
    (o : OwnStepOut L v lf) : Option Fault :=
  (o.kinds.find? fun k => (X.den M k.1.id).toBool).bind fun k => k.2.fault? X M

section
variable (L : Layout) {P : List (AnySite T)}

def encodeOwnKind (P : List (AnySite T)) (v : ServiceV T) (lf : LayoutFacts v) (senv : ServiceEnv L P v lf) (nR : Nat)
    (apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data) (data : Tm (L.sort v.data)) (now : Tm .int)
    (fresh n q : Tm .int) (req : Tm (.dt senv.dE)) (xs : PerMachine (fun m => Tm (L.sort m.table)) v.machines)
    (j : Nat) (key : OwnKey) (hk : key ∈ L.ownsOf v.event) : B (Encoded (OwnKindStep L v lf)) :=
  match senv.owns key hk with
  | ⟨.command x hx Γ site htys, _, code, d⟩ => do
    let (cc, _) := code
    let D : Found L (.tuple Γ) := senv.own hk (by simp [htys])
    let σ ← tupleCodes D.d Γ site.hΓ site.hF (← B.sel senv.dE (nR + j) 1 req) 0
    let (o, c) ← encodeOwnCommand L v lf senv x hx cc (senv.own hk (by simp [htys]))
      (senv.own hk (by simp [htys])) d σ apply data now fresh n q (← B.sel senv.dE (nR + j) 0 req) xs
    let bad ← B.and o.decided.ok (← B.not (← B.allT (o.decided.ensures.map (·.2))))
    let fault ← B.or (← B.not o.callerOk) (← B.or (← B.not (← B.allT (o.rules.map (·.2)))) bad)
    pure ⟨⟨.command x.name o, ⟨fault, o.done, ← B.add fresh (← B.int 1)⟩⟩, c⟩
  | ⟨.query x hx Γ site htys, _, code, d⟩ => do
    let (qc, _) := code
    let D : Found L (.tuple Γ) := senv.own hk (by simp [htys])
    let σ ← tupleCodes D.d Γ site.hΓ site.hF (← B.sel senv.dE (nR + j) 1 req) 0
    let (o, c) ← encodeOwnQuery L v lf senv x hx qc d σ apply data now n q (← B.sel senv.dE (nR + j) 0 req) xs
    pure ⟨⟨.query x.name o, ⟨← o.inadmissible, o.responded, fresh⟩⟩, c⟩

def ownLive (live : Option (List SiteId)) (key : OwnKey) : Bool := live.all fun l => l.contains key.response.site

end

section
variable {v : ServiceV T}

def ownCommandFits (S : Ty → Nat) (s : State v) (x : OwnCommandV T v.data v.event)
    (payload : x.payload.den0 T) (oa : Fun T (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))) : Prop :=
  let ctx := Step.ownCtx s s.data payload
  RuleV.appFits S x.validates payload ∧
    (Step.broken (rulesAt x.validates payload) = [] →
      x.decide.appFits S (ctx, ()) ∧ ownDecidedFits S { s with fresh := s.fresh + 1 } x ctx oa (x.decide.fn (ctx, ())))

def ownQueryFits (S : Ty → Nat) (s : State v) (x : OwnQueryV T v.data)
    (payload : x.payload.den0 T) (oa : Fun T (Ty.fn [x.result] (.list v.event))) : Prop :=
  let ctx := Step.ownQueryContext s s.data payload
  RuleV.appFits S x.validates payload ∧
    (Step.broken (rulesAt x.validates payload) = [] →
      x.resolve.appFits S (ctx, ()) ∧ (oa.fits S).1 ∧ oa.appFits S ⟨x.resolve.fn (ctx, ()), ()⟩ ∧
        eventsFit S s (oa.fn ⟨x.resolve.fn (ctx, ()), ()⟩))

/-- What an own request's run reads fits the layout's bounds: the command or query it runs, as `Step.runOwn` reads it
off the request's `OwnOk`. -/
def ownFits (S : Ty → Nat) (s : State v) : OwnSend v → Prop
  | ⟨.command name i j value onResponse, h⟩ =>
    match (Step.ownCommand (v := v) name i j).get h with
    | ⟨x, _, hi, hj⟩ => ownCommandFits S s x (cast (congrArg (Ty.den0 T) hi) value) (hj ▸ onResponse)
  | ⟨.query name i o value onResponse, h⟩ =>
    match (Step.ownQuery (v := v) name i o).get h with
    | ⟨x, _, hi, ho⟩ => ownQueryFits S s x (cast (congrArg (Ty.den0 T) hi) value) (ho ▸ onResponse)

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}

theorem siteFor_of_mem {P : List (AnySite T)} {t : Ty} {s : (Γ : List Ty) × StructureFreeSite T Γ t} (h : s ∈ sitesOf P t) :
    siteFor P t ⟨s.2.site, s.1⟩ ≠ none := by
  intro hn
  have := List.find?_eq_none.1 hn _ h
  simp only [siteMatch, beq_self_eq_true, Bool.true_and, Ty_sames_self] at this
  exact this trivial

open TermTable in
theorem fault_command {X : TermTable} {M : SolverModel} {L : Layout} {v : ServiceV T} {lf : LayoutFacts v}
    (name : String) {rej : Ty} (o : OwnCommandOut L v lf rej) (hc : X.den M o.callerOk.id = .bool true) :
    (¬ X.Holds M o.callerOk ∨ (¬ ∀ p ∈ o.rules, X.Holds M p.2) ∨
      (X.Holds M o.decided.ok ∧ ¬ ∀ p ∈ o.decided.ensures, X.Holds M p.2)) ↔
      ((OwnKindOut.command name o).fault? X M).isSome := by
  have hok : X.Holds M o.callerOk := by simp [Holds, hc, Val.toBool]
  simp only [OwnKindOut.fault?, hok, not_true, false_or, ← brokenIn_nil]
  cases brokenIn X M o.rules with
  | cons n ns => simp
  | nil =>
    simp only [not_true, false_or]
    cases h : (X.den M o.decided.ok.id).toBool <;> cases brokenIn X M o.decided.ensures <;> simp [Holds, h]

open TermTable in
theorem fault_query {X : TermTable} {M : SolverModel} {L : Layout} {v : ServiceV T} {lf : LayoutFacts v}
    (name : String) (o : OwnQueryOut L v lf) (hc : X.den M o.callerOk.id = .bool true) :
    (¬ X.Holds M o.callerOk ∨ ¬ ∀ p ∈ o.rules, X.Holds M p.2) ↔ ((OwnKindOut.query name o).fault? X M).isSome := by
  have hok : X.Holds M o.callerOk := by simp [Holds, hc, Val.toBool]
  simp only [OwnKindOut.fault?, hok, not_true, false_or, ← brokenIn_nil]
  cases brokenIn X M o.rules <;> simp

def OwnKindOut.Valid {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (X : TermTable) : OwnKindOut L v lf → Prop
  | .command _ o => o.callerOk.Valid X ∧ (∀ p ∈ o.rules, p.2.Valid X) ∧ o.decided.ok.Valid X ∧
      ∀ p ∈ o.decided.ensures, p.2.Valid X
  | .query _ o => o.callerOk.Valid X ∧ ∀ p ∈ o.rules, p.2.Valid X

theorem OwnKindOut.Valid.le {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {X X' : TermTable}
    {k : OwnKindOut L v lf} (h : k.Valid X) (hle : X.Le X') : k.Valid X' := by
  cases k with
  | command _ o => exact ⟨h.1.le hle, fun p hp => (h.2.1 p hp).le hle, h.2.2.1.le hle, fun p hp => (h.2.2.2 p hp).le hle⟩
  | query _ o => exact ⟨h.1.le hle, fun p hp => (h.2 p hp).le hle⟩

def StepTerms.Valid {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (X : TermTable) (t : StepTerms L v lf) : Prop :=
  t.fault.Valid X ∧ t.done.Valid X ∧ t.fresh.Valid X

theorem StepTerms.Valid.le {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {X X' : TermTable} {t : StepTerms L v lf}
    (h : t.Valid X) (hle : X.Le X') : t.Valid X' :=
  ⟨h.1.le hle, h.2.1.le hle, h.2.2.le hle⟩

/-- A step's terms whose nodes are in `u`: the plain record with one proof. -/
structure StepTermsIn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (u : TermTable) where
  val : StepTerms L v lf
  valid : val.Valid u

def OwnStepOut.Valid {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} (X : TermTable) (o : OwnStepOut L v lf) : Prop :=
  (∀ k ∈ o.kinds, k.1.Valid X ∧ k.2.Valid X) ∧ o.terms.Valid X

theorem OwnStepOut.Valid.le {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {X X' : TermTable}
    {o : OwnStepOut L v lf} (h : o.Valid X) (hle : X.Le X') : o.Valid X' :=
  ⟨fun k hk => ⟨(h.1 k hk).1.le hle, (h.1 k hk).2.le hle⟩, h.2.le hle⟩

/-- An own request's step whose terms are in `u`: the plain record with one proof. -/
structure OwnStepIn (L : Layout) (v : ServiceV T) (lf : LayoutFacts v) (u : TermTable) where
  val : OwnStepOut L v lf
  valid : val.Valid u

/-- Two steps' terms agree in a model: what is related to `b`'s outputs is related to `a`'s. -/
structure Agrees (X : TermTable) (M : SolverModel) (L : Layout) {v : ServiceV T} {lf : LayoutFacts v}
    (a b : StepTerms L v lf) : Prop where
  fault : X.den M a.fault.id = X.den M b.fault.id
  fresh : X.den M a.fresh.id = X.den M b.fresh.id
  data : X.den M a.done.data.id = X.den M b.done.data.id
  nextId : X.den M a.done.nextId.id = X.den M b.done.nextId.id
  queued : X.den M a.done.queued.id = X.den M b.done.queued.id
  tables : ∀ sms, MachinesRel X M L v.machines b.done.tables sms → MachinesRel X M L v.machines a.done.tables sms
  news : ∀ ds reqs n0, NewsRel X M L lf ds b.done.news reqs n0 → NewsRel X M L lf ds a.done.news reqs n0
  owns : ∀ (os : List (OwnRequestV T v.event)) q0, OwnRel X M L b.done.owns os q0 → OwnRel X M L a.done.owns os q0
  events : ∀ evs : List (v.event.den0 T), EventsRel X M L b.done.events evs → EventsRel X M L a.done.events evs

theorem Agrees.refl {X : TermTable} {M : SolverModel} {L : Layout} {v : ServiceV T} {lf : LayoutFacts v}
    (a : StepTerms L v lf) : Agrees X M L a a :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ _ _ h => h, fun _ _ h => h, fun _ h => h⟩

theorem Agrees.trans {X : TermTable} {M : SolverModel} {L : Layout} {v : ServiceV T} {lf : LayoutFacts v}
    {a b c : StepTerms L v lf} (h : Agrees X M L a b) (h' : Agrees X M L b c) : Agrees X M L a c :=
  ⟨h.fault.trans h'.fault, h.fresh.trans h'.fresh, h.data.trans h'.data, h.nextId.trans h'.nextId,
    h.queued.trans h'.queued, fun _ x => h.tables _ (h'.tables _ x), fun _ _ _ x => h.news _ _ _ (h'.news _ _ _ x),
    fun _ _ x => h.owns _ _ (h'.owns _ _ x), fun _ x => h.events _ (h'.events _ x)⟩

theorem AccRel.congr {X : TermTable} {M : SolverModel} {L : Layout} {v : ServiceV T} {lf : LayoutFacts v}
    {a b : StepTerms L v lf} (hab : Agrees X M L a b) {acc : Step.Acc v} {q0 : Nat} {r : Except Fault (Step.Acc v)}
    (h : AccRel X M L lf acc b.done b.fresh q0 r) : AccRel X M L lf acc a.done a.fresh q0 r := by
  obtain ⟨dat, ms, fr, evs, reqs, os, hr, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨dat, ms, fr, evs, reqs, os, hr, hab.data ▸ h1, hab.tables _ h2, hab.fresh ▸ h3,
    hab.nextId ▸ h4, hab.news _ _ _ h5, hab.queued ▸ h6, hab.owns _ _ h7, hab.events _ h8⟩

/-- Outputs that add no requests, owns or events. -/
def StepTerms.Quiet (X : TermTable) (M : SolverModel) (L : Layout) {v : ServiceV T} {lf : LayoutFacts v}
    (t : StepTerms L v lf) : Prop :=
  (∀ ds n0, NewsRel X M L lf ds t.done.news [] n0) ∧
    (∀ q0, OwnRel X M L t.done.owns ([] : List (OwnRequestV T v.event)) q0) ∧
    EventsRel X M L t.done.events ([] : List (v.event.den0 T))

open TermTable in
/-- Picking between two steps' terms on `c`: where `c` holds the pick agrees with `a`, given that `b` adds nothing;
elsewhere it agrees with `b`, and adds nothing more than `b` does. -/
theorem pickTerms_made {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {c : Tm .bool} {a b : StepTerms L v lf}
    {st : TermTable} (hc : c.Valid st) (ha : a.Valid st) (hb : b.Valid st) :
    Made st (pickTerms c a b st) fun X t => t.Valid X ∧ ∀ M,
      (X.den M c.id = .bool true → b.Quiet X M L → Agrees X M L t a) ∧
      (X.den M c.id = .bool false → Agrees X M L t b ∧ (b.Quiet X M L → t.Quiet X M L)) := by
  simp only [pickTerms]
  refine Made.bind' (B.ite_made hc ha.1 hb.1) fun f st1 h1 hf => ?_
  refine Made.bind' (B.ite_made (hc.le h1) (ha.2.1.1.le h1) (hb.2.1.1.le h1)) fun dt st2 h2 hdt => ?_
  have l2 := h1.trans h2
  refine Made.bind' (pickTables_made v.machines a.done.tables b.done.tables (hc.le l2)
    (fun p hp => (ha.2.1.2.1 p hp).le l2) (fun p hp => (hb.2.1.2.1 p hp).le l2)) fun tb st3 h3 htb => ?_
  have l3 := l2.trans h3
  refine Made.bind' (B.ite_made (hc.le l3) (ha.2.1.2.2.1.le l3) (hb.2.1.2.2.1.le l3)) fun ni st4 h4 hni => ?_
  have l4 := l3.trans h4
  refine Made.bind' (gatePending_made (hc.le l4) (ha.2.1.2.2.2.1.le l4)) fun nw st5 h5 hnw => ?_
  have l5 := l4.trans h5
  refine Made.bind' (gateOwns_made (hc.le l5) (ha.2.1.2.2.2.2.1.le l5)) fun ow st6 h6 how => ?_
  have l6 := l5.trans h6
  refine Made.bind' (B.ite_made (hc.le l6) (ha.2.1.2.2.2.2.2.1.le l6) (hb.2.1.2.2.2.2.2.1.le l6))
    fun qd st7 h7 hqd => ?_
  have l7 := l6.trans h7
  refine Made.bind' (gateSlots_made (hc.le l7) (ha.2.1.2.2.2.2.2.2.le l7)) fun ev st8 h8 hev => ?_
  have l8 := l7.trans h8
  refine Made.bind' (B.ite_made (hc.le l8) (ha.2.2.le l8) (hb.2.2.le l8)) fun fr st9 h9 hfr =>
    Made.pure' fun X hX => ?_
  have x8 := h9.trans hX
  have x7 := h8.trans x8
  have x6 := h7.trans x7
  have x5 := h6.trans x6
  have x4 := h5.trans x5
  have x3 := h4.trans x4
  have x2 := h3.trans x3
  have x1 := h2.trans x2
  have x0 := h1.trans x1
  have hbX := hb.le (l8.trans x8)
  refine ⟨⟨(hf X x1).1, ⟨(hdt X x2).1, (htb X x3).1, (hni X x4).1,
    slotsValid_append_map (hnw X x5).1 hbX.2.1.2.2.2.1, slotsValid_append_map (how X x6).1 hbX.2.1.2.2.2.2.1,
    (hqd X x7).1, slotsValid_append.2 ⟨(hev X x8).1, hbX.2.1.2.2.2.2.2.2⟩⟩, (hfr X hX).1⟩, fun M => ⟨fun hct hq => ?_,
    fun hcf => ?_⟩⟩
  · have pick : ∀ {s : SmtSort} {r x y : Tm s}, X.den M r.id =
        (if (X.den M c.id).toBool then X.den M x.id else X.den M y.id) → X.den M r.id = X.den M x.id := fun h => by
      rw [h, hct, toBool_bool]; rfl
    refine ⟨pick ((hf X x1).2 M), pick ((hfr X hX).2 M), pick ((hdt X x2).2 M), pick ((hni X x4).2 M),
      pick ((hqd X x7).2 M), fun sms h => (htb X x3).2 M true hct sms h, fun ds reqs n0 h => ?_, fun os q0 h => ?_,
      fun evs h => ?_⟩
    · have := newsRel_append (newsRel_gate hct (hnw X x5).2 h) (hq.1 ds (n0 + reqs.length))
      rwa [List.append_nil] at this
    · have := ownRel_append (ownRel_gate hct (how X x6).2 h) (hq.2.1 (q0 + os.length))
      rwa [List.append_nil] at this
    · have := eventsRel_append (eventsRel_gate hct (hev X x8).2 h) hq.2.2
      rwa [List.append_nil] at this
  · have pick : ∀ {s : SmtSort} {r x y : Tm s}, X.den M r.id =
        (if (X.den M c.id).toBool then X.den M x.id else X.den M y.id) → X.den M r.id = X.den M y.id := fun h => by
      rw [h, hcf, toBool_bool]; rfl
    refine ⟨⟨pick ((hf X x1).2 M), pick ((hfr X hX).2 M), pick ((hdt X x2).2 M), pick ((hni X x4).2 M),
      pick ((hqd X x7).2 M), fun sms h => (htb X x3).2 M false hcf sms h, fun ds reqs n0 h => ?_, fun os q0 h => ?_,
      fun evs h => ?_⟩, fun hq => ⟨fun ds n0 => ?_, fun q0 => ?_, ?_⟩⟩
    · simpa using newsRel_append (newsRel_gate_false hcf (hnw X x5).2 n0) (by simpa using h)
    · simpa using ownRel_append (ownRel_gate_false hcf (how X x6).2 q0) (by simpa using h)
    · simpa using eventsRel_append (eventsRel_gate_false hcf (hev X x8).2) h
    · simpa using newsRel_append (newsRel_gate_false hcf (hnw X x5).2 n0) (by simpa using hq.1 ds n0)
    · simpa using ownRel_append (ownRel_gate_false hcf (how X x6).2 q0) (by simpa using hq.2.1 q0)
    · simpa using eventsRel_append (eventsRel_gate_false hcf (hev X x8).2) hq.2.2

open TermTable in
/-- Folding picks over kinds onto a quiet `base`: where no kind's test holds the result agrees with `base` and is
quiet; where exactly the kind at `j` holds, it agrees with that kind's terms. -/
theorem foldPick_made {L : Layout} {v : ServiceV T} {lf : LayoutFacts v} {β : Type}
    (g : β → Tm .bool × StepTerms L v lf) (base : StepTerms L v lf) :
    (ks : List β) → {st : TermTable} → (∀ k ∈ ks, (g k).1.Valid st ∧ (g k).2.Valid st) →
    base.Valid st →
    Made st (ks.foldrM (fun k t => pickTerms (g k).1 (g k).2 t) base st) fun X t => t.Valid X ∧ ∀ M,
      base.Quiet X M L →
      ((∀ k ∈ ks, X.den M (g k).1.id = .bool false) → Agrees X M L t base ∧ t.Quiet X M L) ∧
      (∀ (j : Nat) (y : β), ks[j]? = some y → (∀ (i : Nat) (z : β), ks[i]? = some z → X.den M (g z).1.id = .bool (decide (i = j))) →
        Agrees X M L t (g y).2)
  | [], st, _, hb => Made.pure' fun X hX => ⟨hb.le hX, fun M hq => ⟨fun _ => ⟨Agrees.refl _, hq⟩,
      fun j y h => by simp at h⟩⟩
  | k :: ks, st, hks, hb => by
    rw [List.foldrM_cons]
    refine Made.bind' (foldPick_made g base ks (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk')) hb)
      fun t st1 h1 ht => ?_
    have hk := hks k List.mem_cons_self
    refine (pickTerms_made (hk.1.le h1) (hk.2.le h1) (ht _ (Le.refl _)).1).mono fun X p hX hp => ⟨hp.1, fun M hq => ?_⟩
    have htX := (ht X ((Made.le (pickTerms_made (hk.1.le h1) (hk.2.le h1) (ht _ (Le.refl _)).1) |>.trans hX))).2 M hq
    have hP := hp.2 M
    refine ⟨fun hall => ?_, fun j y hy hts => ?_⟩
    · obtain ⟨hA, hQ⟩ := htX.1 fun k' hk' => hall k' (List.mem_cons_of_mem _ hk')
      obtain ⟨hA', hQ'⟩ := hP.2 (hall k List.mem_cons_self)
      exact ⟨hA'.trans hA, hQ' hQ⟩
    · cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
        subst hy
        have hq := (htX.1 fun k' hk' => by
          obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hk'
          simpa using hts (i + 1) k' (by simpa using hi)).2
        exact hP.1 (by simpa using hts 0 _ rfl) hq
      | succ j =>
        have hnc : X.den M (g k).1.id = .bool false := by simpa using hts 0 k rfl
        exact (hP.2 hnc).1.trans (htX.2 j y (by simpa using hy)
          fun i z hz => by simpa using hts (i + 1) z (by simpa using hz))

/-- What one own kind's step built in `X` means, as `encodeOwnKind_made` says. -/
abbrev OwnKindOk [Runnable v] (P : List (AnySite T)) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (data : Tm (L.sort v.data)) (now fresh n q : Tm .int) (req : Tm (.dt senv.dE))
    (xs : PerMachine (fun m => Tm (L.sort m.table)) v.machines) (j : Nat) (key : OwnKey) (X : TermTable)
    (r : Encoded (OwnKindStep L v lf)) : Prop :=
  r.out.kind.Valid X ∧ r.out.terms.Valid X ∧ r.cond.Valid X ∧
    ∀ M, (v.apply.toClosure.fits L.count).1 → ownCodesFit L.count (ownShape v P key) →
    ∀ (a : Step.Acc v) (q0 : Nat) (x : OwnSend v), x.1.Reach P → ∀ vals,
      X.den M req.id = .ctor senv.dE ((L.externalsOf v.event).length + j) vals → key.Holds L x.1 vals →
      RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a.state.data) (X.den M data.id) →
      X.den M now.id = .int a.state.now → X.den M fresh.id = .int (Int.ofNat a.state.fresh) →
      X.den M n.id = .int (Int.ofNat a.state.nextId) → X.den M q.id = .int q0 →
      MachinesRel X M L v.machines xs a.state.machines →
      (X.Holds M r.cond ↔ ownFits L.count a.state x) ∧
      (X.Holds M r.cond → X.den M r.out.terms.fault.id = .bool (r.out.kind.fault? X M).isSome ∧
        match r.out.kind.fault? X M with
        | some f => Step.runOwn a x = .error f
        | none => AccRel X M L lf a r.out.terms.done r.out.terms.fresh q0 (Step.runOwn a x))

open TermTable in
/-- One own kind's step: where the request is that kind's, its condition is exact for the kind's run fitting, and
where it holds its fault term says whether the kind faults and otherwise its outputs are those of the run. -/
theorem encodeOwnKind_made [Runnable v] (chk : Checked P v) {lf : LayoutFacts v}
    (hshs : ∀ sh ∈ lf.shapes, sh.InSites P) (hshp : ShapesHold lf.shapes v.declared) (senv : ServiceEnv L P v lf)
    {apply : HandlerDef L [Ty.applyContext v.data, v.event] v.data} {X0 : TermTable}
    (hap : apply.Ok X0 v.apply.toClosure)
    {data : Tm (L.sort v.data)} {now fresh n q : Tm .int} {req : Tm (.dt senv.dE)}
    {xs : PerMachine (fun m => Tm (L.sort m.table)) v.machines} (j : Nat) (key : OwnKey) (hk : key ∈ L.ownsOf v.event)
    {st : TermTable} (h0 : X0.Le st) (hs0 : senv.tab.Le st)
    (hdv : data.Valid st) (hnv : now.Valid st) (hfv : fresh.Valid st) (hn : n.Valid st)
    (hq : q.Valid st) (hrq : req.Valid st) (hxs : ∀ p ∈ xs.toSigma, p.2.Valid st) :
    Made st (encodeOwnKind L P v lf senv (L.externalsOf v.event).length apply data now fresh n q req xs j key hk st)
      fun X r => OwnKindOk P senv data now fresh n q req xs j key X r := by
  have hok := senv.owns_ok key hk
  unfold encodeOwnKind
  generalize senv.owns key hk = ent at hok ⊢
  obtain ⟨sh, hsh, code, resp⟩ := ent
  cases sh with
  | command x hx Γ site htys =>
    obtain ⟨⟨hcc, -, -⟩, hrd⟩ := hok
    dsimp only
    refine Made.bind' (B.sel_made (s := .dt (senv.own hk (by simp [htys]) : Found L (.tuple Γ)).d)
      (k := (L.externalsOf v.event).length + j) (j := 1) hrq) fun tup st1 h1 htup => ?_
    refine Made.bind' (tupleCodes_made (L := L) Γ site.hΓ site.hF 0 (htup _ (Le.refl _)).1) fun σ st2 h2 hσ => ?_
    have l2 := h1.trans h2
    refine Made.bind' (B.sel_made (s := L.sort x.payload) (k := (L.externalsOf v.event).length + j) (j := 0)
      (hrq.le l2)) fun si st3 h3 hsi => ?_
    have l3 := l2.trans h3
    refine Made.bind' (encodeOwnCommand_made chk hshs hshp senv x hx (hcc.le hs0) _ _ site (hrd.le hs0)
      (hap.le h0) l3 (hs0.trans l3) ((hσ _ (Le.refl _)).1.le h3) (hdv.le l3) (hnv.le l3) (hfv.le l3) (hn.le l3)
      (hq.le l3) (hsi _ (Le.refl _)).1 (fun p hp => (hxs p hp).le l3)) fun oc st4 h4 hoc => ?_
    obtain ⟨o, c⟩ := oc
    have ho4 := hoc _ (Le.refl _)
    refine Made.bind' (B.allT_made fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      exact ho4.2.2.2.1 p hp) fun ae st5 h5 hae => ?_
    refine Made.bind' (B.not_made (hae _ (Le.refl _)).1) fun ne st6 h6 hne => ?_
    refine Made.bind' (B.and_made (ho4.2.2.1.le (h5.trans h6)) (hne _ (Le.refl _)).1) fun bad st7 h7 hbad => ?_
    have l47 := h5.trans (h6.trans h7)
    refine Made.bind' (B.not_made (ho4.1.le l47)) fun nc st8 h8 hnc => ?_
    refine Made.bind' (B.allT_made fun y hy => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      exact (ho4.2.1 p hp).le (l47.trans h8)) fun ar st9 h9 har => ?_
    refine Made.bind' (B.not_made (har _ (Le.refl _)).1) fun nr st10 h10 hnr => ?_
    refine Made.bind' (B.or_made (hnr _ (Le.refl _)).1 ((hbad _ (h8.trans (h9.trans h10))).1)) fun o1 st11 h11 ho1 => ?_
    refine Made.bind' (B.or_made ((hnc _ (h9.trans (h10.trans h11))).1) (ho1 _ (Le.refl _)).1)
      fun fl st12 h12 hfl => ?_
    refine Made.bind' (B.int_made 1) fun one st13 h13 hone => ?_
    have l013 := l3.trans (h4.trans (l47.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans h13)))))))
    refine Made.bind' (B.add_made (hfv.le l013) (hone _ (Le.refl _)).1) fun f1 st14 h14 hf1 =>
      Made.pure' fun X hX => ?_
    have x13 := h14.trans hX
    have x12 := h13.trans x13
    have x11 := h12.trans x12
    have x10 := h11.trans x11
    have x9 := h10.trans x10
    have x8 := h9.trans x9
    have x7 := h8.trans x8
    have x6 := h7.trans x7
    have x5 := h6.trans x6
    have x4 := h5.trans x5
    have x3 := h4.trans x4
    have x2 := h3.trans x3
    have x1 := h2.trans x2
    have hoX := hoc X x4
    refine ⟨⟨hoX.1, hoX.2.1, hoX.2.2.1, hoX.2.2.2.1⟩, ⟨(hfl X x12).1, hoX.2.2.2.2.1, (hf1 X hX).1⟩, hoX.2.2.2.2.2.1,
      fun M hfA hfit a q0 xo hreach vals hreq hkey hdata hnow hfresh hn0 hq0 hms => ?_⟩
    rw [hsh] at hfit
    obtain ⟨hfV, hfD, hfE⟩ := hfit
    have hf1d : X.den M f1.id = .int (Int.ofNat (a.state.fresh + 1)) := by
      rw [(hf1 X hX).2 M, hfresh, (hone X x13).2 M]; rfl
    have eR : X.Holds M ar ↔ ∀ p ∈ o.rules, X.Holds M p.2 := by
      rw [(har X x9).2 M]; simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    have eE : X.Holds M ae ↔ ∀ p ∈ o.decided.ensures, X.Holds M p.2 := by
      rw [(hae X x5).2 M]; simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    have hfault : ∀ (hc : X.den M o.callerOk.id = .bool true),
        X.den M fl.id = .bool ((OwnKindOut.command x.name o).fault? X M).isSome := fun hc => by
      rw [(hfl X x12).2 M]
      congr 1
      rw [Bool.eq_iff_iff, ← fault_command x.name o hc, ← eR, ← eE]
      simp only [Holds, (hnc X x8).2 M, (ho1 X x11).2 M, (hnr X x10).2 M, (hbad X x7).2 M, (hne X x6).2 M,
        toBool_bool, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, Bool.not_eq_true]
    have hreq1 : st1.den M req.id = X.den M req.id := (den_le x1 M (hrq.le h1).1).symm
    obtain ⟨xo, hxok⟩ := xo
    cases key with
    | query e name i oo a0 =>
      simp only [ownShape] at hsh
      split at hsh <;> (try split at hsh) <;> cases hsh
    | command e name i jj a0 =>
    cases xo with
    | query => exact hkey.elim
    | command name' i' j' value onResponse =>
    obtain ⟨rfl, rfl, rfl, hsite, hΓ, vi, va, rfl, hvi, hva⟩ := hkey
    obtain ⟨xx, exx⟩ := Option.isSome_iff_exists.1 hxok
    unfold ownShape at hsh
    unfold ownFits
    dsimp only [Step.runOwn]
    rw [Option.get_of_eq_some hxok exx]
    simp only [exx] at hsh ⊢
    obtain ⟨x', hmem, hi, hj⟩ := xx
    subst hi hj
    dsimp only at hsh ⊢
    split at hsh
    case h_2 => cases hsh
    rename_i Γ' s' hsf
    cases hsh
    have hd := CommandEntry.structureFree x
    obtain ⟨hsP, hss, hsΓ⟩ := siteFor_spec hsf
    obtain ⟨⟨oΓ, ⟨os, oG, odefs, ohΓ, ohF, obody⟩, oenv⟩, oht⟩ := onResponse
    dsimp only at hsite hΓ
    obtain ⟨e, hA⟩ := Fun.eq_siteFn chk.sites ⟨⟨oΓ, ⟨os, oG, odefs, ohΓ, ohF, obody⟩, oenv⟩, oht⟩ site hreach.1 hsP
      (hsite.trans hss.symm)
    dsimp only at e hA
    subst e
    obtain ⟨d', n', vals', hd', rfl, hrds⟩ := hva
    have htup3 : st3.den M tup.id = .ctor d' 0 ([] ++ vals') := by
      rw [(htup _ (h2.trans h3)).2 M, ← den_le x3 M (hrq.le l3).1, hreq]
      exact SolverModel.sel_self M (by simp)
    obtain rfl := find_det hd' (senv.own hk (by simp [OwnKey.stepTys, hsΓ])).h
    have hσR := (hσ _ h3).2 M [] vals' (Ty.up _ site.hΓ oenv) htup3 rfl
      (relStructureFrees_up _ site.hΓ oenv vals' hrds)
    have hpay : RelV (T := T) L x.payload (Ty.up _ hd.payload value) (X.den M si.id) := by
      rw [(hsi X x3).2 M, hreq, SolverModel.sel_self M (by simp)]
      exact relStructureFree_up _ _ _ _ hvi
    have E := hoX.2.2.2.2.2.2 M hfV hfD hfE hfA a value oenv hσR f1 q0 hdata hnow hfresh hn0 hq0 hms hpay hf1d
    simp only [cast_eq]
    rw [show (⟨⟨oΓ, ⟨os, oG, odefs, ohΓ, ohF, obody⟩, oenv⟩, oht⟩ : Fun T _) = site.fn oenv from hA]
    refine ⟨E.2.1, fun hc => ⟨hfault E.1, ?_⟩⟩
    have H := E.2.2 hc
    simp only [OwnKindOut.fault?]
    split at H
    · rename_i n ns hb
      simp only [hb]
      exact H
    · rename_i hb
      simp only [hb]
      split at H
      · rename_i n ns hok hb'
        simp only [hok, hb']
        exact H
      · rename_i hne
        have hnone : (match (X.den M o.decided.ok.id).toBool, brokenIn X M o.decided.ensures with
            | true, n :: ns => some (Fault.ensures x.name (n :: ns))
            | _, _ => none) = none := by
          split
          · rename_i n ns hok hb'; exact (hne n ns hok hb').elim
          · rfl
        rw [hnone]
        exact H
  | query x hx Γ site htys =>
    obtain ⟨⟨hqc, -, -⟩, hrd⟩ := hok
    dsimp only
    refine Made.bind' (B.sel_made (s := .dt (senv.own hk (by simp [htys]) : Found L (.tuple Γ)).d)
      (k := (L.externalsOf v.event).length + j) (j := 1) hrq) fun tup st1 h1 htup => ?_
    refine Made.bind' (tupleCodes_made (L := L) Γ site.hΓ site.hF 0 (htup _ (Le.refl _)).1) fun σ st2 h2 hσ => ?_
    have l2 := h1.trans h2
    refine Made.bind' (B.sel_made (s := L.sort x.payload) (k := (L.externalsOf v.event).length + j) (j := 0)
      (hrq.le l2)) fun si st3 h3 hsi => ?_
    have l3 := l2.trans h3
    refine Made.bind' (encodeOwnQuery_made chk hshs hshp senv x hx (hqc.le hs0) site (hrd.le hs0)
      (hap.le h0) l3 (hs0.trans l3) ((hσ _ (Le.refl _)).1.le h3) (hdv.le l3) (hnv.le l3) (hn.le l3)
      (hq.le l3) (hsi _ (Le.refl _)).1 (fun p hp => (hxs p hp).le l3)) fun oc st4 h4 hoc => ?_
    obtain ⟨o, c⟩ := oc
    have ho4 := hoc _ (Le.refl _)
    refine Made.bind' (AdmitOut.inadmissible_made (a := o.toAdmitOut) ho4.1 ho4.2.1) fun fl st5 h5 hfl =>
      Made.pure' fun X hX => ?_
    have x4 := h5.trans hX
    have x3 := h4.trans x4
    have x2 := h3.trans x3
    have x1 := h2.trans x2
    have hoX := hoc X x4
    refine ⟨⟨hoX.1, hoX.2.1⟩, ⟨(hfl X hX).1, hoX.2.2.1, hfv.le (h1.trans x1)⟩, hoX.2.2.2.1,
      fun M hfA hfit a q0 xo hreach vals hreq hkey hdata hnow hfresh hn0 hq0 hms => ?_⟩
    rw [hsh] at hfit
    obtain ⟨hfV, hfR⟩ := hfit
    have hfault : ∀ (hc : X.den M o.callerOk.id = .bool true),
        X.den M fl.id = .bool ((OwnKindOut.query x.name o).fault? X M).isSome := fun hc => by
      obtain ⟨⟨b, hb⟩, hH⟩ := (hfl X hX).2 M
      rw [hb]
      congr 1
      rw [Bool.eq_iff_iff, ← fault_query x.name o hc, ← hH]
      unfold Holds
      rw [hb, toBool_bool]
    obtain ⟨xo, hxok⟩ := xo
    cases key with
    | command e name i jj a0 =>
      simp only [ownShape] at hsh
      split at hsh <;> (try split at hsh) <;> cases hsh
    | query e name i oo a0 =>
    cases xo with
    | command => exact hkey.elim
    | query name' i' o' value onResponse =>
    obtain ⟨rfl, rfl, rfl, hsite, hΓ, vi, va, rfl, hvi, hva⟩ := hkey
    obtain ⟨xx, exx⟩ := Option.isSome_iff_exists.1 hxok
    unfold ownShape at hsh
    unfold ownFits
    dsimp only [Step.runOwn]
    rw [Option.get_of_eq_some hxok exx]
    simp only [exx] at hsh ⊢
    obtain ⟨x', hmem, hi, hj⟩ := xx
    subst hi hj
    dsimp only at hsh ⊢
    split at hsh
    case h_2 => cases hsh
    rename_i Γ' s' hsf
    cases hsh
    have hd := QueryEntry.structureFree x
    obtain ⟨hsP, hss, hsΓ⟩ := siteFor_spec hsf
    obtain ⟨⟨oΓ, ⟨os, oG, odefs, ohΓ, ohF, obody⟩, oenv⟩, oht⟩ := onResponse
    dsimp only at hsite hΓ
    obtain ⟨e, hA⟩ := Fun.eq_siteFn chk.sites ⟨⟨oΓ, ⟨os, oG, odefs, ohΓ, ohF, obody⟩, oenv⟩, oht⟩ site hreach.1 hsP
      (hsite.trans hss.symm)
    dsimp only at e hA
    subst e
    obtain ⟨d', n', vals', hd', rfl, hrds⟩ := hva
    have htup3 : st3.den M tup.id = .ctor d' 0 ([] ++ vals') := by
      rw [(htup _ (h2.trans h3)).2 M, ← den_le x3 M (hrq.le l3).1, hreq]
      exact SolverModel.sel_self M (by simp)
    obtain rfl := find_det hd' (senv.own hk (by simp [OwnKey.stepTys, hsΓ])).h
    have hσR := (hσ _ h3).2 M [] vals' (Ty.up _ site.hΓ oenv) htup3 rfl
      (relStructureFrees_up _ site.hΓ oenv vals' hrds)
    have hpay : RelV (T := T) L x.payload (Ty.up _ hd.payload value) (X.den M si.id) := by
      rw [(hsi X x3).2 M, hreq, SolverModel.sel_self M (by simp)]
      exact relStructureFree_up _ _ _ _ hvi
    have E := hoX.2.2.2.2 M hfV hfR hfA a value oenv hσR fresh q0 hdata hnow hfresh hn0 hq0 hms hpay
    simp only [cast_eq]
    rw [show (⟨⟨oΓ, ⟨os, oG, odefs, ohΓ, ohF, obody⟩, oenv⟩, oht⟩ : Fun T _) = site.fn oenv from hA]
    refine ⟨E.2.1, fun hc => ⟨hfault E.1, ?_⟩⟩
    have H := E.2.2 hc
    simp only [OwnKindOut.fault?]
    split at H
    · rename_i n ns hb
      simp only [hb]
      exact H
    · rename_i hb
      simp only [hb]
      exact H

theorem find_hit {X : TermTable} {M : SolverModel} {α : Type} {k : Nat} : (l : List (Tm .bool × α)) →
    {y : Tm .bool × α} → l[k]? = some y →
    (∀ (i : Nat) (kk : Tm .bool × α), l[i]? = some kk → X.den M kk.1.id = .bool (decide (i = k))) →
    l.find? (fun kk => (X.den M kk.1.id).toBool) = some y
  | [], _, h, _ => by simp at h
  | z :: l, y, hy, ht => by
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
      subst hy
      simp [ht 0 z rfl, toBool_bool]
    | succ k =>
      have hz : (X.den M z.1.id).toBool = false := by simp [ht 0 z rfl, toBool_bool]
      rw [List.find?_cons, hz]
      exact find_hit (k := k) l (by simpa using hy) (fun i kk h => by simpa using ht (i + 1) kk (by simpa using h))

/-- The live kinds are distinct positions: the request's kind `k`, where live, sits at one position `m` of them. -/
theorem filter_tests {N : Nat} (p : Fin N → Bool) {k : Fin N} (hk : p k = true) :
    ∃ m, ((List.finRange N).filter p)[m]? = some k ∧
      ∀ (i : Nat) (z : Fin N), ((List.finRange N).filter p)[i]? = some z → (z = k ↔ i = m) := by
  have hnd : ((List.finRange N).filter p).Nodup := List.Pairwise.filter p (List.nodup_finRange N)
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 (List.mem_filter.2 ⟨List.mem_finRange k, hk⟩)
  refine ⟨m, hm, fun i z hz => ⟨fun h => ?_, fun h => ?_⟩⟩
  · subst h
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 hz
    exact (hnd.getElem?_inj hi).1 (hz.trans hm.symm)
  · subst h
    rw [hm] at hz
    exact (Option.some.inj hz).symm


end

section
variable (L : Layout) {P : List (AnySite T)}

/-- An own request's step from the state's terms: each live own kind's test on the request with its step, the terms
of the kind whose test holds, and the condition that its run fits. -/
def encodeOwnStep {v : ServiceV T} [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (live : Option (List SiteId)) {t : TermTable} (hs0 : senv.tab.Le t) (data : TmIn t (L.sort v.data))
    (now fresh n q : TmIn t .int) (req : TmIn t (L.sort (.dsl .request [v.event]))) (xs : TablesIn L v.machines t) :
    Grown t (fun u => OwnStepIn L v lf u × TmIn u .bool) :=
  have hshs := lf.inSites chk.reach
  have hshp := lf.shapesHold chk.sites chk.reach
  have hrq : (Found.view ⟨senv.dE, senv.nE, senv.hE⟩ req.tm).Valid t := req.valid.cast _
  (G.mapT (V := fun u (y : Tm .bool × Encoded (OwnKindStep L v lf)) =>
      y.1.Valid u ∧ y.2.out.kind.Valid u ∧ y.2.out.terms.Valid u ∧ y.2.cond.Valid u) (fun y => y)
    (fun h hle => ⟨h.1.le hle, h.2.1.le hle, h.2.2.1.le hle, h.2.2.2.le hle⟩)
    ((List.finRange senv.requests.owns.length).filter fun k => ownLive live senv.requests.owns[k])
    fun {u} hle k _ =>
      (G.is senv.dE (senv.requests.externals.length + k)
        ⟨(Found.view ⟨senv.dE, senv.nE, senv.hE⟩ req.tm).id, hrq.le hle⟩).bind fun h1 c =>
      have l1 := hle.trans h1
      (B.grown (P := OwnKindOk P senv data.tm now.tm fresh.tm n.tm q.tm (Found.view ⟨senv.dE, senv.nE, senv.hE⟩ req.tm)
          xs.val k senv.requests.owns[k]) (encodeOwnKind L P v lf senv senv.requests.externals.length senv.code.service.apply data.tm now.tm
          fresh.tm n.tm q.tm (Found.view ⟨senv.dE, senv.nE, senv.hE⟩ req.tm) xs.val k senv.requests.owns[k]
          (senv.requests.mem_owns k)) (by
        rw [senv.requests.hexternals]
        exact encodeOwnKind_made chk hshs hshp senv senv.ok.code.1.1 k _ _ (hs0.trans l1) (hs0.trans l1)
          (data.valid.le l1) (now.valid.le l1) (fresh.valid.le l1) (n.valid.le l1) (q.valid.le l1)
          (hrq.le l1) (fun p hp => (xs.valid p hp).le l1))).bind fun h2 kr =>
      have hk := kr.holds _ (.refl _)
      .pure ⟨(c.tm, kr.val), c.valid.le h2, hk.1, hk.2.1, hk.2.2.1⟩).bind fun {t1} h1 ls =>
  (G.lit true).bind fun {t2} h2 tb =>
  have l02 := h1.trans h2
  (B.grown _ (foldPick_made (fun k : Tm .bool × Encoded (OwnKindStep L v lf) => (k.1, k.2.out.terms))
    ⟨tb.tm, ⟨data.tm, xs.val, n.tm, [], [], q.tm, []⟩, fresh.tm⟩ ls.ids
    (fun k hk => ⟨(ls.valid k hk).1.le h2, (ls.valid k hk).2.2.1.le h2⟩)
    ⟨tb.valid, ⟨data.valid.le l02, fun p hp => (xs.valid p hp).le l02, n.valid.le l02, by simp [SlotsValid],
      by simp [SlotsValid], q.valid.le l02, by simp [SlotsValid]⟩, fresh.valid.le l02⟩)).bind fun {t3} h3 terms =>
  (G.lit true).bind fun {t4} h4 tt =>
  have l14 := h2.trans (h3.trans h4)
  (G.mapT TmIn.plain Tm.Valid.le ls.ids fun {u} hle k hk =>
    G.ite ⟨k.1.id, (ls.valid k hk).1.le (l14.trans hle)⟩ ⟨k.2.cond.id, (ls.valid k hk).2.2.2.le (l14.trans hle)⟩
      (tt.lift hle)).bind fun {t5} h5 cs =>
  (G.allT cs.ids cs.valid).bind fun {t6} h6 al =>
  have l36 := h4.trans (h5.trans h6)
  have l16 := h2.trans (h3.trans l36)
  .pure (⟨⟨ls.ids.map fun k => (k.1, k.2.out.kind), terms.val⟩, by
    refine ⟨fun kk hkk => ?_, (terms.holds _ (.refl _)).1.le l36⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hkk
    exact ⟨(ls.valid y hy).1.le l16, (ls.valid y hy).2.1.le l16⟩⟩, al)

end

section
variable {L : Layout} {P : List (AnySite T)} {M : SolverModel} {v : ServiceV T}

open TermTable in
/-- An own request's step: its condition is exact for the request's run fitting, and where it holds the fault term
says whether the run faults and otherwise the outputs are those of the run. -/
theorem encodeOwnStep_keeps [Runnable v] (chk : Checked P v) {lf : LayoutFacts v} (senv : ServiceEnv L P v lf)
    (live : Option (List SiteId)) {t : TermTable} (hs0 : senv.tab.Le t) (data : TmIn t (L.sort v.data))
    (now fresh n q : TmIn t .int) (req : TmIn t (L.sort (.dsl .request [v.event]))) (xs : TablesIn L v.machines t) :
    (encodeOwnStep L chk senv live hs0 data now fresh n q req xs).Keeps fun X r =>
      ∀ M, (v.apply.toClosure.fits L.count).1 → (∀ key ∈ L.ownsOf v.event, ownCodesFit L.count (ownShape v P key)) →
      ∀ (a : Step.Acc v) (q0 : Nat) (x : OwnSend v),
        RelV (T := T) L (.dsl .request [v.event]) (RequestV.own x.1) (X.den M req.id) → x.1.Reach P →
        (∀ l, live = some l → x.1.site ∈ l) →
        RelV (T := T) L v.data (Ty.up _ v.data_isStructureFree a.state.data) (X.den M data.id) →
        X.den M now.id = .int a.state.now → X.den M fresh.id = .int (Int.ofNat a.state.fresh) →
        X.den M n.id = .int (Int.ofNat a.state.nextId) → X.den M q.id = .int q0 →
        MachinesRel X M L v.machines xs.val a.state.machines →
        (X.Holds M r.2.tm ↔ ownFits L.count a.state x) ∧
        (X.Holds M r.2.tm → X.den M r.1.val.terms.fault.id = .bool (r.1.val.fault? X M).isSome ∧
          match r.1.val.fault? X M with
          | some f => Step.runOwn a x = .error f
          | none => AccRel X M L lf a r.1.val.terms.done r.1.val.terms.fresh q0 (Step.runOwn a x)) := by
  unfold encodeOwnStep
  refine Grown.Keeps.bind (G.mapT_keeps (R := fun (k : Fin senv.requests.owns.length) X
      (y : Tm .bool × Encoded (OwnKindStep L v lf)) =>
      (∀ M, X.den M y.1.id = .bool ((X.den M req.id).is senv.dE ((L.externalsOf v.event).length + k))) ∧
      OwnKindOk P senv data.tm now.tm fresh.tm n.tm q.tm (Found.view ⟨senv.dE, senv.nE, senv.hE⟩ req.tm) xs.val k
        senv.requests.owns[k] X y.2) (hV := fun h hle => ⟨h.1.le hle, h.2.1.le hle, h.2.2.1.le hle, h.2.2.2.le hle⟩)
    _ _ ?_) fun {t1} h1 ls hls => ?_
  · intro k _ u hle
    refine Grown.Keeps.bind (G.is_keeps _) fun {u1} e1 c hc => ?_
    refine Grown.Keeps.bind (B.grown_keeps _ _) fun {u2} e2 kr hkr => fun X hX => ?_
    dsimp only [Grown.pure] at hX ⊢
    exact ⟨fun M => (hc X (by le_chain) M).trans (by rw [senv.requests.hexternals]; rfl), hkr X hX⟩
  refine Grown.Keeps.bind (G.lit_keeps true) fun {t2} h2 tb htb => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t3} h3 terms hterms => ?_
  refine Grown.Keeps.bind (G.lit_keeps true) fun {t4} h4 tt htt => ?_
  refine Grown.Keeps.bind (G.mapT_keeps (R := fun (k : Tm .bool × Encoded (OwnKindStep L v lf)) X (y : Tm .bool) =>
      ∀ M, X.den M y.id = if (X.den M k.1.id).toBool then X.den M k.2.cond.id else X.den M tt.id) _ _ ?_)
    fun {t5} h5 cs hcs => ?_
  · exact fun k hk u hle X hX M => G.ite_den_at _ _ _ hX M
  refine Grown.Keeps.bind (G.allT_holds _ _) fun {t6} h6 al hal => fun X hX => ?_
  dsimp only [Grown.pure]
  intro M hfA hfit a q0 x hx hreach hlive hdata hnow hfresh hn0 hq0 hms
  have hlsX := hls X (by le_chain)
  obtain ⟨d, nn, hd, k, key, vals, hk, heff, hkey⟩ := (RelWith_dsl L).1 hx
  cases (Prod.mk.inj (Option.some.inj (senv.hE.symm.trans hd))).1
  rw [← senv.requests.howns] at hk
  obtain ⟨hlt, hkk'⟩ := List.getElem?_eq_some_iff.1 hk
  have hlk : ownLive live key = true := by
    unfold ownLive
    cases hl : live with
    | none => rfl
    | some l =>
      have hs := hlive l hl
      simp only [Option.all_some, List.contains_iff_mem]
      generalize x.1 = y at hkey hs
      cases key <;> cases y <;> simp only [OwnKey.Holds] at hkey <;>
        first | exact hkey.elim | (obtain ⟨-, -, -, hsite, -⟩ := hkey; simpa [OwnKey.response, OwnRequestV.site, hsite] using hs)
  obtain ⟨m, hfm, hfu⟩ := filter_tests (fun k : Fin senv.requests.owns.length => ownLive live senv.requests.owns[k])
    (k := ⟨k, hlt⟩) (by simpa [hkk'] using hlk)
  obtain ⟨y, hy, hR⟩ := forall2_getElem? hlsX hfm
  have htests : ∀ (i : Nat) (z : Tm .bool × Encoded (OwnKindStep L v lf)), ls.ids[i]? = some z →
      X.den M z.1.id = .bool (decide (i = m)) := fun i z hz => by
    obtain ⟨k', hk', hR'⟩ := forall2_getElem? (forall2_flip hlsX) hz
    rw [hR'.1 M, heff]
    simp only [Val.is, beq_self_eq_true, Bool.true_and]
    congr 1
    refine decide_eq_decide.2 ((Iff.trans ?_ (hfu i k' hk')))
    exact ⟨fun h => Fin.ext (by dsimp only; omega), fun h => by subst h; rfl⟩
  have htm := htests m y hy
  simp only [decide_true] at htm
  have KM := hR.2.2.2.2 M hfA (hfit _ (senv.requests.mem_owns _)) a q0 x hreach vals heff (by rw [← hkk'] at hkey; exact hkey) hdata hnow hfresh hn0 hq0 hms
  have hcsX := hcs X (by le_chain)
  have hal' : X.Holds M al.tm ↔ ∀ z ∈ cs.ids, X.Holds M z := hal X hX M
  have hcm : X.Holds M al.tm → X.Holds M y.2.cond := fun h => by
    obtain ⟨z, hz, hRz⟩ := forall2_getElem? hcsX hy
    have := hal'.1 h z (List.mem_of_getElem? hz)
    unfold Holds at this ⊢
    rw [hRz M, htm, toBool_bool] at this
    simpa using this
  refine ⟨⟨fun h => KM.1.1 (hcm h), fun h => hal'.2 fun z hz => ?_⟩, fun hc => ?_⟩
  · obtain ⟨kk, hkk, hRz⟩ := forall2_mem_right hcsX z hz
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hkk
    unfold Holds
    rw [hRz M, htests i kk hi, toBool_bool]
    by_cases him : i = m
    · subst him
      rw [hy, Option.some.injEq] at hi
      subst hi
      simp only [decide_true, ↓reduceIte]
      exact KM.1.2 h
    · simp only [him, decide_false, Bool.false_eq_true, ↓reduceIte]
      simp [htt X (by le_chain) M, Val.toBool]
  · have hck := hcm hc
    obtain ⟨hfault, hrun⟩ := KM.2 hck
    have hq : StepTerms.Quiet X M L (⟨tb.tm, ⟨data.tm, xs.val, n.tm, [], [], q.tm, []⟩, fresh.tm⟩ : StepTerms L v lf) :=
      ⟨fun _ _ => ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩,
        fun q0 => ownRel_nil q0, eventsRel_nil⟩
    have hag := (hterms X (by le_chain)).2 M hq |>.2 m y hy fun i z hz => htests i z hz
    have hfk : (OwnStepOut.fault? X M ⟨ls.ids.map fun k => (k.1, k.2.out.kind), terms.val⟩) =
        y.2.out.kind.fault? X M := by
      unfold OwnStepOut.fault?
      rw [find_hit (k := m) (ls.ids.map fun k => (k.1, k.2.out.kind)) (y := (y.1, y.2.out.kind)) (by simp [hy])
        (fun i z hz => by
          rw [List.getElem?_map] at hz
          obtain ⟨z', hz', rfl⟩ := Option.map_eq_some_iff.1 hz
          exact htests i z' hz')]
      rfl
    rw [hfk]
    refine ⟨hag.fault.trans hfault, ?_⟩
    revert hrun
    cases y.2.out.kind.fault? X M with
    | some f => exact id
    | none => exact AccRel.congr hag

end

end Tazuna.Smt
