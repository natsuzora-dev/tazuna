import Tazuna.Smt.InternalStep
import Tazuna.Smt.Cone

/-! The internal step for whichever own effect a queue place holds: `Step.runOwn` picks the service's command or query
by the effect's name and types, and the encoder makes the same choice per own kind, statically (`ownShape`), with the
program's site of the kind's `on_answer`. Each kind's internal step is encoded from the effect term's fields, and the
kinds are merged by the variant test of the effect term: exactly one kind's test holds for an own effect, so the
merged terms denote that kind's (precedent: the pending entry, whose shape the encoder fixes per kind). -/

namespace Tazuna.Smt

open Tazuna.Ir

/-- The site of `P` of the type `t` that a kept function's code names. -/
def siteFor (P : List AnySite) (t : Ty) (k : SiteKey) : Option ((Γ : List Ty) × DataSite Γ t) :=
  (sitesOf P t).find? fun s => siteMatch s.2 k

theorem siteFor_spec {P : List AnySite} {t : Ty} {k : SiteKey} {Γ : List Ty} {s : DataSite Γ t}
    (h : siteFor P t k = some ⟨Γ, s⟩) : s.any ∈ P ∧ s.site = k.site ∧ Γ = k.Γ := by
  have hm := List.mem_of_find?_eq_some h
  have hs := List.find?_some h
  simp only [siteMatch, Bool.and_eq_true, beq_iff_eq] at hs
  exact ⟨mem_sitesOf.1 hm, hs.1, eq_of_sames hs.2⟩

/-- What the own kind `key` runs, fixed from its name and types: the service's command or query with the program's
site of its `on_answer`, and the types the key's internal step builds values of (`OwnKey.stepTys`) as the command's
and the site's, or nothing for a listed one whose `on_answer` site `P` lacks, which no effect that reaches `P` has
(`siteFor_reach`). -/
inductive OwnShape (v : ServiceV) (key : OwnKey) where
  | command (x : CommandV v.records v.event v.caller) (hx : x ∈ v.commands) (Γ : List Ty)
      (site : DataSite Γ (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event)))
      (htys : key.stepTys = [Ty.nil, Ty.result Ty.nil x.rejection, .tuple Γ])
  | query (x : QueryV v.records v.caller) (hx : x ∈ v.queries) (Γ : List Ty)
      (site : DataSite Γ (Ty.fn [x.output] (.list v.event))) (htys : key.stepTys = [.tuple Γ])
  | unreached (name : String)

/-- The shape of an own kind: the command or query `Step.runOwn` runs for its effects, and the site of `P` its
`on_answer` is written at. None when the service lists no command or query by the kind's name and types: check
rejects a send of one (`Checked.sends`), so the layout of a checked spec has no such kind and the encoder gives a gap for one.
A layout may list kinds the program never builds. -/
def ownShape (v : ServiceV) (P : List AnySite) : (key : OwnKey) → Option (OwnShape v key)
  | .command _ name c i j a =>
    match Ty.same c v.caller, Step.ownCommand (v := v) name i j with
    | some _, some ⟨x, hx, _, hj⟩ =>
      match hs : siteFor P (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event)) a with
      | some ⟨Γ, s⟩ => some (.command x hx Γ s (by simp only [OwnKey.stepTys, hj, (siteFor_spec hs).2.2]))
      | none => some (.unreached name)
    | _, _ => none
  | .query _ name c i o a =>
    match Ty.same c v.caller, Step.ownQuery (v := v) name i o with
    | some _, some ⟨x, hx, _⟩ =>
      match hs : siteFor P (Ty.fn [x.output] (.list v.event)) a with
      | some ⟨Γ, s⟩ => some (.query x hx Γ s (by simp only [OwnKey.stepTys, (siteFor_spec hs).2.2]))
      | none => some (.unreached name)
    | _, _ => none

/-- Whether the functions of the command or query an own kind runs fit their slots; a kind that runs none, or whose
encoding has a gap, asks nothing. -/
def ownCodesFit {v : ServiceV} {key : OwnKey} (S : Ty → Nat) : Option (OwnShape v key) → Prop
  | some (.command x _ _ _ _) => (x.accepts.fits S).1 ∧ (x.decide.fits S).1 ∧ (x.ensures.fits S).1
  | some (.query x _ _ _ _) => (x.accepts.fits S).1 ∧ (x.resolve.fits S).1
  | some (.unreached _) | none => True

/-- The codes' condition of the command or query an own kind runs. -/
def ownCodesT (L : Layout) (P : List AnySite) (v : ServiceV) (key : OwnKey) : Except EncodeGap (TTerm .bool) := do
  match ← need (.layout (.effectKind key.name)) (ownShape v P key) with
  | .unreached _ => pure tt
  | .command x _ _ _ _ => pure (← CommandCode.of L x).2
  | .query x _ _ _ _ => pure (← QueryCode.of L x).2

/-- The outcome terms of one own kind's internal step. -/
inductive OwnKindOut (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) where
  | command (name : String) {rej : Ty} (o : OwnCommandOut L v shs rej)
  | query (name : String) (o : OwnQueryOut L v shs)
  | missing (name : String)

/-- The fault the outcome terms name in the model, or none when the internal step runs to its end. -/
def OwnKindOut.fault? {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} (M : Model) : OwnKindOut L v shs → Option Fault
  | .command name o =>
    if (o.callerOk.denote M).toBool then
      match brokenIn M o.rules with
      | n :: ns => some (.invalidEffect name (.inadmissible (.rules (n :: ns))))
      | [] =>
        match (o.decided.ok.denote M).toBool, brokenIn M o.decided.ensures with
        | true, n :: ns => some (.ensures name (n :: ns))
        | _, _ => none
    else some (.invalidEffect name (.inadmissible .callers))
  | .query name o =>
    if (o.callerOk.denote M).toBool then
      match brokenIn M o.rules with
      | n :: ns => some (.invalidEffect name (.inadmissible (.rules (n :: ns))))
      | [] => none
    else some (.invalidEffect name (.inadmissible .callers))
  | .missing name => some (.invalidEffect name .unlisted)

/-- What an internal step leaves: whether it faults, the events loop's terms after it (any terms on a fault), with
the news, own and event slots of every loop it ran, and the fresh counter. -/
structure StepTerms (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) where
  fault : TTerm .bool
  done : EventsOut L v shs
  fresh : TTerm .int

/-- One own kind's internal step: its outcome terms and what it leaves. -/
structure OwnKindStep (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) where
  kind : OwnKindOut L v shs
  terms : StepTerms L v shs

/-- The terms of `a` where `c` holds and of `b` elsewhere; the slots of `a` count only where `c` holds. -/
def pickTerms {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} (c : TTerm .bool) (a b : StepTerms L v shs) : StepTerms L v shs :=
  ⟨TTerm.share (.ite c a.fault b.fault),
    ⟨TTerm.share (.ite c a.done.records b.done.records), PerMachine.zipWith (fun x y => TTerm.share (.ite c x y)) a.done.tables b.done.tables,
      TTerm.share (.ite c a.done.nextId b.done.nextId), gatePending c a.done.news ++ b.done.news, gateOwns c a.done.owns ++ b.done.owns,
      TTerm.share (.ite c a.done.queued b.done.queued), gateSlots c a.done.events ++ b.done.events⟩,
    TTerm.share (.ite c a.fresh b.fresh)⟩

/-- The terms of an own effect's internal step: each own kind's variant test with its outcome terms, and the merged
terms. -/
structure OwnStepOut (L : Layout) (v : ServiceV) (shs : List (PendingShape v.event)) where
  kinds : List (TTerm .bool × OwnKindOut L v shs)
  terms : StepTerms L v shs

/-- The fault the model's kind names: the outcome terms of the kind whose test holds. -/
def OwnStepOut.fault? {L : Layout} {v : ServiceV} {shs : List (PendingShape v.event)} (M : Model) (o : OwnStepOut L v shs) : Option Fault :=
  (o.kinds.find? fun k => (k.1.denote M).toBool).bind fun k => k.2.fault? M

section
variable (L : Layout) (T : List TypeDecl)

/-- One own kind's internal step for the effect term `eff`, read as the kind's variant `nR + j`: its outcome and step
terms and its condition. The codes' condition of the command or query is `ownCodesT`'s. -/
def encodeOwnKind (P : List AnySite) (v : ServiceV) (shs : List (PendingShape v.event)) (senv : ServiceEnv L v shs) (nR : Nat)
    (apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)) (records : TTerm (L.sort v.records)) (now : TTerm .int) (fresh n q : TTerm .int) (eff : TTerm (.dt senv.dE)) (xs : PerMachine (fun m => TTerm (L.sort m.table)) v.machines)
    (j : Nat) (key : OwnKey) (hk : key ∈ L.ownsOf v.event) : Except EncodeGap (Encoded (OwnKindStep L v shs)) := do
  match ← need (.layout (.effectKind key.name)) (ownShape v P key) with
  -- An unreached kind's terms are never read, so it takes constant terms.
  | .unreached name => pure ⟨⟨.missing name, ⟨tt, ⟨records, xs, n, [], [], q, []⟩, fresh⟩⟩, tt⟩
  | .command x hx Γ site htys =>
    let (cc, _) ← CommandCode.of L x
    let ks ← need (.unencodable (.slots v.caller)) (callerTerms L x.data.origin x.callers)
    let ot := ownOriginT L senv.origin
    let D : Found L (.tuple Γ) := senv.own hk (by simp [htys])
    let σ := tupleCodes D.d Γ site.hΓ site.hF (.sel senv.dE (nR + j) 1 eff) 0
    let (o, c) ← encodeOwnCommand L T v shs senv x hx cc (senv.own hk (by simp [htys]))
      (senv.own hk (by simp [htys])) site σ apply ks records now fresh n q ot (.sel senv.dE (nR + j) 0 eff) xs
    let fault : TTerm .bool := .or (.not o.callerOk)
      (.or (.not (allT (o.rules.map (·.2)))) (.and o.decided.ok (.not (allT (o.decided.ensures.map (·.2))))))
    pure ⟨⟨.command x.name o,
      ⟨fault, o.done, .add fresh (.int 1)⟩⟩, c⟩
  | .query x hx Γ site htys =>
    let (qc, _) ← QueryCode.of L x
    let ks ← need (.unencodable (.slots v.caller)) (callerTerms L x.data.origin x.callers)
    let ot := ownOriginT L senv.origin
    let D : Found L (.tuple Γ) := senv.own hk (by simp [htys])
    let σ := tupleCodes D.d Γ site.hΓ site.hF (.sel senv.dE (nR + j) 1 eff) 0
    let (o, c) ← encodeOwnQuery L T v shs senv x hx qc site σ apply ks records now n q ot (.sel senv.dE (nR + j) 0 eff) xs
    pure ⟨⟨.query x.name o, ⟨.or (.not o.callerOk) (.not (allT (o.rules.map (·.2)))), o.answered, .add fresh (.int 1)⟩⟩,
      c⟩

/-- Whether the cascade asks for the own kind: the step can queue an effect with its answer site (`SymInput.live`), or
the step bounds nothing. -/
def ownLive (live : Option (List SiteId)) (key : OwnKey) : Bool := live.all fun l => l.contains key.answer.site

/-- The internal step for the own effect term `eff`: each own kind the step can queue (`ownLive`), merged by the
variant tests; its condition asks each kind's only where its test holds. Every own kind is encoded, so a gap is the
same whatever the step can queue. -/
def encodeOwnStep (P : List AnySite) (live : Option (List SiteId)) (v : ServiceV) (shs : List (PendingShape v.event))
    (senv : ServiceEnv L v shs)
    (apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)) (records : TTerm (L.sort v.records)) (now : TTerm .int) (fresh n q : TTerm .int) (eff : TTerm (L.sort (.dsl .effect [v.event]))) (xs : PerMachine (fun m => TTerm (L.sort m.table)) v.machines) :
    Except EncodeGap (Encoded (OwnStepOut L v shs)) := do
  let nR := (L.effectsOf v.event).length
  let eff := TTerm.share (Found.view ⟨senv.dE, senv.nE, senv.hE⟩ eff)
  let ks ← (List.finRange (L.ownsOf v.event).length).mapM fun (k : Fin _) => do
    pure (ownLive live (L.ownsOf v.event)[k], TTerm.share (.is senv.dE (nR + k) eff),
      ← encodeOwnKind L T P v shs senv nR apply records now fresh n q eff xs k (L.ownsOf v.event)[k] (List.getElem_mem k.2))
  let ls := (ks.filter (·.1)).map (·.2)
  let base : StepTerms L v shs := ⟨tt, ⟨records, xs, n, [], [], q, []⟩, fresh⟩
  pure ⟨⟨ls.map fun k => (k.1, k.2.out.kind), ls.foldr (fun k t => pickTerms k.1 k.2.out.terms t) base⟩,
    allT (ls.map fun k => .ite k.1 k.2.cond tt)⟩

end

/-! What fits for an own effect's internal step, in `Step.runOwn`'s terms. -/

section
variable {v : ServiceV}

/-- Whether an own command's internal step fits from `s`: what `ownCommand_encode` says its condition holds for. -/
def ownCommandFits (S : Ty → Nat) (T : List TypeDecl) (s : State v) (x : CommandV v.records v.event v.caller)
    (caller : (Ty.origin v.caller).den0) (input : x.input.den0)
    (oa : Fun (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event))) : Prop :=
  let ctx := Step.ctx s s.records caller input
  x.callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 caller) = true →
    x.accepts.appFits S (input, ()) ∧
    (Step.broken (x.accepts.fn (input, ())) = [] →
      x.decide.appFits S (ctx, ()) ∧ ownDecidedFits S T { s with fresh := s.fresh + 1 } x ctx oa (x.decide.fn (ctx, ())))

/-- Whether an own query's internal step fits from `s`: what `ownQuery_encode` says its condition holds for. -/
def ownQueryFits (S : Ty → Nat) (T : List TypeDecl) (s : State v) (x : QueryV v.records v.caller)
    (caller : (Ty.origin v.caller).den0) (input : x.input.den0) (oa : Fun (Ty.fn [x.output] (.list v.event))) : Prop :=
  let ctx := Step.queryContext s s.records caller input
  x.callers.any ((Ty.semWith Dsl.base (Ty.origin v.caller)).2 caller) = true →
    x.accepts.appFits S (input, ()) ∧
    (Step.broken (x.accepts.fn (input, ())) = [] →
      x.resolve.appFits S (ctx, ()) ∧ (oa.fits S).1 ∧ oa.appFits S ⟨x.resolve.fn (ctx, ()), ()⟩ ∧
        eventsFit S T s (oa.fn ⟨x.resolve.fn (ctx, ()), ()⟩))

/-- Whether an own effect's internal step fits from `s`, for the command or query `Step.runOwn` runs. -/
def ownFits (S : Ty → Nat) (T : List TypeDecl) (s : State v) : OwnEffectV v.event → Prop
  | .command name c i j value onAnswer =>
    match Ty.same c v.caller, Step.ownCommand (v := v) name i j with
    | some _, some ⟨x, _, hi, hj⟩ => ownCommandFits S T s x Step.own (cast (congrArg Ty.den0 hi) value) (hj ▸ onAnswer)
    | _, _ => True
  | .query name c i o value onAnswer =>
    match Ty.same c v.caller, Step.ownQuery (v := v) name i o with
    | some _, some ⟨x, _, hi, ho⟩ => ownQueryFits S T s x Step.own (cast (congrArg Ty.den0 hi) value) (ho ▸ onAnswer)
    | _, _ => True

end

section
variable {L : Layout} {T : List TypeDecl} {M : Model} {v : ServiceV}

/-- A function that reaches `P` is found at its own site and captures' types: a kind of an effect that reaches `P`
always has its site. -/
theorem siteFor_reach {P : List AnySite} {t : Ty} {k : SiteKey} {f : Fun t} (hP : f.asSite ∈ P)
    (hs : f.source.site = k.site) (hΓ : f.Γ = k.Γ) : siteFor P t k ≠ none := by
  intro h
  have := List.find?_eq_none.1 h _ (mem_sitesOf_self hP)
  simp only [siteMatch] at this
  simp only [hs, beq_self_eq_true, Bool.true_and] at this
  exact this (hΓ ▸ Ty_sames_self _)

theorem ownCommand_isSome {n : String} {i j : Ty}
    (h : (v.commands.any fun x => x.name == n && (Ty.same i x.input).isSome && (Ty.same j x.rejection).isSome) = true) :
    (Step.ownCommand (v := v) n i j).isSome = true := by
  obtain ⟨x, hx, hp⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨hn, hi⟩, hj⟩ := hp
  unfold Step.ownCommand
  rw [List.findSome?_isSome_iff]
  refine ⟨⟨x, hx⟩, List.mem_attach _ _, ?_⟩
  obtain ⟨⟨hi'⟩, e1⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨⟨hj'⟩, e2⟩ := Option.isSome_iff_exists.1 hj
  simp only [hn, beq_self_eq_true, ite_true, e1, e2, Option.isSome_some]

theorem ownQuery_isSome {n : String} {i o : Ty}
    (h : (v.queries.any fun x => x.name == n && (Ty.same i x.input).isSome && (Ty.same o x.output).isSome) = true) :
    (Step.ownQuery (v := v) n i o).isSome = true := by
  obtain ⟨x, hx, hp⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨hn, hi⟩, ho⟩ := hp
  unfold Step.ownQuery
  rw [List.findSome?_isSome_iff]
  refine ⟨⟨x, hx⟩, List.mem_attach _ _, ?_⟩
  obtain ⟨⟨hi'⟩, e1⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨⟨ho'⟩, e2⟩ := Option.isSome_iff_exists.1 ho
  simp only [hn, beq_self_eq_true, ite_true, e1, e2, Option.isSome_some]

theorem fault_command {shs : List (PendingShape v.event)} (name : String) {rej : Ty} (o : OwnCommandOut L v shs rej) :
    (TTerm.or (.not o.callerOk) (.or (.not (allT (o.rules.map (·.2))))
      (.and o.decided.ok (.not (allT (o.decided.ensures.map (·.2))))))).raw.denote M = .bool ((OwnKindOut.command name o).fault? M).isSome := by
  simp only [TTerm.raw, Term.denote, allT_rules, OwnKindOut.fault?, TTerm.denote, toBool_bool]
  cases (o.callerOk.raw.denote M).toBool
  · rfl
  · cases brokenIn M o.rules with
    | cons n ns => rfl
    | nil => cases (o.decided.ok.raw.denote M).toBool <;> cases brokenIn M o.decided.ensures <;> rfl

theorem fault_query {shs : List (PendingShape v.event)} (name : String) (o : OwnQueryOut L v shs) :
    (TTerm.or (.not o.callerOk) (.not (allT (o.rules.map (·.2))))).raw.denote M =
      .bool ((OwnKindOut.query name o).fault? M).isSome := by
  simp only [TTerm.raw, Term.denote, allT_rules, OwnKindOut.fault?, TTerm.denote, toBool_bool]
  cases (o.callerOk.raw.denote M).toBool
  · rfl
  · cases brokenIn M o.rules <;> rfl

-- SMT-LIB leaves a selector on a field its constructor lacks to the model, and the default stands for that value.
set_option linter.tazuna.silentDefault false in
/-- One own kind's internal step, for an own effect of the kind: where its functions fit (`ownCodesFit`), the condition
holds exactly when the internal step `Step.runOwn` runs fits (`ownFits`); wherever it holds, the fault term holds
exactly when the outcome terms name a fault, which is `Step.runOwn`'s, and otherwise the internal step runs to its end
with what the step terms denote (`AccRel`). -/
theorem ownKind_encode {P : List AnySite} (chk : Checked P T v)
    {shs : List (PendingShape v.event)} (hshs : ∀ sh ∈ shs, sh.InSites P) (hshp : ShapesHold shs v.declared)
    (a : Step.Acc v)
    {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} {ca : TTerm .bool} (happ : v.apply.code L = .ok (apply, ca))
    (hca : Holds M ca)
    (senv : ServiceEnv L v shs)
    {records : TTerm (L.sort v.records)} {now : TTerm .int} {fresh n q : TTerm .int} {eff : TTerm (.dt senv.dE)} {xs : PerMachine (fun m => TTerm (L.sort m.table)) v.machines} {q0 : Nat}
    (hrec : RelV L v.records (Ty.up _ v.records_data a.state.records) (records.raw.denote M))
    (hnow : now.raw.denote M = .int a.state.now) (hfresh : fresh.raw.denote M = .int (Int.ofNat a.state.fresh))
    (hn : n.raw.denote M = .int (Int.ofNat a.state.nextId)) (hq : q.raw.denote M = .int q0)
    (hms : MachinesRel M L T v.machines xs a.state.machines)
    {j : Nat} {key : OwnKey} (x : OwnEffectV v.event) (hreach : x.Reach P) {vals : List Val}
    (heff : eff.raw.denote M = .ctor senv.dE ((L.effectsOf v.event).length + j) vals) (hkey : key.Holds L x vals)
    {ko : OwnKindOut L v shs} {st : StepTerms L v shs} {c : TTerm .bool} {hk : key ∈ L.ownsOf v.event}
    (henc : encodeOwnKind L T P v shs senv (L.effectsOf v.event).length apply records now fresh n q eff xs j key hk =
      .ok ⟨⟨ko, st⟩, c⟩)
    (hfit : ownCodesFit L.count (ownShape v P key)) :
    (Holds M c ↔ ownFits L.count T a.state x) ∧
    (Holds M c → st.fault.raw.denote M = .bool (ko.fault? M).isSome ∧
      match ko.fault? M with
      | some f => Step.runOwn T a x = .error f
      | none => AccRel M L T shs a st.done st.fresh q0 (Step.runOwn T a x)) := by
  have hsel : ∀ i, (Term.sel senv.dE ((L.effectsOf v.event).length + j) i eff.raw).denote M = vals[i]?.getD default :=
    fun i => sel_ctor i heff
  unfold encodeOwnKind at henc
  obtain ⟨sh, hsh, henc⟩ := bind_ok.1 henc
  replace hsh := need_ok.1 hsh
  rw [hsh] at hfit
  cases key with
  | command e name c0 i jj a0 =>
    cases x with
    | query => exact hkey.elim
    | command name' c' i' j' value onAnswer =>
    obtain ⟨rfl, rfl, rfl, rfl, hsite, hΓ, vi, va, rfl, hvi, hva⟩ := hkey
    unfold ownShape at hsh
    unfold Step.runOwn ownFits
    dsimp only at hsh ⊢
    revert hsh
    generalize hoc : Ty.same c' v.caller = oc
    generalize Step.ownCommand (v := v) name' i' j' = ox
    intro hsh
    cases oc with
    | none => cases ox <;> (dsimp only at hsh; cases hsh)
    | some hc =>
    cases ox with
    | none => dsimp only at hsh; cases hsh
    | some xx =>
    obtain ⟨hc⟩ := hc
    obtain ⟨x, hmem, hi, hj⟩ := xx
    subst hc hi hj
    dsimp only at hsh ⊢
    split at hsh
    case h_2 hsf => exact absurd hsf (siteFor_reach hreach.1 hsite hΓ)
    rename_i Γ s hsf
    cases hsh
    obtain ⟨⟨cc, cx⟩, hcc, henc⟩ := bind_ok.1 henc
    obtain ⟨ks, hks, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨o, c'⟩, hoe, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    have hd := CommandV.data x
    obtain ⟨hsP, hss, hsΓ⟩ := siteFor_spec hsf
    obtain ⟨⟨oΓ, ⟨os, oG, odefs, ohΓ, ohF, obody⟩, oenv⟩, oht⟩ := onAnswer
    dsimp only at hsite hΓ
    obtain ⟨e, hA⟩ := Fun.eq_siteFn chk.sites ⟨⟨oΓ, ⟨os, oG, odefs, ohΓ, ohF, obody⟩, oenv⟩, oht⟩ s hreach.1 hsP (hsite.trans hss.symm)
    dsimp only at e hA
    subst e
    obtain ⟨d', n', vals', hd', rfl, hrds⟩ := hva
    obtain rfl := find_det hd' (senv.own hk (by simp [OwnKey.stepTys, hsΓ])).h
    have hσ' : Rels M L _ (Ty.up _ s.hΓ oenv) (tupleCodes _ _ s.hΓ s.hF (TTerm.sel senv.dE ((L.effectsOf v.event).length + j) 1 eff) 0) :=
      tupleCodes_rels _ _ _ [] vals' _ (by simp only [TTerm.raw]; rw [hsel]; rfl) (relDs_up _ s.hΓ oenv vals' hrds)
    have hks' : callerTerms L hd.origin x.callers = some ks := need_ok.1 hks
    have hsc := ownOriginT_rel hd.origin senv.origin (M := M)
    have hsi : RelV L x.input (Ty.up _ hd.input value)
        ((TTerm.sel (s := L.sort x.input) senv.dE ((L.effectsOf v.event).length + j) 0 eff).raw.denote M) := by
      show RelV _ _ _ ((Term.sel senv.dE _ 0 eff.raw).denote M)
      rw [hsel]; exact relD_up _ _ _ _ hvi
    have E := ownCommand_encode chk hshs hshp a x Step.own value hcc ((commandCode_exact hcc).2 hfit) happ hca s oenv hσ'
      (notFn_of_holdsFns s.hF) hks' senv hrec hnow hfresh hn hq hms hsc hsi hoe
    simp only [cast_eq]
    rw [show (⟨⟨oΓ, ⟨os, oG, odefs, ohΓ, ohF, obody⟩, oenv⟩, oht⟩ : Fun _) = s.fn oenv from hA]
    refine ⟨E.1, fun hc => ?_⟩
    have H := E.2 hc
    refine ⟨fault_command x.name o, ?_⟩
    simp only [OwnKindOut.fault?, TTerm.denote]
    split at H
    · rename_i hco
      simp only [hco, ite_true]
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
          have hnone : (match (o.decided.ok.raw.denote M).toBool, brokenIn M o.decided.ensures with
              | true, n :: ns => some (Fault.ensures x.name (n :: ns))
              | _, _ => none) = none := by
            split
            · rename_i n ns hok hb'; exact (hne n ns hok hb').elim
            · rfl
          rw [hnone]
          exact H
    · rename_i hco
      simp only [hco, Bool.false_eq_true, ite_false]
      exact H
  | query e name c0 i o a0 =>
    cases x with
    | command => exact hkey.elim
    | query name' c' i' j' value onAnswer =>
    obtain ⟨rfl, rfl, rfl, rfl, hsite, hΓ, vi, va, rfl, hvi, hva⟩ := hkey
    unfold ownShape at hsh
    unfold Step.runOwn ownFits
    dsimp only at hsh ⊢
    revert hsh
    generalize hoc : Ty.same c' v.caller = oc
    generalize Step.ownQuery (v := v) name' i' j' = ox
    intro hsh
    cases oc with
    | none => cases ox <;> (dsimp only at hsh; cases hsh)
    | some hc =>
    cases ox with
    | none => dsimp only at hsh; cases hsh
    | some xx =>
    obtain ⟨hc⟩ := hc
    obtain ⟨x, hmem, hi, hj⟩ := xx
    subst hc hi hj
    dsimp only at hsh ⊢
    split at hsh
    case h_2 hsf => exact absurd hsf (siteFor_reach hreach.1 hsite hΓ)
    rename_i Γ s hsf
    cases hsh
    obtain ⟨⟨qc, cx⟩, hqc, henc⟩ := bind_ok.1 henc
    obtain ⟨ks, hks, henc⟩ := bind_ok.1 henc
    obtain ⟨⟨o, c'⟩, hoe, henc⟩ := bind_ok.1 henc
    cases pure_ok.1 henc
    have hd := QueryV.data x
    obtain ⟨hsP, hss, hsΓ⟩ := siteFor_spec hsf
    obtain ⟨⟨oΓ, ⟨os, oG, odefs, ohΓ, ohF, obody⟩, oenv⟩, oht⟩ := onAnswer
    dsimp only at hsite hΓ
    obtain ⟨e, hA⟩ := Fun.eq_siteFn chk.sites ⟨⟨oΓ, ⟨os, oG, odefs, ohΓ, ohF, obody⟩, oenv⟩, oht⟩ s hreach.1 hsP (hsite.trans hss.symm)
    dsimp only at e hA
    subst e
    obtain ⟨d', n', vals', hd', rfl, hrds⟩ := hva
    obtain rfl := find_det hd' (senv.own hk (by simp [OwnKey.stepTys, hsΓ])).h
    have hσ' : Rels M L _ (Ty.up _ s.hΓ oenv) (tupleCodes _ _ s.hΓ s.hF (TTerm.sel senv.dE ((L.effectsOf v.event).length + j) 1 eff) 0) :=
      tupleCodes_rels _ _ _ [] vals' _ (by simp only [TTerm.raw]; rw [hsel]; rfl) (relDs_up _ s.hΓ oenv vals' hrds)
    have hks' : callerTerms L hd.origin x.callers = some ks := need_ok.1 hks
    have hsc := ownOriginT_rel hd.origin senv.origin (M := M)
    have hsi : RelV L x.input (Ty.up _ hd.input value)
        ((TTerm.sel (s := L.sort x.input) senv.dE ((L.effectsOf v.event).length + j) 0 eff).raw.denote M) := by
      show RelV _ _ _ ((Term.sel senv.dE _ 0 eff.raw).denote M)
      rw [hsel]; exact relD_up _ _ _ _ hvi
    have E := ownQuery_encode chk hshs hshp a x Step.own value hqc ((queryCode_exact hqc).2 hfit) happ hca s oenv hσ'
      (notFn_of_holdsFns s.hF) (chk.outputs x hmem) hks' senv
      hrec hnow hfresh hn hq hms hsc hsi hoe
    simp only [cast_eq]
    rw [show (⟨⟨oΓ, ⟨os, oG, odefs, ohΓ, ohF, obody⟩, oenv⟩, oht⟩ : Fun _) = s.fn oenv from hA]
    refine ⟨E.1, fun hc => ?_⟩
    have H := E.2 hc
    refine ⟨fault_query x.name o, ?_⟩
    simp only [OwnKindOut.fault?, TTerm.denote]
    split at H
    · rename_i hco
      simp only [hco, ite_true]
      split at H
      · rename_i n ns hb
        simp only [hb]
        exact H
      · rename_i hb
        simp only [hb]
        exact H
    · rename_i hco
      simp only [hco, Bool.false_eq_true, ite_false]
      exact H

theorem machinesRel_congr : (ms : List (MachineV v.records v.event)) → (xs ys : PerMachine (fun m => TTerm (L.sort m.table)) ms) →
    (sms : Step.Machines ms) → Term.denotes M (tableTerms xs) = Term.denotes M (tableTerms ys) →
    MachinesRel M L T ms xs sms → MachinesRel M L T ms ys sms
  | [], .nil, .nil, .nil, _, h => h
  | _ :: ms, .cons _ xs, .cons _ ys, .cons _ sms, he, h => by
    obtain ⟨⟨tbl, ht, hs⟩, h⟩ := h
    simp only [tableTerms, Term.denotes, List.cons.injEq] at he
    exact ⟨⟨tbl, he.1 ▸ ht, hs⟩, machinesRel_congr ms xs ys sms he.2 h⟩

/-- Two step terms say the same in the model: the same values, and slots holding the same news, own effects and
events. -/
structure Agrees (M : Model) (L : Layout) (e : Ty) {shs : List (PendingShape v.event)} (a b : StepTerms L v shs) : Prop where
  fault : a.fault.raw.denote M = b.fault.raw.denote M
  fresh : a.fresh.raw.denote M = b.fresh.raw.denote M
  records : a.done.records.raw.denote M = b.done.records.raw.denote M
  nextId : a.done.nextId.raw.denote M = b.done.nextId.raw.denote M
  queued : a.done.queued.raw.denote M = b.done.queued.raw.denote M
  news : ∀ ds effs n0, NewsRel M L shs ds b.done.news effs n0 →
    NewsRel M L shs ds a.done.news effs n0
  owns : ∀ (os : List (OwnEffectV v.event)) q0, OwnRel M L b.done.owns os q0 → OwnRel M L a.done.owns os q0
  events : ∀ evs : List v.event.den0, EventsRel M L b.done.events evs → EventsRel M L a.done.events evs

theorem AccRel.congr {shs : List (PendingShape v.event)} {a b : StepTerms L v shs} (hab : Agrees M L v.event a b)
    (ht : Term.denotes M (tableTerms a.done.tables) = Term.denotes M (tableTerms b.done.tables))
    {acc : Step.Acc v} {q0 : Nat}
    {r : Except Fault (Step.Acc v)} (h : AccRel M L T shs acc b.done b.fresh q0 r) :
    AccRel M L T shs acc a.done a.fresh q0 r := by
  obtain ⟨recs, ms, fr, evs, effs, os, hr, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨recs, ms, fr, evs, effs, os, hr, hab.records ▸ h1, machinesRel_congr _ _ _ _ ht.symm h2, hab.fresh ▸ h3,
    hab.nextId ▸ h4, hab.news _ _ _ h5, hab.queued ▸ h6, hab.owns _ _ h7, hab.events _ h8⟩

theorem pick_tables {r e : Ty} {c : TTerm .bool} {bc : Bool} (hc : c.raw.denote M = .bool bc) : {ms : List (MachineV r e)} →
    (A B : PerMachine (fun m => TTerm (L.sort m.table)) ms) →
    Term.denotes M (tableTerms (PerMachine.zipWith (fun x y => TTerm.share (.ite c x y)) A B)) =
      Term.denotes M (tableTerms (if bc then A else B))
  | _, .nil, .nil => by cases bc <;> rfl
  | _, .cons x A, .cons y B => by
    have ih := pick_tables hc A B
    cases bc <;> simp_all [PerMachine.zipWith, tableTerms, TTerm.raw_share, TTerm.raw, Term.denotes, Term.denote, toBool_bool]

theorem pick_tables_false {r e : Ty} {c : TTerm .bool} (hc : c.raw.denote M = .bool false) {ms : List (MachineV r e)}
    (A B : PerMachine (fun m => TTerm (L.sort m.table)) ms) :
    Term.denotes M (tableTerms (PerMachine.zipWith (fun x y => TTerm.share (.ite c x y)) A B)) = Term.denotes M (tableTerms B) := by
  simpa using pick_tables hc A B

/-- The terms picked where the flag holds, over terms that write nothing, say of a run what the picked terms say. -/
theorem AccRel.pick {shs : List (PendingShape v.event)} {c : TTerm .bool} (hc : c.raw.denote M = .bool true) {o b : StepTerms L v shs}
    (hb : b.done.news = [] ∧ b.done.owns = [] ∧ b.done.events = []) 
    {acc : Step.Acc v} {q0 : Nat} {r : Except Fault (Step.Acc v)} (h : AccRel M L T shs acc o.done o.fresh q0 r) :
    AccRel M L T shs acc (pickTerms c o b).done (pickTerms c o b).fresh q0 r := by
  obtain ⟨recs, ms, fr, evs, effs, os, hr, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hp {σ : SmtSort} (x y : Term) : (Term.share σ (.ite c.raw x y)).denote M = x.denote M := by simp [Term.denote, hc, toBool_bool]
  refine ⟨recs, ms, fr, evs, effs, os, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [pickTerms, TTerm.raw_share, TTerm.raw, hb.1, hb.2.1, hb.2.2, hp]
  · exact h1
  · exact machinesRel_congr _ _ _ _ (pick_tables hc _ _).symm h2
  · exact h3
  · exact h4
  · simpa using newsRel_gate hc h5
  · exact h6
  · simpa using ownRel_gate hc h7
  · simpa using eventsRel_gate hc h8

/-- Step terms of kinds whose tests all fail write no news, no own effect and no event. -/
theorem fold_none {shs : List (PendingShape v.event)} {e : Ty} (base : StepTerms L v shs)
    (hb : base.done.news = [] ∧ base.done.owns = [] ∧ base.done.events = []) :
    (ks : List (TTerm .bool × StepTerms L v shs)) → (∀ k ∈ ks, k.1.raw.denote M = .bool false) →
    let t := ks.foldr (fun k t => pickTerms k.1 k.2 t) base
    t.fault.raw.denote M = base.fault.raw.denote M ∧ t.fresh.raw.denote M = base.fresh.raw.denote M ∧
      t.done.records.raw.denote M = base.done.records.raw.denote M ∧ t.done.nextId.raw.denote M = base.done.nextId.raw.denote M ∧
      t.done.queued.raw.denote M = base.done.queued.raw.denote M ∧
      Term.denotes M (tableTerms t.done.tables) = Term.denotes M (tableTerms base.done.tables) ∧
      (∀ ds n0, NewsRel M L shs ds t.done.news [] n0) ∧
      (∀ q0, OwnRel M L t.done.owns ([] : List (OwnEffectV v.event)) q0) ∧
        EventsRel M L t.done.events ([] : List v.event.den0)
  | [], _ => by
    simp only [List.foldr_nil, hb]
    exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
      fun _ _ => ⟨[], [], trivial, by simp, by simp [Holds2, occupied, Forall2], [], by simp, trivial⟩,
      fun q0 => ownRel_nil q0, eventsRel_nil⟩
  | (c, a) :: ks, hf => by
    have hc : c.raw.denote M = .bool false := hf (c, a) (by simp)
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := fold_none (e := e) base hb ks (fun k h => hf k (List.mem_cons_of_mem _ h))
    have hpick : ∀ {σ : SmtSort} (x y : Term), (Term.share σ (.ite c.raw x y)).denote M = y.denote M := fun x y => by
      simp [Term.denote, hc, toBool_bool]
    simp only [List.foldr_cons, pickTerms, TTerm.raw_share, TTerm.raw, hpick]
    refine ⟨i1, i2, i3, i4, i5, ?_, fun ds n0 => ?_, fun q0 => ?_, ?_⟩
    · exact (pick_tables_false hc _ _).trans i6
    · exact newsRel_append (newsRel_gate_false (L := L) (shs := shs) (ds := ds) hc n0) (i7 ds n0)
    · exact ownRel_append (ownRel_gate_false (L := L) (e := v.event) hc q0) (i8 q0)
    · exact eventsRel_append (eventsRel_gate_false hc _) i9

/-- Merged step terms agree with those of the one kind whose test holds. -/
theorem fold_hit {shs : List (PendingShape v.event)} {e : Ty} (base : StepTerms L v shs)
    (hb : base.done.news = [] ∧ base.done.owns = [] ∧ base.done.events = []) :
    (ks : List (TTerm .bool × StepTerms L v shs)) → (k : Nat) → {c : TTerm .bool} → {st : StepTerms L v shs} → ks[k]? = some (c, st) →
    (∀ (i : Nat) (kk : TTerm .bool × StepTerms L v shs), ks[i]? = some kk → kk.1.raw.denote M = .bool (decide (i = k))) →
    let t := ks.foldr (fun k t => pickTerms k.1 k.2 t) base
    Agrees M L e t st ∧
      Term.denotes M (tableTerms t.done.tables) = Term.denotes M (tableTerms st.done.tables)
  | [], _, _, _, h, _ => by simp at h
  | (c', a) :: ks, 0, c, st, hk, ht => by
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    have hc : c'.raw.denote M = .bool true := by simpa using ht 0 (c', a) rfl
    obtain ⟨-, -, -, -, -, -, i7, i8, i9⟩ := fold_none (e := e) base hb ks
      (fun kk h => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
        simpa using ht (i + 1) ks[i] (by simp))
    have hpick : ∀ {σ : SmtSort} (x y : Term), (Term.share σ (.ite c'.raw x y)).denote M = x.denote M := fun x y => by
      simp [Term.denote, hc, toBool_bool]
    refine ⟨⟨by simp only [List.foldr_cons, pickTerms, TTerm.raw_share, TTerm.raw, hpick], by simp only [List.foldr_cons, pickTerms, TTerm.raw_share, TTerm.raw, hpick],
      by simp only [List.foldr_cons, pickTerms, TTerm.raw_share, TTerm.raw, hpick], by simp only [List.foldr_cons, pickTerms, TTerm.raw_share, TTerm.raw, hpick],
      by simp only [List.foldr_cons, pickTerms, TTerm.raw_share, TTerm.raw, hpick], fun ds effs n0 h => ?_, fun os q0 h => ?_,
      fun evs h => ?_⟩, ?_⟩
    · have := newsRel_append (newsRel_gate (L := L) hc h) (i7 ds (n0 + effs.length))
      rw [List.append_nil] at this
      exact this
    · have := ownRel_append (ownRel_gate (L := L) hc h) (i8 (q0 + os.length))
      rw [List.append_nil] at this
      exact this
    · have := eventsRel_append (eventsRel_gate hc h) i9
      rw [List.append_nil] at this
      exact this
    · show Term.denotes M (tableTerms (PerMachine.zipWith (fun x y => TTerm.share (.ite c' x y)) a.done.tables
        (List.foldr (fun k t => pickTerms k.1 k.2 t) base ks).done.tables)) = _
      rw [pick_tables hc]
      rfl
  | (c', a) :: ks, j + 1, c, st, hk, ht => by
    have hc : c'.raw.denote M = .bool false := by simpa using ht 0 (c', a) rfl
    obtain ⟨h1, h2⟩ := fold_hit (e := e) base hb ks j (by simpa using hk)
      (fun i kk h => by simpa using ht (i + 1) kk (by simpa using h))
    have hpick : ∀ {σ : SmtSort} (x y : Term), (Term.share σ (.ite c'.raw x y)).denote M = y.denote M := fun x y => by
      simp [Term.denote, hc, toBool_bool]
    refine ⟨⟨(by simp only [List.foldr_cons, pickTerms, TTerm.raw_share, TTerm.raw, hpick]; exact h1.fault), (by simp only [List.foldr_cons, pickTerms, TTerm.raw_share, TTerm.raw, hpick]; exact h1.fresh), (by simp only [List.foldr_cons, pickTerms, TTerm.raw_share, TTerm.raw, hpick]; exact h1.records),
      (by simp only [List.foldr_cons, pickTerms, TTerm.raw_share, TTerm.raw, hpick]; exact h1.nextId), (by simp only [List.foldr_cons, pickTerms, TTerm.raw_share, TTerm.raw, hpick]; exact h1.queued), fun ds effs n0 h => ?_, fun os q0 h => ?_,
      fun evs h => ?_⟩, ?_⟩
    · exact newsRel_append (newsRel_gate_false (L := L) (shs := shs) (ds := ds) hc n0) (h1.news ds effs n0 h)
    · exact ownRel_append (ownRel_gate_false (L := L) (e := v.event) hc q0) (h1.owns os q0 h)
    · exact eventsRel_append (eventsRel_gate_false hc _) (h1.events evs h)
    · show Term.denotes M (tableTerms (PerMachine.zipWith (fun x y => TTerm.share (.ite c' x y)) a.done.tables
        (List.foldr (fun k t => pickTerms k.1 k.2 t) base ks).done.tables)) = _
      rw [pick_tables_false hc]
      exact h2

theorem find_hit {α : Type} {k : Nat} : (l : List (TTerm .bool × α)) → {y : TTerm .bool × α} → l[k]? = some y →
    (∀ (i : Nat) (kk : TTerm .bool × α), l[i]? = some kk → kk.1.raw.denote M = .bool (decide (i = k))) →
    l.find? (fun kk => (kk.1.raw.denote M).toBool) = some y
  | [], _, h, _ => by simp at h
  | z :: l, y, hy, ht => by
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
      subst hy
      simp [ht 0 z rfl, toBool_bool]
    | succ k =>
      have hz : (z.1.raw.denote M).toBool = false := by simp [ht 0 z rfl, toBool_bool]
      rw [List.find?_cons, hz]
      exact find_hit (k := k) l (by simpa using hy) (fun i kk h => by simpa using ht (i + 1) kk (by simpa using h))

/-- Keeping the flagged entries of a list whose tests hold exactly at one flagged index keeps a list whose tests hold
exactly at one index, at that entry. -/
theorem filter_tests {α : Type} {y : TTerm .bool × α} : (ks : List (Bool × TTerm .bool × α)) → (k : Nat) → ks[k]? = some (true, y) →
    (∀ (i : Nat) (z : Bool × TTerm .bool × α), ks[i]? = some z → z.2.1.raw.denote M = .bool (decide (i = k))) →
    ∃ m, ((ks.filter (·.1)).map (·.2))[m]? = some y ∧
      ∀ (i : Nat) (z : TTerm .bool × α), ((ks.filter (·.1)).map (·.2))[i]? = some z → z.1.raw.denote M = .bool (decide (i = m))
  | [], _, h, _ => by simp at h
  | z :: zs, 0, hk, ht => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk
    refine ⟨0, by simp, fun i w hw => ?_⟩
    cases i with
    | zero => simp only [List.filter_cons_of_pos, List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hw
              subst hw; simpa using ht 0 _ rfl
    | succ i =>
      simp only [List.filter_cons_of_pos, List.map_cons, List.getElem?_cons_succ] at hw
      obtain ⟨⟨b, w'⟩, hm, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hw)
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (List.mem_filter.1 hm).1
      simpa using ht (j + 1) _ (by simpa using hj)
  | z :: zs, k + 1, hk, ht => by
    obtain ⟨m, hm, hms⟩ := filter_tests zs k (by simpa using hk) (fun i w hw => by simpa using ht (i + 1) w (by simpa using hw))
    have hz : z.2.1.raw.denote M = .bool false := by simpa using ht 0 z rfl
    cases hb : z.1 with
    | false =>
      refine ⟨m, by simpa [List.filter_cons, hb] using hm, fun i w hw => hms i w (by simpa [List.filter_cons, hb] using hw)⟩
    | true =>
      refine ⟨m + 1, by simpa [List.filter_cons, hb] using hm, fun i w hw => ?_⟩
      cases i with
      | zero =>
        simp only [List.filter_cons, hb, ite_true, List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hw
        subst hw; simpa using hz
      | succ i =>
        simp only [List.filter_cons, hb, ite_true, List.map_cons, List.getElem?_cons_succ] at hw
        simpa using hms i w hw

/-- An own effect's internal step: where every own kind's functions fit and the step can queue the effect's kind
(`ownLive`), the condition holds exactly when the internal step `Step.runOwn` runs fits (`ownFits`); wherever it
holds, the fault term holds exactly when the model's kind names a fault, which is `Step.runOwn`'s, and otherwise the
internal step runs to its end with what the merged terms denote. -/
theorem ownStep_encode {P : List AnySite} (chk : Checked P T v)
    {shs : List (PendingShape v.event)} (hshs : ∀ sh ∈ shs, sh.InSites P) (hshp : ShapesHold shs v.declared)
    (a : Step.Acc v)
    {apply : Code L (Ty.fn [Ty.applyContext v.records, v.event] v.records)} {ca : TTerm .bool} (happ : v.apply.code L = .ok (apply, ca))
    (hca : Holds M ca)
    (senv : ServiceEnv L v shs)
    {records : TTerm (L.sort v.records)} {now : TTerm .int} {fresh n q : TTerm .int} {eff : TTerm (L.sort (.dsl .effect [v.event]))} {xs : PerMachine (fun m => TTerm (L.sort m.table)) v.machines} {q0 : Nat}
    (hrec : RelV L v.records (Ty.up _ v.records_data a.state.records) (records.raw.denote M))
    (hnow : now.raw.denote M = .int a.state.now) (hfresh : fresh.raw.denote M = .int (Int.ofNat a.state.fresh))
    (hn : n.raw.denote M = .int (Int.ofNat a.state.nextId)) (hq : q.raw.denote M = .int q0)
    (hms : MachinesRel M L T v.machines xs a.state.machines)
    (x : OwnEffectV v.event) (hx : RelV L (.dsl .effect [v.event]) (EffectV.own x) (eff.raw.denote M)) (hreach : x.Reach P)
    {live : Option (List SiteId)} (hlive : ∀ l, live = some l → x.site ∈ l)
    {o : OwnStepOut L v shs} {cond : TTerm .bool}
    (henc : encodeOwnStep L T P live v shs senv apply records now fresh n q eff xs = .ok ⟨o, cond⟩)
    (hfit : ∀ key ∈ L.ownsOf v.event, ownCodesFit L.count (ownShape v P key)) :
    (Holds M cond ↔ ownFits L.count T a.state x) ∧
    (Holds M cond → o.terms.fault.raw.denote M = .bool (o.fault? M).isSome ∧
    match o.fault? M with
    | some f => Step.runOwn T a x = .error f
    | none => AccRel M L T shs a o.terms.done o.terms.fresh q0 (Step.runOwn T a x)) := by
  obtain ⟨ks, hks, henc⟩ := bind_ok.1 henc
  cases pure_ok.1 henc
  have hx' : EffRel L (EffectV.own x) (eff.raw.denote M) := hx
  obtain ⟨d, nn, hd, hx'⟩ := hx'
  cases (Prod.mk.inj (Option.some.inj (senv.hE.symm.trans hd))).1
  obtain ⟨k, key, vals, hk, heff, hkey⟩ := hx'
  have hF := mapM_ok _ _ _ hks
  have heff' : (TTerm.share (Found.view ⟨senv.dE, senv.nE, senv.hE⟩ eff)).raw.denote M = .ctor senv.dE ((L.effectsOf v.event).length + k) vals := by
    erw [TTerm.raw_share, Term.denote_share, Found.raw_view]; exact heff
  obtain ⟨hlt, hkk'⟩ := List.getElem?_eq_some_iff.1 hk
  have hzk : (List.finRange (L.ownsOf v.event).length)[k]? = some ⟨k, hlt⟩ := by simp [hlt]
  have hlk : ownLive live key = true := by
    unfold ownLive
    cases hl : live with
    | none => rfl
    | some l =>
      have hs := hlive l hl
      simp only [Option.all_some, List.contains_iff_mem]
      cases key <;> cases x <;> simp only [OwnKey.Holds] at hkey <;>
        first | exact hkey.elim | (obtain ⟨-, -, -, -, hsite, -⟩ := hkey; simpa [OwnKey.answer, OwnEffectV.site, hsite] using hs)
  obtain ⟨kk, hkk, hR⟩ := forall2_getElem? hF hzk
  obtain ⟨⟨⟨ko, st⟩, c⟩, hkind, hR⟩ := bind_ok.1 hR
  cases pure_ok.1 hR
  replace hkind : encodeOwnKind L T P v shs senv (L.effectsOf v.event).length apply records now fresh n q (TTerm.share (Found.view ⟨senv.dE, senv.nE, senv.hE⟩ eff))
      xs k key (List.mem_of_getElem? hk) = .ok ⟨⟨ko, st⟩, c⟩ := by
    subst hkk'; exact hkind
  have htests : ∀ (i : Nat) (y : Bool × TTerm .bool × Encoded (OwnKindStep L v shs)), ks[i]? = some y →
      y.2.1.raw.denote M = .bool (decide (i = k)) := by
    intro i y hy
    obtain ⟨i', hz, hR'⟩ := forall2_getElem? (forall2_flip hF) hy
    obtain ⟨_, -, hR'⟩ := bind_ok.1 hR'
    cases pure_ok.1 hR'
    obtain ⟨_, he⟩ := List.getElem?_eq_some_iff.1 hz
    have hv : i'.val = i := by rw [← he]; simp
    simp only [hv, TTerm.raw_share, TTerm.raw, Found.view, TTerm.raw_cast, Term.denote_share, Term.denote, heff, beq_self_eq_true, Bool.true_and]
    congr 1
    by_cases h : i = k
    · subst h; simp
    · simp [h, Ne.symm h]
  simp only [Fin.getElem_fin, hkk', hlk] at hkk
  obtain ⟨m, hlm, hltests⟩ := filter_tests ks k hkk htests
  generalize hls : (ks.filter (·.1)).map (·.2) = ls at hlm hltests
  have hcxk := hfit key (List.mem_of_getElem? hk)
  refine ⟨?_, fun hc => ?_⟩
  · rw [← (ownKind_encode chk hshs hshp a happ hca senv hrec hnow hfresh hn hq hms x
      hreach heff' hkey hkind hcxk).1, holds_allT]
    have htk := hltests m _ hlm
    simp only [decide_true, TTerm.raw_share, TTerm.raw, Found.view, TTerm.raw_cast] at htk
    constructor
    · intro h
      have := (holds_ite _ _ _).1 (h _ (List.mem_map.2 ⟨_, List.mem_of_getElem? hlm, rfl⟩))
      simpa [htk, toBool_bool] using this
    · intro h t ht
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ht
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
      have hti := hltests i ls[i] (List.getElem?_eq_getElem hi)
      rw [holds_ite, hti, toBool_bool]
      by_cases him : i = m
      · subst him
        rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hlm
        simp only [decide_true, ite_true]
        rw [hlm]; exact h
      · simp only [him, decide_false, Bool.false_eq_true, ite_false]
        exact holds_tt
  · have hcall := (holds_allT _).1 hc _ (List.mem_map.2 ⟨_, List.mem_of_getElem? hlm, rfl⟩)
    have htk := hltests m _ hlm
    simp only [decide_true, TTerm.raw_share, TTerm.raw, Found.view, TTerm.raw_cast] at htk
    have hck : Holds M c := by
      have := (holds_ite _ _ _).1 hcall
      simpa [htk, toBool_bool] using this
    obtain ⟨hfault, hrun⟩ := (ownKind_encode chk hshs hshp a happ hca senv hrec hnow hfresh hn hq
      hms x hreach heff' hkey hkind hcxk).2 hck
    obtain ⟨hag, htab⟩ := fold_hit (e := v.event) (M := M) (L := L) ⟨tt, ⟨records, xs, n, [], [], q, []⟩, fresh⟩ ⟨rfl, rfl, rfl⟩
      (ls.map fun k => (k.1, k.2.out.terms)) m (c := TTerm.share (.is senv.dE ((L.effectsOf v.event).length + k) (TTerm.share (Found.view ⟨senv.dE, senv.nE, senv.hE⟩ eff))))
      (st := st) (by simp [hlm])
      (fun i y hy => by
        rw [List.getElem?_map] at hy
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
        exact hltests i z hz)
    rw [List.foldr_map] at hag htab
    have hfk : (OwnStepOut.fault? M ⟨ls.map fun k => (k.1, k.2.out.kind),
        ls.foldr (fun k t => pickTerms k.1 k.2.out.terms t) ⟨tt, ⟨records, xs, n, [], [], q, []⟩, fresh⟩⟩) =
        ko.fault? M := by
      unfold OwnStepOut.fault?
      rw [find_hit (k := m) (ls.map fun k => (k.1, k.2.out.kind))
        (y := (TTerm.share (.is senv.dE ((L.effectsOf v.event).length + k) (TTerm.share (Found.view ⟨senv.dE, senv.nE, senv.hE⟩ eff))), ko)) (by simp [hlm])
        (fun i y hy => by
          rw [List.getElem?_map] at hy
          obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
          exact hltests i z hz)]
      rfl
    rw [hfk]
    refine ⟨hag.fault.trans hfault, ?_⟩
    revert hrun
    cases ko.fault? M with
    | some f => exact id
    | none =>
      intro hdone
      exact AccRel.congr hag htab hdone

end

end Tazuna.Smt
