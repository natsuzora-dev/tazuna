import Tazuna.Semantics.Builtin
import Tazuna.Semantics.Uses
import Tazuna.Semantics.FaultSends

namespace Tazuna.Ir

def Fun.closed {t : Ty} (body : Expr [] [] t) (ht : t.isData = true := by rfl) : Fun t := ⟨⟨[], ⟨⟨⟨"", 0⟩, "", ""⟩, [], .nil, rfl, rfl, body⟩, ()⟩, ht⟩

def EffectFun.closed {ps : List Ty} {r : Ty} (body : Expr [] [] (.fn ps r)) (hps : (Ty.tuple ps).isData = true := by rfl)
    (hr : r.isData = false := by rfl) : EffectFun ps r :=
  ⟨⟨[], ⟨⟨⟨"", 0⟩, "", ""⟩, [], .nil, rfl, rfl, body⟩, ()⟩, hps, hr⟩

end Tazuna.Ir

namespace Tazuna.Ir.StepExamples

open Step

private def I (x : Int) : Int := x
private def ruleV {t : Ty} (n : String) (body : Expr [] [t] Ty.bool) (h : inDomain n = true := by decide)
    (ht : (Ty.fn [t] Ty.bool).isData = true := by rfl) : RuleV t :=
  { name := ⟨n, h⟩, holds := .closed (.lam body) ht, place := default }
private def recordsE {Γ : List Ty} (x : Expr [] Γ (Ty.commandContext .int .int .int)) : Expr [] Γ .int :=
  .field (ft := .int) "records" 0 (by simp) x
private def inputE {Γ : List Ty} (x : Expr [] Γ (Ty.commandContext .int .int .int)) : Expr [] Γ .int :=
  .field (ft := .int) "input" 2 (by simp) x
private def applyRecordsE {Γ : List Ty} {r : Ty} (x : Expr [] Γ (Ty.applyContext r)) : Expr [] Γ r :=
  .field (ft := r) "records" 0 (by simp) x
private def queryRecordsE {Γ : List Ty} (x : Expr [] Γ (Ty.queryContext .int .int .int)) : Expr [] Γ .int :=
  .field (ft := .int) "records" 0 (by simp) x

private def iteE {Γ : List Ty} {r : Ty} (c : Expr [] Γ Ty.bool) (a b : Expr [] Γ r) : Expr [] Γ r :=
  .case c (.cons (.bool true) a (.cons (.bool false) b .nil))
    ⟨4, rfl⟩
private def mctxE {Γ : List Ty} {k st r : Ty} (label : String) (n : Fin 4) (x : Expr [] Γ (Ty.machineContext r k st)) :
    Expr [] Γ ([r, k, st, .point .ms].get n) :=
  .field label n.val (by intro fs h; simp at h; subst h; rcases n with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | rfl | omega) x
private def tctxE {Γ : List Ty} {k st r : Ty} (label : String) (n : Fin 3) (x : Expr [] Γ (Ty.timerContext r k st)) :
    Expr [] Γ ([r, k, st].get n) :=
  .field label n.val (by intro fs h; simp at h; subst h; rcases n with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | rfl | omega) x
private def enterE {Γ : List Ty} {st : Ty} (x : Expr [] Γ st) : Expr [] Γ (Ty.next st) :=
  .ctor (vs := [⟨"Stay", []⟩, ⟨"Enter", [⟨none, st⟩]⟩]) ⟨1, by simp⟩ (.cons x .nil)
private def noTimersE {Γ : List Ty} {st : Ty} : Expr [] Γ (Ty.option (Ty.timer st)) :=
  .ctor (vs := [⟨"Some", [⟨none, Ty.timer st⟩]⟩, ⟨"None", []⟩]) ⟨1, by simp⟩ .nil
private def timerE {Γ : List Ty} {st : Ty} (d : Expr [] Γ (.point .ms)) (x : Expr [] Γ st) :
    Expr [] Γ (Ty.option (Ty.timer st)) :=
  .ctor (vs := [⟨"Some", [⟨none, Ty.timer st⟩]⟩, ⟨"None", []⟩]) ⟨0, by simp⟩ (.cons (.ctor (vs := [⟨"Timer", [⟨some "at", .point .ms⟩, ⟨some "enter", st⟩]⟩]) ⟨0, by simp⟩
    (.cons d (.cons x .nil))) .nil)

private def someE {Γ : List Ty} {t : Ty} (x : Expr [] Γ t) : Expr [] Γ (Ty.option t) :=
  .ctor (vs := [⟨"Some", [⟨none, t⟩]⟩, ⟨"None", []⟩]) ⟨0, by simp⟩ (.cons x .nil)
private def keptE {Γ : List Ty} {t : Ty} (n : Nat) (body : Expr [] [] t) (ht : t.isData = true := by rfl) :
    Expr [] Γ (.dsl .closure [t]) :=
  .close ⟨⟨"examples", n⟩, "", ""⟩ .nil rfl rfl ht body

def pingE {Γ : List Ty} : Expr [] Γ (.dsl .effect [.int]) :=
  .call (.prim .requestCommand [.int, .str, .int, .str, .nil] rfl default)
    (.cons (.call (.prim .externalCommand [.str, .int, .str, .nil] rfl default) (.cons (.str (str! "ping")) .nil))
      (.cons (.str (str! "hi"))
        (.cons (keptE 1 (.lam (.case (.var .here)
          (.cons (.ctor (vs := [⟨"Ok", [⟨none, .int⟩]⟩, ⟨"Error", [⟨none, .str⟩]⟩]) ⟨0, by decide⟩ (.cons .wild .nil)) (.list (.cons (.int 1) .nil))
            (.cons (.ctor (vs := [⟨"Ok", [⟨none, .int⟩]⟩, ⟨"Error", [⟨none, .str⟩]⟩]) ⟨1, by decide⟩ (.cons .wild .nil)) (.list .nil) .nil)) ⟨4, rfl⟩)))
          .nil)))

private abbrev watchT : Ty := .tuple [.int, Ty.option (.point .ms)]
private def countE {Γ : List Ty} (x : Expr [] Γ watchT) : Expr [] Γ .int := .index x ⟨0, by decide⟩
private def dueE {Γ : List Ty} (x : Expr [] Γ watchT) : Expr [] Γ (Ty.option (.point .ms)) := .index x ⟨1, by decide⟩

def watch : MachineV .int .int :=
  { name := "watch", key := .int, state := watchT,
    instances := .closed (.lam (.call (.prim .bagFromList [.int] rfl default)
      (.cons (iteE (.bin .lt (.int 0) (.var .here)) (.list (.cons (.int 0) .nil)) (.list .nil)) .nil))),
    initial := ((0 : Int), .inr (.inl ()), ()),
    on := .closed (.lam (enterE (.tuple (.cons (.bin .add (countE (mctxE "state" 2 (.var .here))) (.int 1))
      (.cons (someE (.call (.prim .instantAdd [] rfl default) (.cons (mctxE "now" 3 (.var .here)) (.cons (.call (.prim .durationMilliseconds [] rfl default) (.cons (.int 10) .nil)) .nil))))
        .nil))))),
    timers := some ⟨.closed (.lam (iteE (.bin (.eq rfl) (countE (tctxE "state" 2 (.var .here))) (.int 1))
      (.case (dueE (tctxE "state" 2 (.var .here)))
        (.cons (.ctor (vs := [⟨"Some", [⟨none, .point .ms⟩]⟩, ⟨"None", []⟩]) ⟨0, by decide⟩ (.cons .bind .nil))
          (timerE (.var .here) (.tuple (.cons (.int 5) (.cons (someE (.var .here)) .nil))))
          (.cons (.ctor (vs := [⟨"Some", [⟨none, .point .ms⟩]⟩, ⟨"None", []⟩]) ⟨1, by decide⟩ .nil) noTimersE .nil)) ⟨4, rfl⟩) noTimersE)),
      .lateByAtMost 2 default⟩, effect := .closed (.lam (iteE (.bin (.eq rfl) (countE (mctxE "state" 2 (.var .here))) (.int 5)) (.list (.cons pingE .nil)) (.list .nil))),
    invariants := [], place := default }

private def addAccepts : Expr [] [] (Ty.fn [.int] Ty.bool) := .lam (.bin .lt (.var .here) (.int 100))
private def addDecide : Expr [] [] (Ty.fn [Ty.commandContext .int .int .int] (Ty.result (.list .int) .str)) :=
  .lam (.call (.prim .require [.list .int, .str] rfl default)
    (.cons (.bin .lt (.int 0) (inputE (.var .here))) (.cons (.str (str! "positive"))
      (.cons (.lam (.ctor (i := 1) (args := [.list .int, .str]) ⟨0, by decide⟩
        (.cons (.list (.cons (inputE (.var .here)) .nil)) .nil))) .nil))))
private def addEnsures : Expr [] [] (Ty.fn [Ty.after .int .int .int] Ty.bool) :=
  .lam (.bin .le (recordsE (.field (ft := Ty.commandContext .int .int .int) "ctx" 0 (by simp) (.var .here)))
    (.field (ft := .int) "records" 1 (by simp) (.var .here)))

def add : CommandV .int .int .int :=
  { name := "add", input := .int, rejection := .str, callers := [Step.outside (c := .int) (1 : Int), Step.own],
    accepts := [{ name := str! "small", holds := .closed addAccepts, place := default }], decide := .closed addDecide,
    ensures := [{ name := str! "grows", holds := .closed addEnsures, place := default }], place := default }

private def ruleListE {Γ : List Ty} {t : Ty} (n : String) (holds : Expr [] Γ (.dsl .closure [Ty.fn [t] Ty.bool]))
    (h : inDomain n = true := by decide) (hp : Prim.rule.ok [t] = true := by rfl) : Expr [] Γ (.list (.dsl .rule [t])) :=
  .list (.cons (.call (.prim .rule [t] hp default) (.cons (.str ⟨n, h⟩) (.cons holds .nil))) .nil)

private def addE {Γ : List Ty} : Expr [] Γ (.dsl .command [.int, .int, .int, .int, .str, Ty.sendable]) :=
  .call (.prim .command [.int, .int, .int, .int, .str, Ty.sendable] rfl default)
    (.cons (.str (str! "add")) (.cons (.call (.prim .outsideAndOwn [.int] rfl default) (.cons (.int 1) (.cons (.list .nil) .nil)))
      (.cons (ruleListE "small" (keptE 2 addAccepts)) (.cons (keptE 3 addDecide)
        (.cons (ruleListE "grows" (keptE 4 addEnsures)) .nil)))))

def total : QueryV .int .int :=
  { name := "total", input := .int, output := .int, callers := [Step.outside (c := .int) (1 : Int)], accepts := [],
    resolve := .closed (.lam (queryRecordsE (.var .here))), place := default }

def svc : ServiceV :=
  { name := "sum", records := .int, event := .int, caller := .int, initial := (0 : Int),
    apply := .closed (.lam (.bin .add (applyRecordsE (.var .here)) (.var (.there .here)))),
    subscriptions := [{ source := some "peer", name := "moved", event := .int, wrap := .closed (.lam (.var .here)), place := default }],
    declarations := [.command add, .query total],
    machines := [watch], reactions := [], scenarios := [],
    invariants := [ruleV "under 50" (.bin .lt (.var .here) (.int 50))], responses := [],
    cascade := 2, place := default,
    declared := [("mail", .externalCommand "ping" .str .int .str default)] }

theorem iteE_cases {Γ : List Ty} {r : Ty} (c : Expr [] Γ Ty.bool) (a b : Expr [] Γ r) (ρ : Ty.dens Γ) :
    ExprAt.eval Defs.nil Defs.nil.eval (iteE c a b) ρ = ExprAt.eval Defs.nil Defs.nil.eval a ρ ∨
      ExprAt.eval Defs.nil Defs.nil.eval (iteE c a b) ρ = ExprAt.eval Defs.nil Defs.nil.eval b ρ := by
  simp only [iteE, ExprAt.eval, ClausesAt.eval]
  split
  · exact .inl rfl
  · split
    · exact .inr rfl
    · rename_i h1 h2
      simp only [Pat.match] at h1 h2
      split at h1 <;> split at h2 <;> simp_all

/-- Each effect of `watch` is one a service with `svc`'s declarations starts. -/
theorem watch_ok {v : ServiceV} (hv : v.event = .int)
    (hok : ∀ {Γ : List Ty} (ρ : Ty.dens Γ), EffOk v (hv ▸ ExprAt.eval Defs.nil Defs.nil.eval pingE ρ))
    (key : watch.key.den0) (st : watch.state.den0) (records : Ty.int.den0) (now : Int) :
    ∀ eff ∈ watch.effectAt key st records now, EffOk v (hv ▸ eff) := by
  intro eff heff
  simp only [MachineV.effectAt, watch, EffectFun.apply, EffectFun.closed, Closure.eval, ExprAt.eval] at heff
  obtain h | h := iteE_cases _ _ _ _ <;> rw [h] at heff <;> simp only [ExprAt.eval, ItemsAt.eval] at heff
  · cases heff with
    | head => exact hok _
    | tail _ h => cases h
  · cases heff

instance runnable_svc : Runnable svc := Runnable.of_effects (by
    intro m hm key st records now eff heff
    obtain rfl : m = watch := List.mem_singleton.1 hm
    exact watch_ok rfl (fun _ => by
      simp [pingE, ExprAt.eval, ExprsAt.eval, Prim.den, EffOk, RequestV.ownerIn, Step.requestOwner,
        Step.requestDeclaredBy, svc]
      rfl) key st records now eff heff)
  (by intro x hx; cases hx)

def s0 : State svc := State.init svc
def cmd (caller amount : Int) : Input svc := .command ⟨0, by decide⟩ caller amount
def summary (s : State svc) (i : Input svc) : String := (step svc s i).outcome.summary
def after (s : State svc) (is : List (Input svc)) : State svc := (run svc s is).1
def wait (t : Int) : Input svc := .clock t none
def ring (t : Int) : Input svc := .clock t (some ⟨⟨0, by decide⟩, (0 : Int)⟩)

#guard summary s0 (cmd 2 5) == "invalid callers"
#guard summary s0 (cmd 1 500) == "invalid rules [small]"
#guard summary s0 (cmd 1 0) == "rejected"
#guard summary s0 (cmd 1 5) == "accepted"
#guard summary s0 (cmd 1 60) == "fault invariant [under 50]"
#guard I (step svc s0 (cmd 1 60)).state.records == 0
#guard summary (after s0 [cmd 1 5]) (.query ⟨0, by decide⟩ (1 : Int) (0 : Int)) == "answered"
#guard I (after s0 [.event ⟨0, by decide⟩ (7 : Int)]).records == 7
#guard let s := after s0 [cmd 1 5]; s.machines.toSigma.map (·.2.1.map fun i => (timerOf s.records i).isSome) == [[false]]
#guard let s := after s0 [cmd 1 5, cmd 1 1]
  s.machines.toSigma.map (·.2.1.map fun i => (timerOf s.records i).map (·.1)) == [[some 10]]
#guard summary (after s0 [cmd 1 5, cmd 1 1]) (ring 9) == "refused timerNotDue"
#guard (step svc (after s0 [cmd 1 5, cmd 1 1]) (wait 10)).out.length == 0
#guard (step svc (after s0 [cmd 1 5, cmd 1 1, wait 12]) (ring 12)).out.map (·.name) == ["ping"]
#guard summary (after s0 [cmd 1 5, cmd 1 1]) (wait 13) == "refused timerLate"
#guard summary (after s0 [cmd 1 5, cmd 1 1]) (ring 13) == "refused timerLate"
#guard (step svc (after s0 [cmd 1 5, cmd 1 1]) (ring 10)).out.map (·.name) == ["ping"]
#guard summary (after s0 [cmd 1 5, cmd 1 1, ring 10]) (ring 10) == "refused timerNotDue"
#guard summary (after s0 [wait 5]) (wait 4) == "refused clockBackwards"
#guard summary (after s0 [cmd 1 5, cmd 1 1, ring 10]) (.answer 0 ⟨Ty.result .int .str, .inl ((0 : Int), ())⟩) ==
  "accepted"
#guard summary s0 (.answer 0 ⟨Ty.result .int .str, .inl ((0 : Int), ())⟩) == "refused unmatched"
#guard summary (after s0 [cmd 1 5, cmd 1 1, ring 10]) (.answer 0 ⟨.int, (0 : Int)⟩) == "refused unmatched"
private def sendE {Γ : List Ty} (n : Int) : Expr [] Γ (.dsl .effect [.int]) :=
  .call (.prim .sendCommand [.int, .int, .int, .int, .str] rfl default)
    (.cons addE (.cons (.int n) (.cons (keptE 5 (.lam (.list .nil))) .nil)))
def again : ReactionV .int .int :=
  { name := "again", react := .closed (.lam
      (let e : Expr [] ([Ty.reactionContext .int, .int] ++ []) .int := .var (.there .here)
       let is (k : Int) : Expr [] ([Ty.reactionContext .int, .int] ++ []) Ty.bool := .bin (.eq rfl) e (.int k)
       iteE (is 7) (.list (.cons (sendE 2) .nil)) (iteE (is 1) (.list (.cons (sendE 1) .nil))
         (iteE (is 3) (.list (.cons (sendE 500) .nil)) (.list .nil))))), place := default }
def loop : ServiceV := { svc with reactions := [again] }

private theorem sendE_ok {Γ : List Ty} (n : Int) (ρ : Ty.dens Γ) :
    EffOk loop (ExprAt.eval Defs.nil Defs.nil.eval (sendE n) ρ) := by
  simp only [sendE, addE, ExprAt.eval, ExprsAt.eval, Prim.den, EffOk, OwnOk]
  refine ⟨rfl, rfl, fun x hx _ => ?_⟩
  simp only [loop, svc, ServiceOf.commands, List.filterMap_cons, DeclaredV.command?, List.filterMap_nil] at hx
  cases hx with
  | head => rfl
  | tail _ hx => cases hx

instance runnable_loop : Runnable loop := Runnable.of_effects (by
    intro m hm key st records now eff heff
    obtain rfl : m = watch := List.mem_singleton.1 hm
    exact watch_ok rfl (fun _ => by
      simp [pingE, ExprAt.eval, ExprsAt.eval, Prim.den, EffOk, RequestV.ownerIn, Step.requestOwner,
        Step.requestDeclaredBy, loop, svc]
      rfl) key st records now eff heff)
  (by
    intro x hx ev records now eff heff
    obtain rfl : x = again := List.mem_singleton.1 hx
    simp only [ReactionV.effectsAt, again, EffectFun.apply, EffectFun.closed, Closure.eval, ExprAt.eval] at heff
    obtain h | h := iteE_cases _ _ _ _ <;> rw [h] at heff
    · simp only [ExprAt.eval, ItemsAt.eval] at heff
      cases heff with
      | head => exact sendE_ok _ _
      | tail _ h => cases h
    obtain h | h := iteE_cases _ _ _ _ <;> rw [h] at heff
    · simp only [ExprAt.eval, ItemsAt.eval] at heff
      cases heff with
      | head => exact sendE_ok _ _
      | tail _ h => cases h
    obtain h | h := iteE_cases _ _ _ _ <;> rw [h] at heff <;> simp only [ExprAt.eval, ItemsAt.eval] at heff
    · cases heff with
      | head => exact sendE_ok _ _
      | tail _ h => cases h
    · cases heff)
def ev (x : Int) : Input loop := .event ⟨0, by decide⟩ x
#guard I (step loop (State.init loop) (ev 7)).state.records == 9
#guard ((step loop (State.init loop) (ev 7)).events.map I) == [7, 2]
#guard (step loop (State.init loop) (ev 3)).outcome.summary == "fault invalidEffect add rules [small]"
#guard (step loop (State.init loop) (ev 1)).outcome.summary == "fault cascadeLimit"
/-- An example's spec names only types its checks evaluate to be within the table. -/
theorem named_of {T : List TypeDecl} {s : SpecV} {handles : List (String × HandleSite)} {sent : ServiceV → List HandleSite}
    (h : ((s.services.all fun v => v.records.within T.length &&
        v.declarations.all fun d => d.key.types.all (·.within T.length)) &&
      (s.externals.all fun x => x.owner.within T.length && x.declarations.all fun d => d.key.types.all (·.within T.length)) &&
      (handles.all fun g => g.2.types.all (·.within T.length)) &&
      (s.services.all fun v => (sent v).all fun h => h.types.all (·.within T.length))) = true) :
    s.Named T handles sent := by
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun v hv => ⟨(h.1.1.1 v hv).1, (h.1.1.1 v hv).2⟩, fun x hx => ⟨(h.1.1.2 x hx).1, (h.1.1.2 x hx).2⟩, h.1.2, h.2⟩
def specOf (vs : List ServiceV) (xs : List ExternalV) : SpecV :=
  ⟨vs.map fun v => { v with subscriptions := [], declared := xs.flatMap fun x => x.declarations.map (x.name, ·) }, xs, by simp,
    by simp⟩
#guard ((SpecV.illegal prelude (specOf [svc, { svc with name := "other" }] []) [] [] (fun _ => []) (named_of (by decide))) |>.filter (·.kind == .owner)).length == 2
-- A test helper: a run with no step prints empty.
set_option linter.tazuna.silentDefault false in
def last (v : ServiceV) [Runnable v] (is : List (Input v)) : String :=
  (((run v (State.init v) is).2.getLast?).map (·.outcome.summary)).getD ""
#guard (pingE (Γ := [])).handles.map (fun h => (h.kind, h.name)) == [(.externalCommand, some "ping")]
#guard ((SpecV.illegal prelude (specOf [svc] [⟨"mail", .nil, [.externalCommand "ping" .str .int .str default], default⟩]) ((pingE (Γ := [])).handles.map ("m.ping", ·)) [] (fun _ => []) (named_of (by decide))) |>.filter
  (·.kind == .unknownHandle)).isEmpty
#guard ((SpecV.illegal prelude (specOf [{ svc with declared := [("mail", .externalCommand "ping" .str .int .int default)] }] [⟨"mail", .nil, [.externalCommand "ping" .str .int .int default], default⟩]) ((pingE (Γ := [])).handles.map ("m.ping", ·)) [] (fun _ => []) (named_of (by decide))) |>.filter
  (·.kind == .unknownHandle)).length == 1
#guard ((SpecV.illegal prelude (specOf [svc] []) [] [] (fun _ => [.command (some "add") .int .int .int .int .str Ty.sendable]) (named_of (by decide))) |>.filter
  (·.kind == .unknownHandle)).isEmpty
#guard ((SpecV.illegal prelude (specOf [svc] []) [] [] (fun _ => [.query (some "total") .int .int .int .int Ty.sendable]) (named_of (by decide))) |>.filter
  (·.kind == .unknownHandle)).length == 1
#guard ((SpecV.illegal prelude (specOf [svc] []) [] [] (fun _ => [.command (some "other") .int .int .int .int .int Ty.sendable]) (named_of (by decide))) |>.filter
  (·.kind == .unknownHandle)).length == 1
#guard ((SpecV.illegal prelude (specOf [svc] [⟨"mail", .nil, [.externalCommand "ping" .str .int .str default], default⟩])
  ((ExprAt.handles (G := []) (Γ := []) (.prim .externalCommand [.str, .int, .str, .nil] rfl default)).map ("m.ping", ·)) [] (fun _ => []) (named_of (by decide))) |>.filter
  (·.kind == .handleName)).length == 1
#guard ((SpecV.illegal prelude (specOf [svc] []) [("m.f", .command none .int .int .int .int .int Ty.sendable), ("m.f", .externalQuery none .int .int)] [] (fun _ => []) (named_of (by decide))) |>.filter
  (·.kind == .handleName)).length == 2
#guard ((SpecV.illegal prelude (specOf [svc] []) [("m.f", .command (some "add") .int .int .int .int .int Ty.sendable), ("m.f", .query (some "get") .int .int .int .int Ty.sendable)] [] (fun _ => []) (named_of (by decide))) |>.filter
  fun f => f.kind == .handleName || f.kind == .unknownHandle).isEmpty
private def rateE {Γ : List Ty} : Expr [] Γ (.dsl .effect [.int]) :=
  .call (.prim .requestQuery [.int, .str, .int, .nil] rfl default)
    (.cons (.call (.prim .externalQuery [.str, .int, .nil] rfl default)
        (.cons (.str (str! "rate")) (.cons (keptE 6 (.lam (.bin .lt (.int 0) (.var (.there .here))))) .nil)))
      (.cons (.str (str! "eur")) (.cons (keptE 7 (.lam (.list (.cons (.var .here) .nil)))) .nil)))
def asking : ServiceV :=
  { svc with machines := [{ watch with effect := .closed (.lam
      (iteE (.bin (.eq rfl) (countE (mctxE "state" 2 (.var .here))) (.int 5)) (.list (.cons rateE .nil)) (.list .nil))) }],
             declared := [("fx", .externalQuery "rate" .str .int (.closed (.lam (.bin .lt (.int 0) (.int 1)))) default)] }
instance runnable_asking : Runnable asking := Runnable.of_effects (by
    intro m hm key st records now eff heff
    obtain rfl := List.mem_singleton.1 hm
    simp only [MachineV.effectAt, EffectFun.apply, EffectFun.closed, Closure.eval, ExprAt.eval] at heff
    obtain h | h := iteE_cases _ _ _ _ <;> rw [h] at heff <;> simp only [ExprAt.eval, ItemsAt.eval] at heff
    · cases heff with
      | head =>
        simp [rateE, ExprAt.eval, ExprsAt.eval, Prim.den, EffOk, RequestV.ownerIn, Step.requestOwner,
          Step.requestDeclaredBy, asking]
        rfl
      | tail _ h => cases h
    · cases heff)
  (by intro x hx; cases hx)
def askingUntil : List (Input asking) :=
  [.command ⟨0, by decide⟩ (1 : Int) (5 : Int), .command ⟨0, by decide⟩ (1 : Int) (1 : Int),
    .clock 10 (some ⟨⟨0, by decide⟩, (0 : Int)⟩)]
#guard last asking (askingUntil ++ [.answer 0 ⟨.int, (-1 : Int)⟩]) == "refused answerBreaks"
#guard last asking (askingUntil ++ [.answer 0 ⟨.int, (-1 : Int)⟩, .answer 0 ⟨.int, (3 : Int)⟩]) == "accepted"
def specWith (xs : List ExternalV) : SpecV := Prim.spec.den default [] rfl (([svc.decl] : List ServiceDecl), xs, ())
#guard ((specWith [⟨"text", .nil, [.source "moved" .str default], default⟩, ⟨"clock", .nil, [.source "moved" .int default], default⟩]).services.map fun v =>
  v.subscriptions.map (·.source)) == [[some "clock"]]
#guard ((specWith [⟨"text", .nil, [.source "moved" .str default], default⟩]).services.map fun v => v.subscriptions.map (·.source)) == [[none]]
#guard ((SpecV.illegal prelude (specWith [⟨"text", .nil, [.source "moved" .str default], default⟩]) [] [] (fun _ => []) (named_of (by decide))) |>.filter (·.kind == .unknownSource)).length == 1
#guard (run svc s0 [cmd 1 5, cmd 2 5, wait 3]).2.length == 3

private def askKeyE {Γ : List Ty} (key : Expr [] Γ .int) : Expr [] Γ (.dsl .effect [.int]) :=
  .call (.prim .requestQuery [.int, .int, .int, .nil] rfl default)
    (.cons (.call (.prim .externalQuery [.int, .int, .nil] rfl default) (.cons (.str (str! "ping")) (.cons (keptE 8 (.lam (.bin .lt (.int 0) (.int 1)))) .nil)))
      (.cons key (.cons (keptE 9 (.lam (.list .nil))) .nil)))
def perKey : MachineV (.bag .int) .int :=
  { name := "perKey", key := .int, state := .int, instances := .closed (.lam (.var .here)), initial := (0 : Int),
    on := .closed (.lam (enterE (.int 1))), timers := none, effect := .closed (.lam (.list (.cons (askKeyE (mctxE "key" 1 (.var .here))) .nil))),
    invariants := [], place := default }
def keyed : ServiceV :=
  { name := "keyed", records := .bag .int, event := .int, caller := .int, initial := ([] : List Int),
    apply := .closed (.lam (applyRecordsE (.var .here))),
    subscriptions := [{ source := some "p", name := "e", event := .int, wrap := .closed (.lam (.var .here)), place := default }],
    declarations := [], machines := [perKey], reactions := [],
    scenarios := [], invariants := [], responses := [],
    cascade := 2, place := default,
    declared := [("x", .externalQuery "ping" .int .int (.closed (.lam (.bin .lt (.int 0) (.int 1)))) default)] }
instance runnable_keyed : Runnable keyed := Runnable.of_effects (by
    intro m hm key st records now eff heff
    obtain rfl : m = perKey := List.mem_singleton.1 hm
    simp only [MachineV.effectAt, perKey, EffectFun.apply, EffectFun.closed, Closure.eval, ExprAt.eval,
      ItemsAt.eval] at heff
    cases heff with
    | head =>
      simp [askKeyE, ExprAt.eval, ExprsAt.eval, Prim.den, EffOk, RequestV.ownerIn, Step.requestOwner,
        Step.requestDeclaredBy, keyed]
      rfl
    | tail _ h => cases h)
  (by intro x hx; cases hx)
def asked (r : Result keyed) : List (Nat × Int) := r.out.map fun o => (o.id, match o.input with | ⟨.int, x⟩ => x | _ => 0)
def tick (s : State keyed) (keys : List Int) : Result keyed :=
  step keyed { s with records := keys } (.event ⟨0, by decide⟩ (0 : Int))
#guard asked (tick (State.init keyed) [3, 1, 2]) == [(0, 1), (1, 2), (2, 3)]
#guard asked (tick (State.init keyed) [2, 1, 3]) == asked (tick (State.init keyed) [3, 1, 2])
#guard asked (tick (tick (State.init keyed) [3]).state [1, 3]) == [(1, 1), (2, 3)]

end Tazuna.Ir.StepExamples
