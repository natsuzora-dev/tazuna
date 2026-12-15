import Tazuna.Semantics.Builtin
import Tazuna.Semantics.Uses
import Tazuna.Semantics.FaultSends

namespace Tazuna.Ir

variable {T : List TypeDecl}

def Fun.closed {t : Ty} (body : Expr T [] [] t) (ht : t.isStructureFree = true := by rfl) : Fun T t := ⟨⟨[], ⟨⟨⟨"", 0⟩, "", "", default⟩, [], .nil, rfl, rfl, body⟩, ()⟩, ht⟩

def RequestFun.closed {ps : List Ty} {r : Ty} (body : Expr T [] [] (.fn ps r)) (hps : (Ty.tuple ps).isStructureFree = true := by rfl)
    (hr : r.isStructureFree = false := by rfl) : RequestFun T ps r :=
  ⟨⟨[], ⟨⟨⟨"", 0⟩, "", "", default⟩, [], .nil, rfl, rfl, body⟩, ()⟩, hps, hr⟩

end Tazuna.Ir

namespace Tazuna.Ir.StepExamples

/-- The examples' declaration table: the prelude alone. -/
abbrev T : List TypeDecl := prelude

local instance : Coe String HandleName := ⟨fun s => ⟨"examples", s⟩⟩

open Step

private def I (x : Int) : Int := x
private def ruleV {t : Ty} (n : String) (body : Expr T [] [t] Ty.bool) (h : inDomain n = true := by decide)
    (ht : (Ty.fn [t] Ty.bool).isStructureFree = true := by rfl) : RuleV T t :=
  { name := ⟨n, h⟩, holds := .closed (.lam body) ht, place := default }
private def dataE {Γ : List Ty} (x : Expr T [] Γ (Ty.commandContext .int .int .int)) : Expr T [] Γ .int :=
  .field (ft := .int) "data" 0 (by simp) x default
private def payloadE {Γ : List Ty} (x : Expr T [] Γ (Ty.commandContext .int .int .int)) : Expr T [] Γ .int :=
  .field (ft := .int) "payload" 2 (by simp) x default
private def ownDataE {Γ : List Ty} (x : Expr T [] Γ (Ty.ownCommandContext .int .int)) : Expr T [] Γ .int :=
  .field (ft := .int) "data" 0 (by simp) x default
private def ownPayloadE {Γ : List Ty} (x : Expr T [] Γ (Ty.ownCommandContext .int .int)) : Expr T [] Γ .int :=
  .field (ft := .int) "payload" 1 (by simp) x default
private def applyDataE {Γ : List Ty} {d : Ty} (x : Expr T [] Γ (Ty.applyContext d)) : Expr T [] Γ d :=
  .field (ft := d) "data" 0 (by simp) x default
private def queryDataE {Γ : List Ty} (x : Expr T [] Γ (Ty.queryContext .int .int .int)) : Expr T [] Γ .int :=
  .field (ft := .int) "data" 0 (by simp) x default

private def iteE {Γ : List Ty} {r : Ty} (c : Expr T [] Γ Ty.bool) (a b : Expr T [] Γ r) : Expr T [] Γ r :=
  .case c (.cons (.bool true) a (.cons (.bool false) b .nil))
    ⟨4, rfl⟩ default
private def mctxE {Γ : List Ty} {k st d : Ty} (label : String) (n : Fin 4) (x : Expr T [] Γ (Ty.machineContext d k st)) :
    Expr T [] Γ ([d, k, st, .point .ms].get n) :=
  .field label n.val (by intro fs h; simp at h; subst h; rcases n with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | rfl | omega) x default
private def tctxE {Γ : List Ty} {k st d : Ty} (label : String) (n : Fin 3) (x : Expr T [] Γ (Ty.timerContext d k st)) :
    Expr T [] Γ ([d, k, st].get n) :=
  .field label n.val (by intro fs h; simp at h; subst h; rcases n with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | rfl | omega) x default
private def enterE {Γ : List Ty} {st : Ty} (x : Expr T [] Γ st) : Expr T [] Γ (Ty.next st) :=
  .ctor (vs := [⟨"Stay", []⟩, ⟨"Enter", [⟨none, st⟩]⟩]) ⟨1, by simp⟩ (.cons x .nil) default
private def noTimersE {Γ : List Ty} {st : Ty} : Expr T [] Γ (Ty.option (Ty.timer st)) :=
  .ctor (vs := [⟨"Some", [⟨none, Ty.timer st⟩]⟩, ⟨"None", []⟩]) ⟨1, by simp⟩ .nil default
private def timerE {Γ : List Ty} {st : Ty} (d : Expr T [] Γ (.point .ms)) (x : Expr T [] Γ st) :
    Expr T [] Γ (Ty.option (Ty.timer st)) :=
  .ctor (vs := [⟨"Some", [⟨none, Ty.timer st⟩]⟩, ⟨"None", []⟩]) ⟨0, by simp⟩ (.cons (.ctor (vs := [⟨"Timer", [⟨some "at", .point .ms⟩, ⟨some "enter", st⟩]⟩]) ⟨0, by simp⟩
    (.cons d (.cons x .nil)) default) .nil) default

private def someE {Γ : List Ty} {t : Ty} (x : Expr T [] Γ t) : Expr T [] Γ (Ty.option t) :=
  .ctor (vs := [⟨"Some", [⟨none, t⟩]⟩, ⟨"None", []⟩]) ⟨0, by simp⟩ (.cons x .nil) default
private def keptE {Γ : List Ty} {t : Ty} (n : Nat) (body : Expr T [] [] t) (ht : t.isStructureFree = true := by rfl) :
    Expr T [] Γ (.dsl .closure [t]) :=
  .close ⟨⟨"examples", n⟩, "", "", default⟩ .nil rfl rfl ht body

def pingE {Γ : List Ty} : Expr T [] Γ (.dsl .request [.int]) :=
  .call (.prim .requestExternalCommand [.int, .str, .int, .str] rfl default)
    (.cons (.call (.prim .externalCommand [.str, .int, .str] rfl ⟨default, ⟨"examples", "ping"⟩⟩) .nil)
      (.cons (.str (str! "hi"))
        (.cons (keptE 1 (.lam (.case (.var .here)
          (.cons (.ctor (vs := [⟨"Ok", [⟨none, .int⟩]⟩, ⟨"Error", [⟨none, .str⟩]⟩]) ⟨0, by decide⟩ (.cons .wild .nil)) (.list (.cons (.int 1) .nil) default)
            (.cons (.ctor (vs := [⟨"Ok", [⟨none, .int⟩]⟩, ⟨"Error", [⟨none, .str⟩]⟩]) ⟨1, by decide⟩ (.cons .wild .nil)) (.list .nil default) .nil)) ⟨4, rfl⟩ default)))
          .nil)))

private abbrev watchT : Ty := .tuple [.int, Ty.option (.point .ms)]
private def countE {Γ : List Ty} (x : Expr T [] Γ watchT) : Expr T [] Γ .int := .index x ⟨0, by decide⟩ default
private def dueE {Γ : List Ty} (x : Expr T [] Γ watchT) : Expr T [] Γ (Ty.option (.point .ms)) := .index x ⟨1, by decide⟩ default

def watch : MachineV T .int .int :=
  { name := "watch", key := .int, state := watchT,
    instances := .closed (.lam (.call (.prim .bagFromList [.int] rfl default)
      (.cons (iteE (.bin .lt (.int 0) (.var .here) default) (.list (.cons (.int 0) .nil) default) (.list .nil default)) .nil))),
    initial := ((0 : Int), .inr (.inl ()), ()),
    on := .closed (.lam (enterE (.tuple (.cons (.bin .add (countE (mctxE "state" 2 (.var .here))) (.int 1) default)
      (.cons (someE (.call (.prim .instantAdd [] rfl default) (.cons (mctxE "now" 3 (.var .here)) (.cons (.call (.prim .durationMilliseconds [] rfl default) (.cons (.int 10) .nil)) .nil))))
        .nil)) default))),
    timers := some ⟨.closed (.lam (iteE (.bin (.eq rfl) (countE (tctxE "state" 2 (.var .here))) (.int 1) default)
      (.case (dueE (tctxE "state" 2 (.var .here)))
        (.cons (.ctor (vs := [⟨"Some", [⟨none, .point .ms⟩]⟩, ⟨"None", []⟩]) ⟨0, by decide⟩ (.cons .bind .nil))
          (timerE (.var .here) (.tuple (.cons (.int 5) (.cons (someE (.var .here)) .nil)) default))
          (.cons (.ctor (vs := [⟨"Some", [⟨none, .point .ms⟩]⟩, ⟨"None", []⟩]) ⟨1, by decide⟩ .nil) noTimersE .nil)) ⟨4, rfl⟩ default) noTimersE)),
      .lateByAtMost 2 default⟩, entry := .closed (.lam (iteE (.bin (.eq rfl) (countE (mctxE "state" 2 (.var .here))) (.int 5) default) (.list (.cons pingE .nil) default) (.list .nil default))),
    invariants := [], place := default }

private def addValidates : Expr T [] [] (Ty.fn [.int] Ty.bool) := .lam (.bin .lt (.var .here) (.int 100) default)
private def addDecide : Expr T [] [] (Ty.fn [Ty.commandContext .int .int .int] (Ty.result (.list .int) .str)) :=
  .lam (.call (.prim .require [.list .int, .str] rfl default)
    (.cons (.bin .lt (.int 0) (payloadE (.var .here)) default) (.cons (.str (str! "positive"))
      (.cons (.lam (.ctor (i := 1) (args := [.list .int, .str]) ⟨0, by decide⟩
        (.cons (.list (.cons (payloadE (.var .here)) .nil) default) .nil) default)) .nil))))
private def addEnsures : Expr T [] [] (Ty.fn [Ty.after .int .int .int] Ty.bool) :=
  .lam (.bin .le (dataE (.field (ft := Ty.commandContext .int .int .int) "ctx" 0 (by simp) (.var .here) default))
    (.field (ft := .int) "data" 1 (by simp) (.var .here) default) default)

def add : CommandV T .int .int .int :=
  { handle := "add", payload := .int, rejection := .str, callers := ⟨[(1 : Int)], by simp⟩,
    validates := [{ name := str! "small", holds := .closed addValidates, place := default }], decide := .closed addDecide,
    ensures := [{ name := str! "grows", holds := .closed addEnsures, place := default }], place := default }

private def growDecide : Expr T [] [] (Ty.fn [Ty.ownCommandContext .int .int] (Ty.result (.list .int) .str)) :=
  .lam (.call (.prim .require [.list .int, .str] rfl default)
    (.cons (.bin .lt (.int 0) (ownPayloadE (.var .here)) default) (.cons (.str (str! "positive"))
      (.cons (.lam (.ctor (i := 1) (args := [.list .int, .str]) ⟨0, by decide⟩
        (.cons (.list (.cons (ownPayloadE (.var .here)) .nil) default) .nil) default)) .nil))))
private def growEnsures : Expr T [] [] (Ty.fn [Ty.ownAfter .int .int] Ty.bool) :=
  .lam (.bin .le (ownDataE (.field (ft := Ty.ownCommandContext .int .int) "ctx" 0 (by simp) (.var .here) default))
    (.field (ft := .int) "data" 1 (by simp) (.var .here) default) default)

/-- The own command `again` requests: `add`'s rules for the service itself. -/
def grow : OwnCommandV T .int .int :=
  { handle := "grow", payload := .int, rejection := .str, callers := (),
    validates := [{ name := str! "small", holds := .closed addValidates, place := default }], decide := .closed growDecide,
    ensures := [{ name := str! "grows", holds := .closed growEnsures, place := default }], place := default }

private def ruleListE {Γ : List Ty} {t : Ty} (n : String) (holds : Expr T [] Γ (.dsl .closure [Ty.fn [t] Ty.bool]))
    (h : inDomain n = true := by decide) (hp : Prim.rule.ok [t] = true := by rfl) : Expr T [] Γ (.list (.dsl .rule [t])) :=
  .list (.cons (.call (.prim .rule [t] hp default) (.cons (.str ⟨n, h⟩) (.cons holds .nil))) .nil) default

private def growE {Γ : List Ty} : Expr T [] Γ (.dsl .ownCommand [.int, .int, .int, .str]) :=
  .call (.prim .ownCommand [.int, .int, .int, .str] rfl ⟨default, ⟨"examples", "grow"⟩⟩)
    (.cons (ruleListE "small" (keptE 2 addValidates)) (.cons (keptE 3 growDecide)
      (.cons (ruleListE "grows" (keptE 4 growEnsures)) .nil)))

def total : QueryV T .int .int :=
  { handle := "total", payload := .int, result := .int, callers := ⟨[(1 : Int)], by simp⟩, validates := [],
    resolve := .closed (.lam (queryDataE (.var .here))), place := default }

def svc : ServiceV T :=
  { name := "sum", data := .int, event := .int, caller := .int, initial := (0 : Int),
    apply := .closed (.lam (.bin .add (applyDataE (.var .here)) (.var (.there .here)) default)),
    subscriptions := [{ declaredBy := "peer", handle := "moved", event := .int, wrap := .closed (.lam (.var .here)), place := default }],
    declarations := [.command add, .query total],
    machines := [watch], reactions := [],
    invariants := [ruleV "under 50" (.bin .lt (.var .here) (.int 50) default)], deadlines := [],
    cascadeLimit := 2, place := default,
    declared := [("mail", .externalCommand "ping" .str .int .str default)] }

theorem iteE_cases {Γ : List Ty} {r : Ty} (c : Expr T [] Γ Ty.bool) (a b : Expr T [] Γ r) (ρ : Ty.dens T Γ) :
    ExprAt.eval Defs.nil Defs.nil.get (iteE c a b) ρ = ExprAt.eval Defs.nil Defs.nil.get a ρ ∨
      ExprAt.eval Defs.nil Defs.nil.get (iteE c a b) ρ = ExprAt.eval Defs.nil Defs.nil.get b ρ := by
  simp only [iteE, ExprAt.eval, ClausesAt.eval]
  split
  · exact .inl rfl
  · split
    · exact .inr rfl
    · rename_i h1 h2
      simp only [Pat.match] at h1 h2
      split at h1 <;> split at h2 <;> simp_all

theorem watch_ok {v : ServiceV T} (hv : v.event = .int)
    (hok : ∀ {Γ : List Ty} (ρ : Ty.dens T Γ), ReqOk v (hv ▸ ExprAt.eval Defs.nil Defs.nil.get pingE ρ))
    (key : watch.key.den0) (st : watch.state.den0) (data : Ty.int.den0) (now : Int) :
    ∀ req ∈ watch.entryAt key st data now, ReqOk v (hv ▸ req) := by
  intro req heff
  simp only [MachineV.entryAt, watch, RequestFun.apply, RequestFun.closed, Closure.eval, ExprAt.eval] at heff
  obtain h | h := iteE_cases _ _ _ _ <;> rw [h] at heff <;> simp only [ExprAt.eval, ItemsAt.eval] at heff
  · cases heff with
    | head => exact hok _
    | tail _ h => cases h
  · cases heff

instance runnable_svc : Runnable svc := Runnable.of_requests (by
    intro m hm key st data now req heff
    obtain rfl : m = watch := List.mem_singleton.1 hm
    exact watch_ok rfl (fun _ => by
      simp [pingE, ExprAt.eval, ExprsAt.eval, Prim.den, ReqOk, ExternalRequestV.ownerIn, Step.requestOwner,
        Step.requestDeclaredBy, svc]
      rfl) key st data now req heff)
  (by intro x hx; cases hx)

def s0 : State svc := State.init svc
def cmd (caller amount : Int) : Input svc := .command ⟨0, by decide⟩ caller amount
def summary (s : State svc) (i : Input svc) : String := (step svc s i).outcome.summary
def after (s : State svc) (is : List (Input svc)) : State svc := (run svc s is).1
def wait (advance : Nat) : Input svc := .clock advance
def ring : Input svc := .timer ⟨⟨0, by decide⟩, (0 : Int)⟩

#guard summary s0 (cmd 2 5) == "invalid callers"
#guard summary s0 (cmd 1 500) == "invalid rules [small]"
#guard summary s0 (cmd 1 0) == "rejected"
#guard summary s0 (cmd 1 5) == "accepted"
#guard summary s0 (cmd 1 60) == "fault invariant [under 50]"
#guard I (step svc s0 (cmd 1 60)).state.data == 0
#guard summary (after s0 [cmd 1 5]) (.query ⟨0, by decide⟩ (1 : Int) (0 : Int)) == "resolved"
#guard I (after s0 [.event ⟨0, by decide⟩ (7 : Int)]).data == 7
#guard let s := after s0 [cmd 1 5]; s.machines.toSigma.map (·.2.1.map fun i => (timerOf s.data i).isSome) == [[false]]
#guard let s := after s0 [cmd 1 5, cmd 1 1]
  s.machines.toSigma.map (·.2.1.map fun i => (timerOf s.data i).map (·.1)) == [[some 10]]
#guard summary (after s0 [cmd 1 5, cmd 1 1, wait 9]) ring == "notEnabled timerNotDue"
#guard (step svc (after s0 [cmd 1 5, cmd 1 1]) (wait 10)).out.length == 0
#guard (step svc (after s0 [cmd 1 5, cmd 1 1, wait 12]) ring).out.map (·.name) == ["ping"]
#guard summary (after s0 [cmd 1 5, cmd 1 1]) (wait 13) == "notEnabled timerLate"
#guard (step svc (after s0 [cmd 1 5, cmd 1 1, wait 10]) ring).out.map (·.name) == ["ping"]
#guard summary (after s0 [cmd 1 5, cmd 1 1, wait 10, ring]) ring == "notEnabled timerNotDue"
#guard (after s0 [wait 5, wait 4]).now == 9
#guard summary (after s0 [cmd 1 5, cmd 1 1, wait 10, ring]) (.response 0 ⟨Ty.result .int .str, .inl ((0 : Int), ())⟩) ==
  "accepted"
#guard summary s0 (.response 0 ⟨Ty.result .int .str, .inl ((0 : Int), ())⟩) == "notEnabled unmatched"
#guard summary (after s0 [cmd 1 5, cmd 1 1, wait 10, ring]) (.response 0 ⟨.int, (0 : Int)⟩) == "notEnabled unmatched"
private def sendE {Γ : List Ty} (n : Int) : Expr T [] Γ (.dsl .request [.int]) :=
  .call (.prim .requestCommand [.int, .int, .int, .str] rfl default)
    (.cons growE (.cons (.int n) (.cons (keptE 5 (.lam (.list .nil default))) .nil)))
def again : ReactionV T .int .int :=
  { name := "again", react := .closed (.lam
      (let e : Expr T [] ([Ty.reactionContext .int, .int] ++ []) .int := .var (.there .here)
       let is (k : Int) : Expr T [] ([Ty.reactionContext .int, .int] ++ []) Ty.bool := .bin (.eq rfl) e (.int k) default
       iteE (is 7) (.list (.cons (sendE 2) .nil) default) (iteE (is 1) (.list (.cons (sendE 1) .nil) default)
         (iteE (is 3) (.list (.cons (sendE 500) .nil) default) (.list .nil default))))), place := default }
def loop : ServiceV T := { svc with declarations := [.command add, .query total, .ownCommand grow], reactions := [again] }

private theorem sendE_ok {Γ : List Ty} (n : Int) (ρ : Ty.dens T Γ) :
    ReqOk loop (ExprAt.eval Defs.nil Defs.nil.get (sendE n) ρ) := by
  simp only [sendE, growE, ExprAt.eval, ExprsAt.eval, Prim.den, ReqOk, OwnOk]
  rfl

instance runnable_loop : Runnable loop := Runnable.of_requests (by
    intro m hm key st data now req heff
    obtain rfl : m = watch := List.mem_singleton.1 hm
    exact watch_ok rfl (fun _ => by
      simp [pingE, ExprAt.eval, ExprsAt.eval, Prim.den, ReqOk, ExternalRequestV.ownerIn, Step.requestOwner,
        Step.requestDeclaredBy, loop, svc]
      rfl) key st data now req heff)
  (by
    intro x hx ev data now req heff
    obtain rfl : x = again := List.mem_singleton.1 hx
    simp only [ReactionV.requestsAt, again, RequestFun.apply, RequestFun.closed, Closure.eval, ExprAt.eval] at heff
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
#guard I (step loop (State.init loop) (ev 7)).state.data == 9
#guard ((step loop (State.init loop) (ev 7)).events.map I) == [7, 2]
#guard (step loop (State.init loop) (ev 3)).outcome.summary == "fault invalidOwnRequest grow rules [small]"
#guard (step loop (State.init loop) (ev 1)).outcome.summary == "fault cascadeLimit"
/-- An example's spec names only types its checks evaluate to be within the table. -/
def specOf (vs : List (ServiceV T)) (xs : List (ExternalV T)) : UnresolvedSpec T :=
  let unresolved (v : ServiceV T) : UnresolvedService T :=
    { v with
      subscriptions := []
      deadlines := v.deadlines.map fun r => { r with within := (r.within : Int) }
      cascadeLimit := (v.cascadeLimit : Int)
      declared := xs.flatMap fun x => x.declarations.map (x.name, ·) }
  ⟨vs.map unresolved, xs, by simp [unresolved], by simp [unresolved]⟩
#guard ((UnresolvedSpec.illegal (specOf [svc, { svc with name := "other" }] []) [] [] (fun _ _ => [])) |>.filter (·.kind == .duplicateDeclaration)).length == 2
-- A test helper: a run with no step prints empty.
set_option linter.tazuna.silentDefault false in
def last (v : ServiceV T) [Runnable v] (is : List (Input v)) : String :=
  (((run v (State.init v) is).2.getLast?).map (·.outcome.summary)).getD ""
#guard (pingE (Γ := [])).handles.map (fun h => (h.kind, h.name)) == [(.externalCommand, "ping")]
#guard ((UnresolvedSpec.illegal (specOf [svc] [⟨"mail", [.externalCommand "ping" .str .int .str default], default⟩]) ((pingE (Γ := [])).handles.map ((default : SpecPlace), ·)) [] (fun _ _ => [])) |>.filter
  (·.kind == .unknownHandle)).isEmpty
#guard ((UnresolvedSpec.illegal (specOf [{ svc with declared := [("mail", .externalCommand "ping" .str .int .int default)] }] [⟨"mail", [.externalCommand "ping" .str .int .int default], default⟩]) ((pingE (Γ := [])).handles.map ((default : SpecPlace), ·)) [] (fun _ _ => [])) |>.filter
  (·.kind == .unknownHandle)).length == 1
#guard ((UnresolvedSpec.illegal (specOf [loop] []) [] [] (fun _ _ => [.ownCommand "grow" .int .int .int .str])) |>.filter
  (·.kind == .unknownHandle)).isEmpty
#guard ((UnresolvedSpec.illegal (specOf [svc] []) [] [] (fun _ _ => [.ownQuery "total" .int .int .int])) |>.filter
  (·.kind == .unknownHandle)).length == 1
#guard ((UnresolvedSpec.illegal (specOf [svc] []) [] [] (fun _ _ => [.ownCommand "other" .int .int .int .int])) |>.filter
  (·.kind == .unknownHandle)).length == 1
#guard ((UnresolvedSpec.illegal (specOf [svc] []) [(default, .command "add" .int .int .int .int .int), (default, .query "get" .int .int .int .int)] [] (fun _ _ => [])) |>.filter
  fun f => f.kind == .nameNotLiteral || f.kind == .unknownHandle).isEmpty
private def rateE {Γ : List Ty} : Expr T [] Γ (.dsl .request [.int]) :=
  .call (.prim .requestExternalQuery [.int, .str, .int] rfl default)
    (.cons (.call (.prim .externalQuery [.str, .int] rfl ⟨default, ⟨"examples", "rate"⟩⟩)
        (.cons (keptE 6 (.lam (.bin .lt (.int 0) (.var (.there .here)) default))) .nil))
      (.cons (.str (str! "eur")) (.cons (keptE 7 (.lam (.list (.cons (.var .here) .nil) default))) .nil)))
def asking : ServiceV T :=
  { svc with machines := [{ watch with entry := .closed (.lam
      (iteE (.bin (.eq rfl) (countE (mctxE "state" 2 (.var .here))) (.int 5) default) (.list (.cons rateE .nil) default) (.list .nil default))) }],
             declared := [("fx", .externalQuery "rate" .str .int (.closed (.lam (.bin .lt (.int 0) (.int 1) default))) default)] }
instance runnable_asking : Runnable asking := Runnable.of_requests (by
    intro m hm key st data now req heff
    obtain rfl := List.mem_singleton.1 hm
    simp only [MachineV.entryAt, RequestFun.apply, RequestFun.closed, Closure.eval, ExprAt.eval] at heff
    obtain h | h := iteE_cases _ _ _ _ <;> rw [h] at heff <;> simp only [ExprAt.eval, ItemsAt.eval] at heff
    · cases heff with
      | head =>
        simp [rateE, ExprAt.eval, ExprsAt.eval, Prim.den, ReqOk, ExternalRequestV.ownerIn, Step.requestOwner,
          Step.requestDeclaredBy, asking]
        rfl
      | tail _ h => cases h
    · cases heff)
  (by intro x hx; cases hx)
def askingUntil : List (Input asking) :=
  [.command ⟨0, by decide⟩ (1 : Int) (5 : Int), .command ⟨0, by decide⟩ (1 : Int) (1 : Int),
    .clock 10, .timer ⟨⟨0, by decide⟩, (0 : Int)⟩]
#guard last asking (askingUntil ++ [.response 0 ⟨.int, (-1 : Int)⟩]) == "notEnabled responseBreaks"
#guard last asking (askingUntil ++ [.response 0 ⟨.int, (-1 : Int)⟩, .response 0 ⟨.int, (3 : Int)⟩]) == "accepted"
def specWith (xs : List (ExternalV T)) : UnresolvedSpec T :=
  let d : ServiceDecl T :=
    { svc.toServiceOf with
      subscriptions := svc.subscriptions.map (·.toSubscriptionDecl)
      deadlines := []
      cascadeLimit := (svc.cascadeLimit : Int) }
  Prim.spec.den (T := T) default [] rfl ([d], xs, ())
#guard ((specWith [⟨"text", [.topic "moved" .str default], default⟩, ⟨"clock", [.topic "moved" .int default], default⟩]).services.map fun v =>
  v.subscriptions.map (·.declaredBy)) == [[some "clock"]]
#guard ((specWith [⟨"text", [.topic "moved" .str default], default⟩]).services.map fun v => v.subscriptions.map (·.declaredBy)) == [[none]]
#guard ((UnresolvedSpec.illegal (specWith [⟨"text", [.topic "moved" .str default], default⟩]) [] [] (fun _ _ => [])) |>.filter (·.kind == .unknownTopic)).length == 1
#guard (run svc s0 [cmd 1 5, cmd 2 5, wait 3]).2.length == 3

private def askKeyE {Γ : List Ty} (key : Expr T [] Γ .int) : Expr T [] Γ (.dsl .request [.int]) :=
  .call (.prim .requestExternalQuery [.int, .int, .int] rfl default)
    (.cons (.call (.prim .externalQuery [.int, .int] rfl ⟨default, ⟨"examples", "ping"⟩⟩) (.cons (keptE 8 (.lam (.bin .lt (.int 0) (.int 1) default))) .nil))
      (.cons key (.cons (keptE 9 (.lam (.list .nil default))) .nil)))
def perKey : MachineV T (.bag .int) .int :=
  { name := "perKey", key := .int, state := .int, instances := .closed (.lam (.var .here)), initial := (0 : Int),
    on := .closed (.lam (enterE (.int 1))), timers := none, entry := .closed (.lam (.list (.cons (askKeyE (mctxE "key" 1 (.var .here))) .nil) default)),
    invariants := [], place := default }
def keyed : ServiceV T :=
  { name := "keyed", data := .bag .int, event := .int, caller := .int, initial := ([] : List Int),
    apply := .closed (.lam (applyDataE (.var .here))),
    subscriptions := [{ declaredBy := "p", handle := "e", event := .int, wrap := .closed (.lam (.var .here)), place := default }],
    declarations := [], machines := [perKey], reactions := [],
    invariants := [], deadlines := [],
    cascadeLimit := 2, place := default,
    declared := [("x", .externalQuery "ping" .int .int (.closed (.lam (.bin .lt (.int 0) (.int 1) default))) default)] }
instance runnable_keyed : Runnable keyed := Runnable.of_requests (by
    intro m hm key st data now req heff
    obtain rfl : m = perKey := List.mem_singleton.1 hm
    simp only [MachineV.entryAt, perKey, RequestFun.apply, RequestFun.closed, Closure.eval, ExprAt.eval,
      ItemsAt.eval] at heff
    cases heff with
    | head =>
      simp [askKeyE, ExprAt.eval, ExprsAt.eval, Prim.den, ReqOk, ExternalRequestV.ownerIn, Step.requestOwner,
        Step.requestDeclaredBy, keyed]
      rfl
    | tail _ h => cases h)
  (by intro x hx; cases hx)
def asked (r : Stepped keyed) : List (Nat × Int) := r.out.map fun o => (o.id, match o.payload with | ⟨.int, x⟩ => x | _ => 0)
def tick (s : State keyed) (keys : List Int) : Stepped keyed :=
  step keyed { s with data := keys } (.event ⟨0, by decide⟩ (0 : Int))
#guard asked (tick (State.init keyed) [3, 1, 2]) == [(0, 1), (1, 2), (2, 3)]
#guard asked (tick (State.init keyed) [2, 1, 3]) == asked (tick (State.init keyed) [3, 1, 2])
#guard asked (tick (tick (State.init keyed) [3]).state [1, 3]) == [(1, 1), (2, 3)]

end Tazuna.Ir.StepExamples
