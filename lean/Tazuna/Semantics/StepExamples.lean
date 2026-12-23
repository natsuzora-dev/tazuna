import Tazuna.Semantics.Handwritten
import Tazuna.Semantics.Uses
import Tazuna.Semantics.FaultSends

namespace Tazuna.Ir.StepExamples

local instance : Coe String HandleName := ⟨fun s => ⟨"examples", s⟩⟩

open Step

abbrev watchT : Ty := .tuple [.int, Ty.option (.point .ms)]

/-- The type of each function the examples keep; none captures a value. -/
def siteTys : List Ty := [
  .fn [Ty.result .int .str] (.list .int),
  .fn [.int] .bool,
  .fn [Ty.ownCommandContext .int .int] (Ty.result (.list .int) .str),
  .fn [Ty.ownAfter .int .int] .bool,
  .fn [Ty.result Ty.nil .str] (.list .int),
  .fn [.str, .int] .bool,
  .fn [.int] (.list .int),
  .fn [.int, .int] .bool,
  .fn [.int] (.list .int),
  .fn [.int] (.bag .int),
  .fn [Ty.machineContext .int .int watchT, .int] (Ty.next watchT),
  .fn [Ty.timerContext .int .int watchT] (Ty.option (Ty.timer watchT)),
  .fn [Ty.machineContext .int .int watchT] (.list (.dsl .request [.int])),
  .fn [Ty.commandContext .int .int .int] (Ty.result (.list .int) .str),
  .fn [Ty.after .int .int .int] .bool,
  .fn [Ty.queryContext .int .int .int] .int,
  .fn [Ty.applyContext .int, .int] .int,
  .fn [.int] .int,
  .fn [.int] .bool,
  .fn [Ty.reactionContext .int, .int] (.list (.dsl .request [.int])),
  .fn [Ty.machineContext .int .int watchT] (.list (.dsl .request [.int])),
  .fn [.str, .int] .bool,
  .fn [.bag .int] (.bag .int),
  .fn [Ty.machineContext (.bag .int) .int .int, .int] (Ty.next .int),
  .fn [Ty.machineContext (.bag .int) .int .int] (.list (.dsl .request [.int])),
  .fn [Ty.applyContext (.bag .int), .int] (.bag .int),
  .fn [.int, .int] (Ty.option (.point .ms)),
  .fn [.int] .bool,
  .fn [.int] .bool,
  .fn [.int] .bool,
  .fn [.int, .int] .bool,
  .fn [.int, .int] .bool,
  .fn [.int, .int] .bool]

def siteAt (i : Nat) : SiteName := ⟨⟨"examples", []⟩, i⟩

def signatures : List Signature := siteTys.zipIdx.map fun (t, i) => .site (siteAt i) [] t

theorem lawful : Handwritten.Lawful TypeTable.empty signatures where
  nodup := by decide +kernel
  captures := fun s hs => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hs; exact ⟨rfl, rfl, rfl⟩

/-- The examples' types, the prelude alone, and the functions they keep. -/
abbrev T0 : Signatures := Handwritten.signatures TypeTable.empty lawful

def dataE {n : Nat} {Γ : List Ty} (x : Expr T0 n Γ (Ty.commandContext .int .int .int)) : Expr T0 n Γ .int :=
  .field (ft := .int) "data" 0 (by simp) x default
def payloadE {n : Nat} {Γ : List Ty} (x : Expr T0 n Γ (Ty.commandContext .int .int .int)) : Expr T0 n Γ .int :=
  .field (ft := .int) "payload" 2 (by simp) x default
def ownDataE {n : Nat} {Γ : List Ty} (x : Expr T0 n Γ (Ty.ownCommandContext .int .int)) : Expr T0 n Γ .int :=
  .field (ft := .int) "data" 0 (by simp) x default
def ownPayloadE {n : Nat} {Γ : List Ty} (x : Expr T0 n Γ (Ty.ownCommandContext .int .int)) : Expr T0 n Γ .int :=
  .field (ft := .int) "payload" 1 (by simp) x default
def applyDataE {n : Nat} {Γ : List Ty} {d : Ty} (x : Expr T0 n Γ (Ty.applyContext d)) : Expr T0 n Γ d :=
  .field (ft := d) "data" 0 (by simp) x default
def queryDataE {n : Nat} {Γ : List Ty} (x : Expr T0 n Γ (Ty.queryContext .int .int .int)) : Expr T0 n Γ .int :=
  .field (ft := .int) "data" 0 (by simp) x default

def iteE {n : Nat} {Γ : List Ty} {r : Ty} (c : Expr T0 n Γ Ty.bool) (a b : Expr T0 n Γ r) : Expr T0 n Γ r :=
  .case c (.cons (.bool true) a (.cons (.bool false) b .nil))
    ⟨4, rfl⟩ default
def mctxE {n : Nat} {Γ : List Ty} {k st d : Ty} (label : String) (i : Fin 4) (x : Expr T0 n Γ (Ty.machineContext d k st)) :
    Expr T0 n Γ ([d, k, st, .point .ms].get i) :=
  .field label i.val (by intro fs h; simp at h; subst h; rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;> first | rfl | omega) x default
def tctxE {n : Nat} {Γ : List Ty} {k st d : Ty} (label : String) (i : Fin 3) (x : Expr T0 n Γ (Ty.timerContext d k st)) :
    Expr T0 n Γ ([d, k, st].get i) :=
  .field label i.val (by intro fs h; simp at h; subst h; rcases i with ⟨_ | _ | _ | _ | i, hi⟩ <;> first | rfl | omega) x default
def enterE {n : Nat} {Γ : List Ty} {st : Ty} (x : Expr T0 n Γ st) : Expr T0 n Γ (Ty.next st) :=
  .ctor ⟨1, by simp⟩ (.cons x .nil) default
def noTimersE {n : Nat} {Γ : List Ty} {st : Ty} : Expr T0 n Γ (Ty.option (Ty.timer st)) :=
  .ctor ⟨1, by simp⟩ .nil default
def timerE {n : Nat} {Γ : List Ty} {st : Ty} (d : Expr T0 n Γ (.point .ms)) (x : Expr T0 n Γ st) :
    Expr T0 n Γ (Ty.option (Ty.timer st)) :=
  .ctor ⟨0, by simp⟩ (.cons (.ctor ⟨0, by simp⟩
    (.cons d (.cons x .nil)) default) .nil) default

def someE {n : Nat} {Γ : List Ty} {t : Ty} (x : Expr T0 n Γ t) : Expr T0 n Γ (Ty.option t) :=
  .ctor ⟨0, by simp⟩ (.cons x .nil) default
def keptE {n : Nat} {Γ : List Ty} {t : Ty} (i : Nat) (h : signatures[i]? = some (.site (siteAt i) [] t) := by rfl) (hi : i < n := by omega)
    (ht : t.isStructureFree T0 = true := by rfl) : Expr T0 n Γ (.dsl .closure [t]) :=
  .close (Handwritten.site (siteAt i) i h hi) .nil ht

def pingE {n : Nat} {Γ : List Ty} (hn : 0 < n := by omega) : Expr T0 n Γ (.dsl .request [.int]) :=
  .call (.prim .requestExternalCommand [.int, .str, .int, .str] rfl default)
    (.cons (.call (.prim .externalCommand [.str, .int, .str] rfl ⟨default, ⟨"examples", "ping"⟩⟩) .nil)
      (.cons (.str (str! "hi")) (.cons (keptE 0) .nil)))

def countE {n : Nat} {Γ : List Ty} (x : Expr T0 n Γ watchT) : Expr T0 n Γ .int := .index x ⟨0, by decide⟩ default
def dueE {n : Nat} {Γ : List Ty} (x : Expr T0 n Γ watchT) : Expr T0 n Γ (Ty.option (.point .ms)) := .index x ⟨1, by decide⟩ default

def ruleListE {k : Nat} {Γ : List Ty} {t : Ty} (n : String) (holds : Expr T0 k Γ (.dsl .closure [Ty.fn [t] Ty.bool]))
    (h : inDomain n = true := by decide) (hp : Prim.rule.ok T0 [t] = true := by rfl) : Expr T0 k Γ (.list (.dsl .rule [t])) :=
  .list (.cons (.call (.prim .rule [t] hp default) (.cons (.str ⟨n, h⟩) (.cons holds .nil))) .nil) default

def growE {k : Nat} {Γ : List Ty} (hk : 3 < k := by omega) : Expr T0 k Γ (.dsl .ownCommand [.int, .int, .int, .str]) :=
  .call (.prim .ownCommand [.int, .int, .int, .str] rfl ⟨default, ⟨"examples", "grow"⟩⟩)
    (.cons (ruleListE "small" (keptE 1)) (.cons (keptE 2)
      (.cons (ruleListE "grows" (keptE 3)) .nil)))

def sendE {n : Nat} {Γ : List Ty} (amount : Int) (hn : 4 < n := by omega) : Expr T0 n Γ (.dsl .request [.int]) :=
  .call (.prim .requestCommand [.int, .int, .int, .str] rfl default)
    (.cons growE (.cons (.int amount) (.cons (keptE 4) .nil)))
def rateE {n : Nat} {Γ : List Ty} (hn : 6 < n := by omega) : Expr T0 n Γ (.dsl .request [.int]) :=
  .call (.prim .requestExternalQuery [.int, .str, .int] rfl default)
    (.cons (.call (.prim .externalQuery [.str, .int] rfl ⟨default, ⟨"examples", "rate"⟩⟩)
        (.cons (keptE 5) .nil))
      (.cons (.str (str! "eur")) (.cons (keptE 6) .nil)))
def askKeyE {n : Nat} {Γ : List Ty} (key : Expr T0 n Γ .int) (hn : 8 < n := by omega) : Expr T0 n Γ (.dsl .request [.int]) :=
  .call (.prim .requestExternalQuery [.int, .int, .int] rfl default)
    (.cons (.call (.prim .externalQuery [.int, .int] rfl ⟨default, ⟨"examples", "ping"⟩⟩) (.cons (keptE 7) .nil))
      (.cons key (.cons (keptE 8) .nil)))
/-- The functions' bodies, each naming only functions before it. -/
def body : Handwritten.Bodies TypeTable.empty lawful
  | ⟨0, _⟩, n, _ => .lam (.case (.var .here)
    (.cons (.ctor ⟨0, by decide⟩ (.cons .wild .nil)) (.list (.cons (.int 1) .nil) default)
      (.cons (.ctor ⟨1, by decide⟩ (.cons .wild .nil)) (.list .nil default) .nil)) ⟨4, rfl⟩ default)
  | ⟨1, _⟩, n, _ => .lam (.bin .lt (.var .here) (.int 100) default)
  | ⟨2, _⟩, n, _ => .lam (.call (.prim .require [.list .int, .str] rfl default)
    (.cons (.bin .lt (.int 0) (ownPayloadE (.var .here)) default) (.cons (.str (str! "positive"))
      (.cons (.lam (.ctor (i := .prelude .result) (args := [.list .int, .str]) ⟨0, by decide⟩
        (.cons (.list (.cons (ownPayloadE (.var .here)) .nil) default) .nil) default)) .nil))))
  | ⟨3, _⟩, n, _ => .lam (.bin .le (ownDataE (.field (ft := Ty.ownCommandContext .int .int) "ctx" 0 (by simp) (.var .here) default))
    (.field (ft := .int) "data" 1 (by simp) (.var .here) default) default)
  | ⟨4, _⟩, n, _ => .lam (.list .nil default)
  | ⟨5, _⟩, n, _ => .lam (.bin .lt (.int 0) (.var (.there .here)) default)
  | ⟨6, _⟩, n, _ => .lam (.list (.cons (.var .here) .nil) default)
  | ⟨7, _⟩, n, _ => .lam (.bin .lt (.int 0) (.int 1) default)
  | ⟨8, _⟩, n, _ => .lam (.list .nil default)
  | ⟨9, _⟩, n, _ => .lam (.call (.prim .bagFromList [.int] rfl default)
      (.cons (iteE (.bin .lt (.int 0) (.var .here) default) (.list (.cons (.int 0) .nil) default) (.list .nil default)) .nil))
  | ⟨10, _⟩, n, _ => .lam (enterE (.tuple (.cons (.bin .add (countE (mctxE "state" 2 (.var .here))) (.int 1) default)
      (.cons (someE (.call (.prim .instantAdd [] rfl default) (.cons (mctxE "now" 3 (.var .here)) (.cons (.call (.prim .durationMilliseconds [] rfl default) (.cons (.int 10) .nil)) .nil))))
        .nil)) default))
  | ⟨11, _⟩, n, _ => .lam (iteE (.bin (.eq rfl) (countE (tctxE "state" 2 (.var .here))) (.int 1) default)
      (.case (dueE (tctxE "state" 2 (.var .here)))
        (.cons (.ctor ⟨0, by decide⟩ (.cons .bind .nil))
          (timerE (.var .here) (.tuple (.cons (.int 5) (.cons (someE (.var .here)) .nil)) default))
          (.cons (.ctor ⟨1, by decide⟩ .nil) noTimersE .nil)) ⟨4, rfl⟩ default) noTimersE)
  | ⟨12, _⟩, n, (hn : 12 ≤ n) => .lam (iteE (.bin (.eq rfl) (countE (mctxE "state" 2 (.var .here))) (.int 5) default) (.list (.cons pingE .nil) default) (.list .nil default))
  | ⟨13, _⟩, n, _ => .lam (.call (.prim .require [.list .int, .str] rfl default)
    (.cons (.bin .lt (.int 0) (payloadE (.var .here)) default) (.cons (.str (str! "positive"))
      (.cons (.lam (.ctor (i := .prelude .result) (args := [.list .int, .str]) ⟨0, by decide⟩
        (.cons (.list (.cons (payloadE (.var .here)) .nil) default) .nil) default)) .nil))))
  | ⟨14, _⟩, n, _ => .lam (.bin .le (dataE (.field (ft := Ty.commandContext .int .int .int) "ctx" 0 (by simp) (.var .here) default))
    (.field (ft := .int) "data" 1 (by simp) (.var .here) default) default)
  | ⟨15, _⟩, n, _ => .lam (queryDataE (.var .here))
  | ⟨16, _⟩, n, _ => .lam (.bin .add (applyDataE (.var .here)) (.var (.there .here)) default)
  | ⟨17, _⟩, n, _ => .lam (.var .here)
  | ⟨18, _⟩, n, _ => .lam (.bin .lt (.var .here) (.int 50) default)
  | ⟨19, _⟩, n, (hn : 19 ≤ n) => .lam
      (let e : Expr T0 n ([Ty.reactionContext .int, .int] ++ []) .int := .var (.there .here)
       let is (k : Int) : Expr T0 n ([Ty.reactionContext .int, .int] ++ []) Ty.bool := .bin (.eq rfl) e (.int k) default
       iteE (is 7) (.list (.cons (sendE 2) .nil) default) (iteE (is 1) (.list (.cons (sendE 1) .nil) default)
         (iteE (is 3) (.list (.cons (sendE 500) .nil) default) (.list .nil default))))
  | ⟨20, _⟩, n, (hn : 20 ≤ n) => .lam
      (iteE (.bin (.eq rfl) (countE (mctxE "state" 2 (.var .here))) (.int 5) default) (.list (.cons rateE .nil) default) (.list .nil default))
  | ⟨21, _⟩, n, _ => .lam (.bin .lt (.int 0) (.int 1) default)
  | ⟨22, _⟩, n, _ => .lam (.var .here)
  | ⟨23, _⟩, n, _ => .lam (enterE (.int 1))
  | ⟨24, _⟩, n, (hn : 24 ≤ n) => .lam (.list (.cons (askKeyE (mctxE "key" 1 (.var .here))) .nil) default)
  | ⟨25, _⟩, n, _ => .lam (applyDataE (.var .here))
  | ⟨26, _⟩, n, _ => .lam (.ctor ⟨1, by simp⟩ .nil default)
  | ⟨27, _⟩, n, _ => .lam (.bin (.eq rfl) (.var .here) (.int 1) default)
  | ⟨28, _⟩, n, _ => .lam (.bin (.eq rfl) (.var .here) (.int 5) default)
  | ⟨29, _⟩, n, _ => .lam (.bin (.eq rfl) (.var .here) (.var .here) default)
  | ⟨30, _⟩, n, _ => .lam (.bin (.eq rfl) (.var (.there .here)) (.int 2) default)
  | ⟨31, _⟩, n, _ => .lam (.bin (.eq rfl) (.var (.there .here)) (.int 99) default)
  | ⟨32, _⟩, n, _ => .lam (.bin (.eq rfl) (.var (.there .here)) (.bin .add (.var .here) (.int 1) default) default)
  | ⟨_ + 33, h⟩, _, _ => absurd h (by simp [signatures, siteTys])

abbrev Contents := Handwritten.Contents body

def holds (example_ : [Contents] → Bool) : Bool := Handwritten.holds body example_

variable [Contents]

abbrev T : Program := Handwritten.program body

def closed (i : Nat) {t : Ty} (h : signatures[i]? = some (.site (siteAt i) [] t) := by rfl) (ht : t.isStructureFree T = true := by rfl) :
    Fun T t :=
  ⟨⟨[], Handwritten.site (h := lawful) (siteAt i) i h (Handwritten.lt_size (h := lawful) h), ()⟩, ht⟩

def closedRequest (i : Nat) {ps : List Ty} {r : Ty} (h : signatures[i]? = some (.site (siteAt i) [] (.fn ps r)) := by rfl)
    (hps : (Ty.tuple ps).isStructureFree T = true := by rfl) (hr : r.isStructureFree T = false := by rfl) : RequestFun T ps r :=
  ⟨⟨[], Handwritten.site (h := lawful) (siteAt i) i h (Handwritten.lt_size (h := lawful) h), ()⟩, hps, hr⟩

theorem mem_apply (i : Nat) {ps : List Ty} {h : signatures[i]? = some (.site (siteAt i) [] (.fn ps (.list (.dsl .request [.int]))))}
    {hps : (Ty.tuple ps).isStructureFree T = true} {xs : (Ty.tuple ps).den0 T} {req : RequestV T .int}
    (hr : req ∈ (show List (RequestV T .int) from (closedRequest i h hps rfl).apply xs)) :
    req ∈ (show List (RequestV T .int) from
      (Handwritten.bodyAt body i h i (Nat.le_refl i)).eval T.look () (Ty.up _ hps xs)) :=
  Eq.mp (congrArg (fun l : List (RequestV T .int) => req ∈ l)
    (congrFun (Handwritten.site_body body (siteAt i) i h (Handwritten.lt_size (h := lawful) h) ()) (Ty.up _ hps xs))) hr

def watch : MachineV T .int .int :=
  { name := "watch", key := .int, state := watchT, instances := closed 9, initial := ((0 : Int), .inr (.inl ()), ()), on := closed 10,
    timers := some ⟨closed 11, .lateByAtMost 2 default⟩, entry := closedRequest 12, invariants := [], ref := default }

def I (x : Int) : Int := x

def add : CommandV T .int .int .int :=
  { handle := "add", payload := .int, rejection := .str, callers := ⟨[(1 : Int)], by simp⟩,
    validates := [{ name := str! "small", holds := closed 1, ref := default }], decide := closed 13,
    ensures := [{ name := str! "grows", holds := closed 14, ref := default }], ref := default }

/-- The own command `again` requests: `add`'s rules for the service itself. -/
def grow : OwnCommandV T .int .int :=
  { handle := "grow", payload := .int, rejection := .str, callers := (),
    validates := [{ name := str! "small", holds := closed 1, ref := default }], decide := closed 2,
    ensures := [{ name := str! "grows", holds := closed 3, ref := default }], ref := default }

def total : QueryV T .int .int :=
  { handle := "total", payload := .int, result := .int, callers := ⟨[(1 : Int)], by simp⟩, validates := [],
    resolve := closed 15, ref := default }

def svc : ServiceV T :=
  { name := "sum", data := .int, event := .int, caller := .int, initial := (0 : Int),
    apply := closed 16,
    subscriptions := [{ declaredBy := "peer", handle := "moved", event := .int, wrap := closed 17, ref := default }],
    declarations := [.command add, .query total],
    machines := [watch], reactions := [],
    invariants := [{ name := str! "under 50", holds := closed 18, ref := default }], deadlines := [],
    cascadeLimit := 2, ref := default,
    declared := [("mail", .externalCommand "ping" .str .int .str default)] }

theorem iteE_cases {n : Nat} (look : {t : Ty} → T0.GlobalBelow n t → t.den T0) {Γ : List Ty} {r : Ty}
    (c : Expr T0 n Γ Ty.bool) (a b : Expr T0 n Γ r) (ρ : Ty.dens T Γ) :
    ExprAt.eval look (iteE c a b) ρ = ExprAt.eval look a ρ ∨
      ExprAt.eval look (iteE c a b) ρ = ExprAt.eval look b ρ := by
  simp only [iteE, ExprAt.eval, ClausesAt.eval]
  split
  · exact .inl rfl
  · split
    · exact .inr rfl
    · rename_i h1 h2
      simp only [Pat.match] at h1 h2
      split at h1 <;> split at h2 <;> simp_all

theorem mem_iteE {n : Nat} {look : {t : Ty} → T0.GlobalBelow n t → t.den T0} {Γ : List Ty} {c : Expr T0 n Γ Ty.bool}
    {a b : Expr T0 n Γ (.list (.dsl .request [.int]))} {ρ : Ty.dens T0 Γ} {req : RequestV T0 .int}
    (h : req ∈ (show List (RequestV T0 .int) from ExprAt.eval look (iteE c a b) ρ)) :
    req ∈ (show List (RequestV T0 .int) from ExprAt.eval look a ρ) ∨ req ∈ (show List (RequestV T0 .int) from ExprAt.eval look b ρ) := by
  rcases iteE_cases look c a b ρ with e | e
  · exact .inl (e ▸ h)
  · exact .inr (e ▸ h)

theorem watch_ok {v : ServiceV T} (hv : v.event = .int)
    (hok : ∀ {Γ : List Ty} (ρ : Ty.dens T Γ), ReqOk v (hv ▸ ExprAt.eval T.look (pingE (n := 12)) ρ))
    (key : watch.key.den0 T) (st : watch.state.den0 T) (data : Ty.int.den0 T) (now : Int) :
    ∀ req ∈ watch.entryAt key st data now, ReqOk v (hv ▸ req) := by
  intro req heff
  replace heff := mem_iteE (n := 12) (mem_apply 12 heff)
  obtain heff | heff := heff <;> simp only [ExprAt.eval, ItemsAt.eval] at heff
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
def cmd (caller amount : Int) : Input svc := .command ⟨0, Nat.succ_pos _⟩ caller amount
def summary (s : State svc) (i : Input svc) : String := (step svc s i).outcome.summary
def after (s : State svc) (is : List (Input svc)) : State svc := (run svc s is).1
def wait (advance : Nat) : Input svc := .clock advance
def ring : Input svc := .timer ⟨⟨0, Nat.succ_pos _⟩, (0 : Int)⟩

#guard holds <| summary s0 (cmd 2 5) == "invalid callers"
#guard holds <| summary s0 (cmd 1 500) == "invalid rules [small]"
#guard holds <| summary s0 (cmd 1 0) == "rejected"
#guard holds <| summary s0 (cmd 1 5) == "accepted"
#guard holds <| summary s0 (cmd 1 60) == "fault invariant [under 50]"
#guard holds <| I (step svc s0 (cmd 1 60)).state.data == 0
#guard holds <| summary (after s0 [cmd 1 5]) (.query ⟨0, Nat.succ_pos _⟩ (1 : Int) (0 : Int)) == "resolved"
#guard holds <| I (after s0 [.event ⟨0, Nat.succ_pos _⟩ (7 : Int)]).data == 7
#guard holds <| let s := after s0 [cmd 1 5]; s.machines.toSigma.map (·.2.1.map fun i => (timerOf s.data i).isSome) == [[false]]
#guard holds <| let s := after s0 [cmd 1 5, cmd 1 1]
  s.machines.toSigma.map (·.2.1.map fun i => (timerOf s.data i).map (·.1)) == [[some 10]]
#guard holds <| summary (after s0 [cmd 1 5, cmd 1 1, wait 9]) ring == "notEnabled timerNotDue"
#guard holds <| (step svc (after s0 [cmd 1 5, cmd 1 1]) (wait 10)).out.length == 0
#guard holds <| (step svc (after s0 [cmd 1 5, cmd 1 1, wait 12]) ring).out.map (·.name) == ["ping"]
#guard holds <| summary (after s0 [cmd 1 5, cmd 1 1]) (wait 13) == "notEnabled timerLate"
#guard holds <| (step svc (after s0 [cmd 1 5, cmd 1 1, wait 10]) ring).out.map (·.name) == ["ping"]
#guard holds <| summary (after s0 [cmd 1 5, cmd 1 1, wait 10, ring]) ring == "notEnabled timerNotDue"
#guard holds <| (after s0 [wait 5, wait 4]).now == 9
#guard holds <| summary (after s0 [cmd 1 5, cmd 1 1, wait 10, ring]) (.response 0 ⟨Ty.result .int .str, .inl ((0 : Int), ())⟩) ==
  "accepted"
#guard holds <| summary s0 (.response 0 ⟨Ty.result .int .str, .inl ((0 : Int), ())⟩) == "notEnabled unmatched"
#guard holds <| summary (after s0 [cmd 1 5, cmd 1 1, wait 10, ring]) (.response 0 ⟨.int, (0 : Int)⟩) == "notEnabled unmatched"
def again : ReactionV T .int .int :=
  { name := "again", react := closedRequest 19, ref := default }
def loop : ServiceV T := { svc with declarations := [.command add, .query total, .ownCommand grow], reactions := [again] }

theorem sendE_ok {Γ : List Ty} (amount : Int) (ρ : Ty.dens T Γ) :
    ReqOk loop (ExprAt.eval T.look (sendE (n := 19) amount) ρ) := by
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
    replace heff := mem_iteE (n := 19) (mem_apply 19 heff)
    obtain heff | heff := heff
    · simp only [ExprAt.eval, ItemsAt.eval] at heff
      cases heff with
      | head => exact sendE_ok _ _
      | tail _ h => cases h
    obtain heff | heff := mem_iteE heff
    · simp only [ExprAt.eval, ItemsAt.eval] at heff
      cases heff with
      | head => exact sendE_ok _ _
      | tail _ h => cases h
    obtain heff | heff := mem_iteE heff <;> simp only [ExprAt.eval, ItemsAt.eval] at heff
    · cases heff with
      | head => exact sendE_ok _ _
      | tail _ h => cases h
    · cases heff)
def ev (x : Int) : Input loop := .event ⟨0, Nat.succ_pos _⟩ x
#guard holds <| I (step loop (State.init loop) (ev 7)).state.data == 9
#guard holds <| ((step loop (State.init loop) (ev 7)).events.map I) == [7, 2]
#guard holds <| (step loop (State.init loop) (ev 3)).outcome.summary == "fault invalidOwnRequest grow rules [small]"
#guard holds <| (step loop (State.init loop) (ev 1)).outcome.summary == "fault cascadeLimit"
/-- An example's spec names only types its checks evaluate to be within the table. -/
def specOf (vs : List (ServiceV T)) (xs : List (ExternalV T)) : UnresolvedSpec T :=
  let unresolved (v : ServiceV T) : UnresolvedService T :=
    { v with
      subscriptions := []
      deadlines := v.deadlines.map fun r => { r with within := (r.within : Int) }
      cascadeLimit := (v.cascadeLimit : Int)
      declared := xs.flatMap fun x => x.declarations.map (x.name, ·) }
  ⟨vs.map unresolved, xs, by simp [unresolved], by simp [unresolved]⟩
#guard holds <| ((UnresolvedSpec.illegal (specOf [svc, { svc with name := "other" }] []) [] (fun _ => [])) |>.filter (·.broken matches .duplicateDeclaration ..)).length == 2
def last (v : ServiceV T) [Runnable v] (is : List (Input v)) : Option String :=
  ((run v (State.init v) is).2.getLast?).map (·.outcome.summary)
#guard holds <| ((pingE (n := 1) (Γ := [])).collect handlesV).map (fun h => (h.kind, h.name)) == [(.externalCommand, "ping")]
#guard holds <| ((UnresolvedSpec.illegal (specOf [svc] [⟨"mail", [.externalCommand "ping" .str .int .str default], default⟩]) (((pingE (n := 1) (Γ := [])).collect handlesV).map ((default : NodeRef), ·)) (fun _ => [])) |>.filter
  (·.broken matches .unknownHandle ..)).isEmpty
#guard holds <| ((UnresolvedSpec.illegal (specOf [{ svc with declared := [("mail", .externalCommand "ping" .str .int .int default)] }] [⟨"mail", [.externalCommand "ping" .str .int .int default], default⟩]) (((pingE (n := 1) (Γ := [])).collect handlesV).map ((default : NodeRef), ·)) (fun _ => [])) |>.filter
  (·.broken matches .unknownHandle ..)).length == 1
#guard holds <| ((UnresolvedSpec.illegal (specOf [loop] []) [] (fun _ => [.ownCommand "grow" .int .int .int .str])) |>.filter
  (·.broken matches .unknownHandle ..)).isEmpty
#guard holds <| ((UnresolvedSpec.illegal (specOf [svc] []) [] (fun _ => [.ownQuery "total" .int .int .int])) |>.filter
  (·.broken matches .unknownHandle ..)).length == 1
#guard holds <| ((UnresolvedSpec.illegal (specOf [svc] []) [] (fun _ => [.ownCommand "other" .int .int .int .int])) |>.filter
  (·.broken matches .unknownHandle ..)).length == 1
#guard holds <| ((UnresolvedSpec.illegal (specOf [svc] []) [(default, .command "add" .int .int .int .int .int), (default, .query "get" .int .int .int .int)] (fun _ => [])) |>.filter
  fun f => f.broken matches .nameNotLiteral .. | .unknownHandle ..).isEmpty
def asking : ServiceV T :=
  { svc with machines := [{ watch with entry := closedRequest 20 }],
             declared := [("fx", .externalQuery "rate" .str .int (closed 21) default)] }
instance runnable_asking : Runnable asking := Runnable.of_requests (by
    intro m hm key st data now req heff
    obtain rfl := List.mem_singleton.1 hm
    replace heff := mem_iteE (n := 20) (mem_apply 20 heff)
    obtain heff | heff := heff <;> simp only [ExprAt.eval, ItemsAt.eval] at heff
    · cases heff with
      | head =>
        simp [rateE, ExprAt.eval, ExprsAt.eval, Prim.den, ReqOk, ExternalRequestV.ownerIn, Step.requestOwner,
          Step.requestDeclaredBy, asking]
        rfl
      | tail _ h => cases h
    · cases heff)
  (by intro x hx; cases hx)
def askingUntil : List (Input asking) :=
  [.command ⟨0, Nat.succ_pos _⟩ (1 : Int) (5 : Int), .command ⟨0, Nat.succ_pos _⟩ (1 : Int) (1 : Int),
    .clock 10, .timer ⟨⟨0, Nat.succ_pos _⟩, (0 : Int)⟩]
#guard holds <| last asking (askingUntil ++ [.response 0 ⟨.int, (-1 : Int)⟩]) == some "notEnabled responseBreaks"
#guard holds <| last asking (askingUntil ++ [.response 0 ⟨.int, (-1 : Int)⟩, .response 0 ⟨.int, (3 : Int)⟩]) == some "accepted"
def specWith (xs : List (ExternalV T)) : UnresolvedSpec T :=
  let d : ServiceDecl T :=
    { svc.toServiceOf with
      subscriptions := svc.subscriptions.map (·.toSubscriptionDecl)
      deadlines := []
      cascadeLimit := (svc.cascadeLimit : Int) }
  Prim.spec.den (T := T) default [] rfl ([d], xs, ())
#guard holds <| ((specWith [⟨"text", [.topic "moved" .str default], default⟩, ⟨"clock", [.topic "moved" .int default], default⟩]).services.map fun v =>
  v.subscriptions.map (·.declaredBy)) == [[some "clock"]]
#guard holds <| ((specWith [⟨"text", [.topic "moved" .str default], default⟩]).services.map fun v => v.subscriptions.map (·.declaredBy)) == [[none]]
#guard holds <| ((UnresolvedSpec.illegal (specWith [⟨"text", [.topic "moved" .str default], default⟩]) [] (fun _ => [])) |>.filter (·.broken matches .unknownTopic ..)).length == 1
#guard holds <| (run svc s0 [cmd 1 5, cmd 2 5, wait 3]).2.length == 3

def perKey : MachineV T (.bag .int) .int :=
  { name := "perKey", key := .int, state := .int, instances := closed 22, initial := (0 : Int),
    on := closed 23, timers := none, entry := closedRequest 24,
    invariants := [], ref := default }
def keyed : ServiceV T :=
  { name := "keyed", data := .bag .int, event := .int, caller := .int, initial := ([] : List Int),
    apply := closed 25,
    subscriptions := [{ declaredBy := "p", handle := "e", event := .int, wrap := closed 17, ref := default }],
    declarations := [], machines := [perKey], reactions := [],
    invariants := [], deadlines := [],
    cascadeLimit := 2, ref := default,
    declared := [("x", .externalQuery "ping" .int .int (closed 7) default)] }
instance runnable_keyed : Runnable keyed := Runnable.of_requests (by
    intro m hm key st data now req heff
    obtain rfl : m = perKey := List.mem_singleton.1 hm
    replace heff : req ∈ (show List (RequestV T .int) from [ExprAt.eval T.look (askKeyE (n := 24) _) _]) := mem_apply 24 heff
    cases heff with
    | head =>
      simp [askKeyE, ExprAt.eval, ExprsAt.eval, Prim.den, ReqOk, ExternalRequestV.ownerIn, Step.requestOwner,
        Step.requestDeclaredBy, keyed]
      rfl
    | tail _ h => cases h)
  (by intro x hx; cases hx)
def asked (r : Stepped keyed) : List (Nat × Int) := r.out.map fun o => (o.id, match o.payload with | ⟨.int, x⟩ => x | _ => 0)
def tick (s : State keyed) (keys : List Int) : Stepped keyed :=
  step keyed { s with data := keys } (.event ⟨0, Nat.succ_pos _⟩ (0 : Int))
#guard holds <| asked (tick (State.init keyed) [3, 1, 2]) == [(0, 1), (1, 2), (2, 3)]
#guard holds <| asked (tick (State.init keyed) [2, 1, 3]) == asked (tick (State.init keyed) [3, 1, 2])
#guard holds <| asked (tick (tick (State.init keyed) [3]).state [1, 3]) == [(1, 1), (2, 3)]

end Tazuna.Ir.StepExamples
