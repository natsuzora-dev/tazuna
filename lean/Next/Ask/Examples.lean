import Next.Ask
import Next.Ask.Size
import Next.Ask.Sample
import Next.Ask.Unknown
import Next.Ask.Agree
import Next.Ask.Question
import Next.Smt.Examples

/-! The sample service read twice: over values, where its handlers and rules say what they should,
and over shapes, where what a question costs is counted.

The counts below are what the shape is for: a `case` on something the state does not settle is
followed once, not once for each way it could go. -/

namespace Tazuna.Ask
namespace Examples

open Tazuna.Core Tazuna.Smt Tazuna.Sample

/-! ## Over values -/

private def vPending (at_ : Int) : Val := .con 0 [.n at_]
private def vSent : Val := .con 1 []
private def vTask (title : Gleam.Str) (rem : Val) : Val := .con 0 [.s title, rem]
private def vData (rows : List (Val × Val)) : Val := .con 0 [.tbl rows]
private def vAdded (k : Val) (title : Gleam.Str) (at_ : Int) : Val := .con 0 [k, .s title, .n at_]
private def vCompleted (k : Val) : Val := .con 1 [k]
private def vReminded (k : Val) (title : Gleam.Str) : Val := .con 2 [k, .s title]
private def vApply (d e : Val) : Val := .con 0 [d, e]
private def vAsk (body : Val) : Val := .con 0 [.con 0 [], body]
private def vStep (now fresh : Int) : Val := .con 0 [.n now, .n fresh]
private def vDone (d body : Val) (now fresh : Int) : Val := .con 0 [d, vAsk body, vStep now fresh]
private def vAlways (d : Val) (past : List Val) : Val := .con 0 [d, .bag past]
private def vTimed (at_ : Int) (e : Val) : Val := .con 0 [.n at_, e]

private def k1 : Val := .id (.outside 1)
private def k2 : Val := .id (.outside 2)

/-- The handler or rule is worth this value at this argument, as the language's own `==` says. -/
private def gives {a t : Ty} (f : Fn a t) (x v : Val) : Bool := Val.eqvAt t (run f (x, PUnit.unit)) v

private def applyGives (d e after : Val) : Bool := gives applyT (vApply d e) after

#guard applyGives (vData []) (vAdded k1 str!"milk" 5) (vData [(k1, vTask str!"milk" (vPending 5))])
#guard applyGives (vData [(k1, vTask str!"milk" (vPending 5))]) (vCompleted k1) (vData [])
#guard applyGives (vData [(k1, vTask str!"milk" (vPending 5))]) (vReminded k1 str!"milk")
  (vData [(k1, vTask str!"milk" vSent)])
#guard applyGives (vData [(k1, vTask str!"milk" (vPending 5))]) (vCompleted k2)
  (vData [(k1, vTask str!"milk" (vPending 5))])

-- `add` writes one event, and `apply` of it opens the row an hour ahead.
#guard gives addEvent (.con 0 [vData [], vAsk (.s str!"milk"), vStep 1000 7])
  (vAdded (.id (.made 7 str!"task")) str!"milk" (1000 + 3600000))

#guard gives completeWhen (vDone (vData [(k1, vTask str!"milk" (vPending 5))]) k1 0 0) (.b true)
#guard gives completeWhen (vDone (vData []) k1 0 0) (.b false)

#guard gives openTasks (vDone (vData [(k1, vTask str!"a" vSent), (k2, vTask str!"b" vSent)]) k1 0 0)
  (.n 2)

#guard gives remindDue (.con 0 [k1, vTask str!"milk" (vPending 5)]) (.con 0 [.n 5])
#guard gives remindDue (.con 0 [k1, vTask str!"milk" vSent]) (.con 1 [])

#guard gives remindEvent (.con 0 [k1, vTask str!"milk" (vPending 5)]) (vReminded k1 str!"milk")

#guard gives sendMails (vReminded k1 str!"milk") (.bag [.con 0 [.s str!"milk"]])
#guard gives sendMails (vCompleted k1) (.bag [])

#guard gives noTitleIsEmpty (vAlways (vData [(k1, vTask str!"milk" vSent)]) []) (.b true)
#guard gives noTitleIsEmpty (vAlways (vData [(k1, vTask str!"" vSent)]) []) (.b false)

-- An added task that is still open as it was told to be keeps the rule.
#guard gives addedWaitsOrIsSettled
    (vAlways (vData [(k1, vTask str!"milk" (vPending (1000 + 3600000)))])
      [vTimed 1000 (vAdded k1 str!"milk" (1000 + 3600000))]) (.b true)

-- One that is gone from the table and was never settled breaks it.
#guard gives addedWaitsOrIsSettled
    (vAlways (vData []) [vTimed 1000 (vAdded k1 str!"milk" (1000 + 3600000))]) (.b false)

-- One that was completed keeps it.
#guard gives addedWaitsOrIsSettled
    (vAlways (vData [])
      [vTimed 1000 (vAdded k1 str!"milk" (1000 + 3600000)), vTimed 1200 (vCompleted k1)]) (.b true)

#guard gives whenWaiting (vDone (vData [(k1, vTask str!"milk" (vPending 5))]) k1 0 0) (.b true)
#guard gives whenWaiting (vDone (vData [(k1, vTask str!"milk" vSent)]) k1 0 0) (.b false)
#guard gives whenWaiting (vDone (vData []) k1 0 0) (.b false)

#guard gives postpone (.con 0 [vData [(k1, vTask str!"milk" (vPending 5)), (k2, vTask str!"tea" vSent)],
    .n 60000]) (vData [(k1, vTask str!"milk" (vPending 60005)), (k2, vTask str!"tea" vSent)])

#guard gives waitingAtMostAll
    (.con 0 [vData [(k1, vTask str!"milk" (vPending 5)), (k2, vTask str!"tea" vSent)]]) (.b true)

/-! `tidy`: three events, one after the other. -/
private def tidied : Val :=
  (threeEvents.foldl (fun (d : Val) (e : Fn DoneArgs Ev) =>
      let args := vDone (vData [(k1, vTask str!"milk" (vPending 5))]) k1 1000 7
      run applyT (vApply d (run e (args, PUnit.unit)), PUnit.unit))
    (vData [(k1, vTask str!"milk" (vPending 5))]))

#guard Val.eqvAt Data tidied (vData
  [(.id (.made 7 str!"task"), vTask str!"and again" (vPending (5 + 7200000)))])

/-! ## Over shapes -/

private def someData : List Val :=
  [vData [], vData [(k1, vTask str!"milk" vSent)], vData [(k1, vTask str!"milk" (vPending 3600005))],
    vData [(k1, vTask str!"" (vPending 9)), (k2, vTask str!"tea" vSent)]]

#guard someData.all fun d =>
  Agree.agrees whenWaiting (vDone d k1 0 0) && Agree.agrees waitingAtMostAll (.con 0 [d])
#guard someData.all fun d => Agree.agrees addedWaitsOrIsSettled
  (vAlways d [vTimed 5 (vAdded k1 str!"milk" 9), vTimed 6 (vCompleted k2), vTimed 7 (vReminded k2 str!"")])
#guard someData.all fun d => Agree.agrees addedWaitsOrIsSettled
  (vAlways d [vTimed 5 (vAdded k1 str!"milk" 9), vTimed 6 (vCompleted k1)])

#guard Agree.answersAgree postpone (someData.map fun d => .con 0 [d, .n 3])
#guard Agree.answersAgree (afterEvents threeEvents)
  (someData.flatMap fun d => [vDone d k1 1 7, vDone d k2 4 7])

private def dataS : Shape Data := unknown ⟨"data", [], []⟩ Data
private def pastS : Shape Past := unknown ⟨"past", [], []⟩ Past
private def askS : Shape (Ask Idt) := .con 0 rfl (unknownFields ⟨"ask", [], []⟩ _ 0)
private def stepS : Shape Step := .con 0 rfl (unknownFields ⟨"step", [], []⟩ _ 0)
private def byS : Shape .duration := unknown ⟨"by", [], []⟩ .duration

private def doneArgsS : Shape DoneArgs := .con 0 rfl (.cons dataS (.cons askS (.cons stepS .nil)))
private def alwaysArgsS (d : Shape Data) : Shape AlwaysArgs :=
  .con 0 rfl (.cons d (.cons pastS .nil))
private def postponeArgsS : Shape PostponeArgs := .con 0 rfl (.cons dataS (.cons byS .nil))
private def dataArgsS : Shape DataArgs := .con 0 rfl (.cons dataS .nil)

/-- One handler or rule, asked about one shape. -/
private def asked {a t : Ty} (f : Fn a t) (x : Shape a) : Shape t := ask f 0 (x, PUnit.unit)

/-! ### What the shapes cost -/

private def after3 : Shape Data := asked (afterEvents threeEvents) doneArgsS
private def afterPostpone : Shape Data := asked postpone postponeArgsS

private def tidyWaits : Exp := (asked whenWaiting doneArgsS).toExp
private def tidyRule : Exp := (asked noTitleIsEmpty (alwaysArgsS after3)).toExp
private def postponeRule : Exp := (asked noTitleIsEmpty (alwaysArgsS afterPostpone)).toExp
private def filterCount : Exp := (asked waitingAtMostAll dataArgsS).toExp
private def addedRule : Exp := (asked addedWaitsOrIsSettled (alwaysArgsS dataS)).toExp

-- Each as the node count, and the count once equal subexpressions are counted once. The state
-- after three events behind two `case`s is 114 nodes, and the rule over it 41: a `case` on what the
-- state does not settle costs one reading of each arm, not one of the whole rule.
#guard (Shape.nodes 0 dataS, Shape.nodes 0 after3, Shape.nodes 0 afterPostpone) == (6, 114, 52)
#guard (tidyWaits.nodes, tidyWaits.shared) == (7, 6)
#guard (tidyRule.nodes, tidyRule.shared) == (41, 23)
#guard (postponeRule.nodes, postponeRule.shared) == (18, 12)
#guard (filterCount.nodes, filterCount.shared) == (14, 10)
#guard (addedRule.nodes, addedRule.shared) == (79, 44)

-- What a sum here is over is seen to be finite.
#guard Smt.Examples.finite filterCount == (2, 2)
#guard Smt.Examples.finite (asked openTasks doneArgsS).toExp == (1, 1)

/-! ### A `let` is asked once, however often it is used

Each of forty `let`s uses the one before twice, so read as a tree the answer has 2 ^ 40 leaves. -/

/-- `let x = x + x`, this many times. -/
private def doubled {ctx : List Ty} : Nat → Term (.int :: ctx) .int
  | 0 => Term.v0
  | n + 1 => .let_ (Term.add Term.v0 Term.v0) (doubled n)

/-- `let t = table.map_values(t, fn(_, v) { v + v })`, this many times. -/
private def doubledRows {ctx : List Ty} : Nat → Term (.table .int .int :: ctx) (.table .int .int)
  | 0 => Term.v0
  | n + 1 => .let_ (Term.op1 (.tableMapValues .int .int .int rfl) (Term.args1 Term.v0)
      (Term.add Term.v1 Term.v1)) (doubledRows n)

/-- How many nodes stand on the way down through the first arguments. -/
private def leftDepth (e : Exp) : Nat :=
  let depths := e.graph.nodes.foldl (init := #[]) fun (acc : Array Nat) n => acc.push <|
    match n with
    | .app _ (a :: _) => acc[a]?.elim 0 (· + 1)
    | _ => 0
  depths[e.root]?.elim 0 id

#guard leftDepth (ask (doubled (ctx := []) 40) 0 (unknown ⟨"x", [], []⟩ .int, PUnit.unit)).toExp == 40
#guard match ask (doubledRows (ctx := []) 40) 0 (unknown ⟨"t", [], []⟩ (.table .int .int), PUnit.unit) with
  | .table _ at_ => leftDepth (at_ 0 (.int 7)).toExp == 40
  | _ => false

/-! ### A value has at most one entry for each constructor -/

/-- `let r = case r { Ok(k) -> table.get(t, k)  Error(_) -> table.get(t, n) }`, this many times. -/
private def lookedUp {ctx : List Ty} (t : Var ctx (.table .int .int)) :
    Nat → Term (.res .int .nil :: ctx) (.res .int .nil)
  | 0 => Term.v0
  | n + 1 =>
      let get := fun {c} (t : Var c (.table .int .int)) (k : Term c .int) =>
        Term.op (.tableGet .int .int rfl) (Term.args2 (.var t) k)
      .let_ (.case Term.v0 (.cons (get (.there (.there t)) Term.v0)
        (.cons (get (.there (.there t)) (.int n)) .nil))) (lookedUp (.there t) n)

@[reducible] private def Rows : Ty := .table .int .int

private def lookup (n : Nat) : Fn Rows (.res .int .nil) :=
  .let_ (Term.ok_ (.int 0)) (lookedUp .here n)

private def entries {cs : Ctors} : Entries cs → Nat
  | .nil => 0
  | .absent es => entries es
  | .present _ _ es => entries es + 1

#guard [1, 2, 4, 8, 16].all fun n =>
  entries (entriesOf (asked (lookup n) (unknown ⟨"t", [], []⟩ Rows))) == 2
#guard [1, 2, 4, 6].map (fun n => (asked (lookup n) (unknown ⟨"t", [], []⟩ Rows)).toExp.shared)
  == [7, 11, 25, 39]
#guard [[], [(0, 1)], [(0, 1), (1, 0)], [(1, 2), (2, 0)]].all fun rows =>
  [1, 2, 3].all fun n =>
    Agree.agrees (lookup n) (.tbl (rows.map fun r => (.n r.1, .n r.2)))

private abbrev rowsU : Unknowns := [("t", Rows)]

/-- The script that asks whether the look-ups end at `Ok(0)`. -/
private def lookupScript (n : Nat) : List Command :=
  Smt.script (rowsU.question [] (Term.same (lookup n) (Term.ok_ (.int 0)))) []

-- One line for each part used, however many ways lead to it.
#guard [1, 2, 4, 8, 16].map (fun n => (lookupScript n).length) == [9, 13, 25, 49, 97]
#guard (Smt.text (lookupScript 16)).any (·.length < 4000)

end Examples
end Tazuna.Ask
