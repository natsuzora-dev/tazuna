import Tazuna.Prove.Sound
import Tazuna.Sha256

/-! What is kept of the answer to a question, and what it is worth when it is read again.

A proof is kept as what it used and picked, and the hash of the script that z3 said `unsat` to: the script is made again
from these and the question, and is the one that was asked where its hash is that one. A state is run again. So what a
file says is believed in one thing only: that z3 said `unsat` to the script of that hash. That there was no answer
proves nothing. -/

namespace Tazuna.Keep

open Tazuna.Core Tazuna.Smt Tazuna.Ask Tazuna.Prove
open Tazuna.Questions (Question)
open Tazuna.Meaning (RuleOf)

inductive Kept where
  /-- `uses` are places in `Said.labels` -/
  | proof (uses : List Nat) (picks : List Pick) (script : String)
  | state (values : List Val)
  | gaveUp (why : Why)

namespace Kept

open Smt.Text (SExp group quote nat?)

def showInt (i : Int) : String := toString i

def int? (w : String) : Option Int := match w.toList with
  | '-' :: ds => (nat? ds).map (-·)
  | ds => (nat? ds).map .ofNat

mutual

def showVal : Val → String
  | .b x => toString x
  | .n i => showInt i
  | .s t => quote t
  | .id (.made n l) => group ["made", showInt n, quote l]
  | .id (.outside n) => group ["outside", showInt n]
  | .con k xs => group ("con" :: toString k :: showVals xs)
  | .lst xs => group ("list" :: showVals xs)
  | .bag xs => group ("bag" :: showVals xs)
  | .tbl rs => group ("table" :: showRows rs)

def showVals : List Val → List String
  | [] => []
  | x :: xs => showVal x :: showVals xs

def showRows : List (Val × Val) → List String
  | [] => []
  | (k, v) :: rs => showVal k :: showVal v :: showRows rs

end

mutual

def val? : SExp → Option Val
  | .txt t => some (.s t)
  | .word "true" => some (.b true)
  | .word "false" => some (.b false)
  | .word w => (int? w).map .n
  | .list [.word "made", .word n, .txt l] => (int? n).map fun n => .id (.made n l)
  | .list [.word "outside", .word n] => (int? n).map fun n => .id (.outside n)
  | .list (.word "con" :: .word k :: xs) => do return .con (← nat? k.toList) (← vals? xs)
  | .list (.word "list" :: xs) => (vals? xs).map .lst
  | .list (.word "bag" :: xs) => (vals? xs).map .bag
  | .list (.word "table" :: xs) => (rows? xs).map .tbl
  | .list _ => none

def vals? : List SExp → Option (List Val)
  | [] => some []
  | x :: xs => do return (← val? x) :: (← vals? xs)

def rows? : List SExp → Option (List (Val × Val))
  | [] => some []
  | k :: v :: xs => do return (← val? k, ← val? v) :: (← rows? xs)
  | [_] => none

end

def showPick : Pick → String
  | .at i t => group ["at", toString i, toString t]
  | .reached i => group ["reached", toString i]
  | .outermost i => group ["outermost", toString i]
  | .differ sums ts => group ["differ", group (sums.map fun (k, i) => group [showInt k, toString i]),
      group (ts.map toString)]
  | .count hi => group ["count", toString hi]
  | .shift i => group ["shift", toString i]
  | .swap i j => group ["swap", toString i, toString j]

private def nats? (xs : List SExp) : Option (List Nat) := xs.mapM fun
  | .word w => nat? w.toList
  | _ => none

def pick? : SExp → Option Pick
  | .list [.word "differ", .list sums, .list ts] => do
      return .differ (← sums.mapM fun
        | .list [.word k, .word i] => do return (← int? k, ← nat? i.toList)
        | _ => none) (← nats? ts)
  | .list (.word w :: xs) => do match w, ← nats? xs with
      | "at", [i, t] => return .at i t
      | "reached", [i] => return .reached i
      | "outermost", [i] => return .outermost i
      | "count", [i] => return .count i
      | "shift", [i] => return .shift i
      | "swap", [i, j] => return .swap i j
      | _, _ => none
  | _ => none

def write : Kept → String
  | proof uses picks script => group ["proof", group (uses.map toString), group (picks.map showPick), script] ++ "\n"
  | state vs => group ("state" :: vs.map showVal) ++ "\n"
  | gaveUp why => group ("gave-up" :: match why with
      | .rounds n => ["rounds", toString n]
      | .things n => ["things", toString n]
      | .items n => ["items", toString n]
      | .noAnswer n => ["no-answer", toString n]
      | .unread => ["unread"]
      | .unconfirmed => ["unconfirmed"]) ++ "\n"

def read (t : String) : Option Kept :=
  match (Smt.Text.tokens (.word []) [] t.toList).bind (Smt.Text.parse [] []) with
  | some [.list [.word "proof", .list uses, .list picks, .word script]] => do
      return .proof (← nats? uses) (← picks.mapM pick?) script
  | some [.list (.word "state" :: vs)] => (vals? vs).map .state
  | some [.list [.word "gave-up", .word "unread"]] => some (.gaveUp .unread)
  | some [.list [.word "gave-up", .word "unconfirmed"]] => some (.gaveUp .unconfirmed)
  | some [.list [.word "gave-up", .word why, .word n]] => do match why, ← nat? n.toList with
      | "rounds", n => return .gaveUp (.rounds n)
      | "things", n => return .gaveUp (.things n)
      | "items", n => return .gaveUp (.items n)
      | "no-answer", n => return .gaveUp (.noAnswer n)
      | _, _ => none
  | _ => none

end Kept

def hash (script : String) : String := Sha256.hex script.toUTF8

private def values : {ts : List Ty} → Env Run ts → List Val
  | [], _ => []
  | _ :: _, e => e.1 :: values e.2

private def envOf : (ts : List Ty) → List Val → Option (Env Run ts)
  | [], [] => some PUnit.unit
  | _ :: ts, v :: vs => (envOf ts vs).map (v, ·)
  | _, _ => none

variable {q : Question} {left : List RuleOf}

def keep (said : SaidOf q) (o : Outcome q left) (script : String) : Kept := match o with
  | .proved uses picks => .proof (uses.map said.labels.idxOf) picks (hash script)
  | .noProof (.open e _) => .state (values e)
  | .noProof (.gaveUp why) => .gaveUp why

def Kept.recall (k : Kept) (left : List RuleOf) (said : SaidOf q) : Option (Outcome q left) := match k with
  | .proof uses picks script => (uses.mapM (said.labels[·]?)).bind fun uses =>
      (Smt.text ((picks.foldl Said.pick said).only uses).script).bind fun t =>
        if hash t == script then some (.proved uses picks) else none
  | .state vs => (envOf q.us.tys vs).bind fun e =>
      (breaks? q.us (q.breaks (keeps left)) e).map fun h => .noProof <| .open e h.down
  | .gaveUp why => some (.noProof <| .gaveUp why)

theorem Kept.recall_proof {k : Kept} {said : SaidOf q} {uses : List Questions.Label} {picks : List Pick}
    (h : k.recall left said = some (.proved uses picks))
    (told : ∀ uses picks script, k = .proof uses picks script →
      ∀ cs t, Smt.text cs = some t → hash t = script → Unsat cs) : Proof q uses := by
  unfold Kept.recall at h
  split at h
  · rename_i uses picks script
    obtain ⟨uses, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i hs; cases h; exact ⟨_, .inr (told _ picks script rfl _ t ht (eq_of_beq hs))⟩
    · cases h
  · obtain ⟨e, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨h, _, h'⟩ := Option.map_eq_some_iff.1 h
    cases h'
  · cases h

end Tazuna.Keep
