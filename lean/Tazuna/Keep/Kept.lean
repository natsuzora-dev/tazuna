import Tazuna.Prove.Sound
import Tazuna.Questions.Question
import Tazuna.Sha256

/-! What is kept of the answer to a question, and what it is worth when it is read again.

A proof is kept as what was picked and the hash of the script that z3 said `unsat` to: the script is made again
from the question and those picks, and is the one that was asked where its hash is that one. A state is run again.
So what a file says is believed in one thing only: that z3 said `unsat` to the script of that hash.
That there was no answer proves nothing. -/

namespace Tazuna.Keep

open Tazuna.Core Tazuna.Smt Tazuna.Ask Tazuna.Prove

inductive Kept where
  | proof (picks : List Pick) (script : String)
  | state (values : List Val)
  | gaveUp (why : Why)

/-! ## As text -/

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
  | proof picks script => group ["proof", group (picks.map showPick), script] ++ "\n"
  | state vs => group ("state" :: vs.map showVal) ++ "\n"
  | gaveUp why => group ("gave-up" :: match why with
      | .rounds n => ["rounds", toString n]
      | .things n => ["things", toString n]
      | .items n => ["items", toString n]
      | .noAnswer n => ["no-answer", toString n]
      | .unread => ["unread"]
      | .unconfirmed => ["unconfirmed"]) ++ "\n"

/-- None where it does not read as something that `write` wrote. -/
def read (t : String) : Option Kept :=
  match (Smt.Text.tokens (.word []) [] t.toList).bind (Smt.Text.parse [] []) with
  | some [.list [.word "proof", .list picks, .word script]] => (picks.mapM pick?).map (.proof · script)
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

/-! ## Kept, and read again -/

def hash (script : String) : String := Sha256.hex script.toUTF8

variable {us : Unknowns} {breaks : Env Run us.tys → Bool}

private def values : {ts : List Ty} → Env Run ts → List Val
  | [], _ => []
  | _ :: _, e => e.1 :: values e.2

private def envOf : (ts : List Ty) → List Val → Option (Env Run ts)
  | [], [] => some PUnit.unit
  | _ :: ts, v :: vs => (envOf ts vs).map (v, ·)
  | _, _ => none

/-- What is kept of an answer. `script` is what was said to z3 last, of which it said `unsat`. -/
def keep (o : Outcome us breaks) (script : String) : Kept := match o with
  | .proved picks => .proof picks (hash script)
  | .noProof (.open e _) => .state (values e)
  | .noProof (.gaveUp why) => .gaveUp why

/-- The answer again. None where what is kept is no answer to this question: another script, or a state that is
none of it. -/
def Kept.recall (k : Kept) (q : Questions.Question) (said : Said (q.us.question q.breaks)) :
    Option (Outcome q.us q.breaks) := match k with
  | .proof picks script => (Smt.text (picks.foldl Said.pick said).script).bind fun t =>
      if hash t == script then some (.proved picks) else none
  | .state vs => (envOf q.us.tys vs).bind fun e => (breaks? q.us q.breaks e).map fun h => .noProof <| .open e h.down
  | .gaveUp why => some (.noProof <| .gaveUp why)

/-- **What is read again as proved is a proof**, where z3 said `unsat` only of scripts that no model satisfies,
and said it of the script of this hash. -/
theorem Kept.recall_proof {k : Kept} {q : Questions.Question} {said : Said (q.us.question q.breaks)}
    {picks : List Pick} (h : k.recall q said = some (.proved picks))
    (told : ∀ picks script, k = .proof picks script →
      ∀ cs t, Smt.text cs = some t → hash t = script → Unsat cs) : Proof q.us q.breaks := by
  unfold Kept.recall at h
  split at h
  · rename_i picks script
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i hs; exact ⟨_, .inr (told picks script rfl _ t ht (eq_of_beq hs))⟩
    · cases h
  · obtain ⟨e, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨h, _, h'⟩ := Option.map_eq_some_iff.1 h
    cases h'
  · cases h

end Tazuna.Keep
