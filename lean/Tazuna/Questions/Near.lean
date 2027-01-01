import Tazuna.Meaning

/-! **Who is asked about, and among whom**: the parties of a spec as one of them sees the others, and whose word a
service needs. The questions about it are asked without what the rest say, which makes them smaller. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning

/-! ## The parties -/

variable {ts : Topics}

/-- A party of the spec as another sees it. -/
structure Peer (ts : Topics) where
  party : Party ts
  who : Who

/-- What a question is given a word of: these topics, and what these parties say. A question that is true of less is
true, so this may leave out anything. -/
structure Near (ts : Topics) where
  topic : ts.One → Bool := fun _ => true
  party : Who → Bool := fun _ => true

/-- Those around a service, and which one it is itself. -/
structure Around (ts : Topics) where
  me : Who
  others : List (Peer ts)
  near : Near ts := {}

/-- The service among the parties. -/
abbrev withSelf (s : Service ts) (around : Around ts) : List (Peer ts) := ⟨s.party, around.me⟩ :: around.others

def Peer.speaks (p : Peer ts) (t : ts.One) : Bool := p.party.sends.any (·.topic == t)

/-- Who sends on a topic is known where only one party does. `Check` refuses a topic with two. -/
def onlyOne (peers : List (Peer ts)) (t : ts.One) : Bool := (peers.filter (·.speaks t)).length == 1

/-! ## Whose word is needed -/

private def place : {ctx : List Ty} → {t : Ty} → Var ctx t → Nat
  | _, _, .here => 0
  | _, _, .there v => place v + 1

mutual

/-- Which fields of a value of this name a term looks at, by their place. In a past they are the topics. -/
def reads (of : String) : {ctx : List Ty} → {t : Ty} → Term ctx t → List Nat
  | _, _, .var _ | _, _, .int _ | _, _, .bool _ | _, _, .str _ => []
  | _, _, .bi _ args fs => readsArgs of args ++ readsFns of fs
  | _, _, .con _ _ args => readsArgs of args
  | _, _, .case (name := name) x bs => reads of x ++ readsArms of (name == of) bs
  | _, _, .ite c a b => reads of c ++ reads of a ++ reads of b
  | _, _, .let_ x b => reads of x ++ reads of b

def readsArgs (of : String) : {ctx ts : List Ty} → Terms ctx ts → List Nat
  | _, _, .nil => []
  | _, _, .cons x xs => reads of x ++ readsArgs of xs

def readsArms (of : String) : {ctx : List Ty} → {cs : Ctors} → {t : Ty} → Bool → Branches ctx cs t → List Nat
  | _, _, _, _, .nil => []
  | _, _, _, its, .cons (fs := fs) b bs => (if its then match b with
      | .var v => [place v]
      | _ => List.range fs.tys.length
    else reads of b) ++ readsArms of its bs

def readsFns (of : String) : {ctx : List Ty} → {as : List Arg} → Lams ctx as → List Nat
  | _, _, .nil => []
  | _, _, .cons f fs => reads of f ++ readsFns of fs

end

def readsRules {takes : List Ty} (of : String) (rules : List (Rule takes)) : List Nat :=
  rules.flatMap fun r => reads of r.holds

/-- The topics that a party's word is about: those its promises and its deadlines look at. -/
def wordAbout (p : Party ts) : List Nat :=
  p.sends.flatMap (fun s => readsRules "Past" s.promises) ++ p.deadlines.flatMap fun d => d.after.1 :: reads "Past" d.done

/-- The topics that the rules of a service look at, and those it hears. -/
def looksAt (s : Service ts) : List Nat :=
  wordAbout s.party ++ readsRules "Past" s.always ++ s.hears.map (·.topic.1) ++
  s.ownDeadlines.flatMap fun d => (d.after.toList.map (·.1)) ++ reads "Past" d.done

/-- Whether a rule of the service looks at when something was: `at`, the second field of `Timed`. -/
def looksAtTimes (s : Service ts) : Bool :=
  (readsRules "Timed" s.always ++ s.ownDeadlines.flatMap fun d => reads "Timed" d.done).contains 1

private def speaksOf (p : Party ts) (topics : List Nat) : Bool := p.sends.any fun s => topics.contains s.topic.1

/-- Those topics, and what the word of whoever speaks on them is about, and so on. -/
def spread (parties : List (Party ts)) : Nat → List Nat → List Nat
  | 0, topics => topics
  | n + 1, topics =>
    spread parties n (topics ++ (parties.filter (speaksOf · topics)).flatMap wordAbout).eraseDups

/-! ## The parties of a spec -/

/-- The companies outside. -/
def outsidePeers (spec : Spec) : List (Peer spec.topics) :=
  (List.finRange spec.externals.length).map fun (x : Fin _) => ⟨spec.externals[x].toParty, .outside x⟩

/-- Everyone in the spec. -/
def everyone (spec : Spec) : List (Peer spec.topics) :=
  (List.finRange spec.services.length).map (fun (j : Fin _) => ⟨spec.services[j].party, .service j⟩) ++ outsidePeers spec

/-- What a service looks at, and whoever speaks on that. -/
def nearOf (spec : Spec) (i : Fin spec.services.length) : Near spec.topics :=
  let topics := spread spec.parties spec.topics.length (looksAt spec.services[i])
  let near := .service i :: ((everyone spec).filter (speaksOf ·.party topics)).map (·.who)
  { topic := fun t => topics.contains t.1, party := near.contains }

/-- A service, among the others. -/
def around (spec : Spec) (i : Fin spec.services.length) : Around spec.topics where
  me := .service i
  others := ((List.finRange spec.services.length).filter (· != i)).map (fun (j : Fin _) => ⟨spec.services[j].party, .service j⟩) ++
    outsidePeers spec
  near := nearOf spec i

end Tazuna.Questions
