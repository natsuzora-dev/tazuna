import Next.Questions.Fact

/-! Whose word a service needs. The questions about it are asked without what the others say, which makes them
smaller. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning

private def place : {ctx : List Ty} → {t : Ty} → Var ctx t → Nat
  | _, _, .here => 0
  | _, _, .there v => place v + 1

mutual

/-- The topics that a term looks up in a past, by their place in the spec. -/
def reads : {ctx : List Ty} → {t : Ty} → Term ctx t → List Nat
  | _, _, .var _ | _, _, .int _ | _, _, .bool _ | _, _, .str _ => []
  | _, _, .bi _ args fs => readsArgs args ++ readsFns fs
  | _, _, .con _ _ args => readsArgs args
  | _, _, .case (name := name) x bs => reads x ++ readsArms (name == "Past") bs
  | _, _, .ite c a b => reads c ++ reads a ++ reads b
  | _, _, .let_ x b => reads x ++ reads b

def readsArgs : {ctx ts : List Ty} → Terms ctx ts → List Nat
  | _, _, .nil => []
  | _, _, .cons x xs => reads x ++ readsArgs xs

def readsArms : {ctx : List Ty} → {cs : Ctors} → {t : Ty} → Bool → Branches ctx cs t → List Nat
  | _, _, _, _, .nil => []
  | _, _, _, past, .cons (fs := fs) b bs => (if past then match b with
      | .var v => [place v]
      | _ => List.range fs.tys.length
    else reads b) ++ readsArms past bs

def readsFns : {ctx : List Ty} → {as : List Arg} → Lams ctx as → List Nat
  | _, _, .nil => []
  | _, _, .cons f fs => reads f ++ readsFns fs

end

variable {ts : Topics}

def readsRules {takes : List Ty} (rules : List (Rule takes)) : List Nat := rules.flatMap fun r => reads r.holds

/-- The topics that a party's word is about: those its promises and its deadlines look at. -/
def wordAbout (p : Party ts) : List Nat :=
  p.sends.flatMap (fun s => readsRules s.promises) ++ p.deadlines.flatMap fun d => d.after.1 :: reads d.done

/-- The topics that the rules of a service look at, and those it hears. -/
def looksAt (s : Service ts) : List Nat :=
  wordAbout s.party ++ readsRules s.always ++ s.hears.map (·.topic.1) ++
  s.ownDeadlines.flatMap fun d => (d.after.toList.map (·.1)) ++ reads d.done

private def speaksOf (p : Party ts) (topics : List Nat) : Bool := p.sends.any fun s => topics.contains s.topic.1

/-- Those topics, and what the word of whoever speaks on them is about, and so on. -/
def spread (parties : List (Party ts)) : Nat → List Nat → List Nat
  | 0, topics => topics
  | n + 1, topics =>
    spread parties n (topics ++ (parties.filter (speaksOf · topics)).flatMap wordAbout).eraseDups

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

end Tazuna.Questions
