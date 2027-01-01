import Tazuna.Meaning.Goes

/-! What the types of a `Spec` cannot rule out and `Check` has to refuse, each with why the meaning
needs it. What `Prove.Spec` says holds without any of this: these keep it from being about less than an author
thinks. -/

namespace Tazuna.Core

mutual

/-- The type has a value that new ids are made of. -/
def Ty.hasFresh : Ty → Bool
  | .atom a => a == .fresh
  | .data _ cs => cs.hasFresh
  | .list a => a.hasFresh
  | .table k v => k.hasFresh || v.hasFresh
  | .bag a => a.hasFresh

def Ctors.hasFresh : Ctors → Bool
  | .nil => false
  | .cons _ fs r => fs.hasFresh || r.hasFresh

def Fields.hasFresh : Fields → Bool
  | .nil => false
  | .cons _ t r => t.hasFresh || r.hasFresh

end

end Tazuna.Core

namespace Tazuna.Meaning

open Tazuna.Core

/-- What within a spec an `Unfit` is about, where it is more than a name. -/
inductive Within where
  | topics
  | parties
  | promises (party topic : String)
  | inputs (service : String)
  | always (service : String)
  | deadlines (party : String)
  | ensures (service command : String)
  | data (service : String)
  | event (service : String)
  | asks (service input : String)
  | message (topic : String)
  deriving DecidableEq, Repr

inductive Unfit where
  /-- A topic is sent on, and no service and no company outside hears it. No step shows that: most often an
  `on_message` was forgotten, and what it had to do is never done. -/
  | nobodyHears (topic : String)
  /-- A topic is heard, received or what a deadline is after, and nobody sends on it. That input never acts, and each
  rule about such a message holds for nothing: most often a `send` was forgotten. -/
  | nobodySends (topic : String)
  /-- Two outputs send on one topic. The others may rest on what is promised of a topic's messages, and
  with two senders a message would have only the promises of the one it came from. -/
  | twoSenders (topic : String)
  /-- A service hears a topic in two inputs. A message has reached a service or it has not, so the second
  input could be left waiting for ever and nobody would call it late. -/
  | heardTwice (service topic : String)
  /-- A service hears a topic that it sends on. What a service does later by itself is a timer. -/
  | hearsItself (service topic : String)
  /-- A `Step` is kept in data, an event, a message or an ask. Ids made of it in a later step would be
  those of the step it came from, so a new id would not be new. -/
  | keepsStep (what : Within)
  /-- What a service starts with breaks a rule: then it is not right alone, and no question of a step has
  to be asked to see it. -/
  | startBreaks (service : String) (what : Target)
  /-- One name for two things that a verdict names: nobody could tell which of them was proved. -/
  | sameName (what : Within) (name : String)
  /-- Two constructors that differ in capital letters only. What can happen is named by them, and each such name is a
  file, which some disks could not tell apart. -/
  | alikeName (what : Within) (one other : String)
  deriving DecidableEq, Repr

private def twice : List String → List String
  | [] => []
  | x :: xs => if xs.contains x then x :: twice xs else twice xs

variable {ts : Topics}

private def topicsTwice (ts : Topics) (on : List ts.One) : List String :=
  (List.finRange ts.length).filterMap fun t => if on.count t > 1 then some (ts.get t).name else none

private def sameNames (what : Within) (names : List String) : List Unfit := (twice names).map (.sameName what)

private def alikeNames (what : Within) : Ty → List Unfit
  | .data _ cs =>
    let rec go : List String → List Unfit
      | [] => []
      | n :: ns => ((ns.filter (·.toLower == n.toLower)).map (.alikeName what n)) ++ go ns
    go cs.names
  | _ => []

private def unfitParty (p : Party ts) : List Unfit :=
  p.sends.flatMap fun (s : Sends ts) =>
    let topic := (ts.get s.topic).name
    sameNames (.promises p.name topic) (s.promises.map (·.name))

def unfitService (s : Service ts) : List Unfit :=
  (s.hears.filter fun h => s.outputs.any (·.topic == h.topic)).map (fun h => .hearsItself s.name (ts.get h.topic).name) ++
  (topicsTwice ts (s.hears.map (·.topic))).map (.heardTwice s.name) ++
  ((s.data, .data s.name) :: (s.event, .event s.name) ::
      s.commands.flatMap (fun c => [(c.caller, .asks s.name c.name), (c.payload, .asks s.name c.name)])
    |>.filter (·.1.hasFresh)).map (fun x => .keepsStep x.2) ++
  (brokenNow s (start s 0)).map (.startBreaks s.name) ++
  sameNames (.inputs s.name) (s.commands.map (·.name) ++ s.queries.map (·.name) ++ s.hears.map (·.name) ++
    s.timers.map (·.name)) ++
  sameNames (.always s.name) (s.always.map (·.name)) ++
  sameNames (.deadlines s.name) (s.deadlines.map (·.name) ++ s.ownDeadlines.map (·.name)) ++
  s.commands.flatMap (fun c => sameNames (.ensures s.name c.name) (c.ensures.map (·.name))) ++
  alikeNames (.event s.name) s.event ++ s.commands.flatMap fun c => alikeNames (.asks s.name c.name) c.refusal

/-- All that is wrong with a spec before any question is asked. -/
def unfit (spec : Spec) : List Unfit :=
  let parties := spec.parties
  let sent := parties.flatMap fun p => p.sends.map (·.topic)
  let heard := spec.services.flatMap (·.hears.map (·.topic)) ++ spec.externals.flatMap (·.receives)
  let owed := parties.flatMap (·.deadlines.map (·.after)) ++ spec.services.flatMap (·.ownDeadlines.filterMap (·.after))
  ((List.finRange spec.topics.length).filter fun t => sent.contains t && !heard.contains t).map
    (fun t => .nobodyHears (spec.topics.get t).name) ++
  ((List.finRange spec.topics.length).filter fun t => (heard ++ owed).contains t && !sent.contains t).map
    (fun t => .nobodySends (spec.topics.get t).name) ++
  (topicsTwice spec.topics sent).map .twoSenders ++
  (spec.topics.filter (·.message.hasFresh)).map (fun t => .keepsStep (.message t.name)) ++
  sameNames .topics (spec.topics.map (·.name)) ++ spec.topics.flatMap (fun t => alikeNames (.message t.name) t.message) ++ sameNames .parties (parties.map (·.name)) ++
  parties.flatMap unfitParty ++ spec.externals.flatMap (fun x =>
    sameNames (.deadlines x.name) (x.deadlines.map (·.name))) ++
  spec.services.flatMap unfitService

end Tazuna.Meaning
