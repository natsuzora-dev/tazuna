import Next.Questions.Goal
import Next.Questions.Question

/-! **Whether a company outside can keep its word.** It has no code, so tazuna looks for a message that it
could send as a deadline is due: one made of what is at hand. One question for each deadline asks whether,
whatever was said before, one of these messages keeps its promises, settles what is owed, and leaves
nothing that was settled unsettled. Where it is true, so is `CanMeet`: see `can_settle`. Where one is open, a state was
found in which none of these messages will do; another may, and then a spec has to make it plainer. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning Tazuna.Ask

variable {ts : Topics} {ctx : List Ty}

/-! ## What is at hand -/

/-- Terms of any types. -/
abbrev Pool (ctx : List Ty) : Type := List ((t : Ty) × Term ctx t)

def Pool.ren {ctx' : List Ty} (p : Pool ctx) (r : Ren ctx ctx') : Pool ctx' := p.map fun ⟨t, x⟩ => ⟨t, x.ren r⟩

def Pool.of (p : Pool ctx) (t : Ty) : List (Term ctx t) :=
  p.filterMap fun ⟨u, x⟩ => if h : u = t then some (h ▸ x) else none

/-- What is asked once the parts of a value have names. -/
abbrev Ask (ctx : List Ty) : Type := {ctx' : List Ty} → Ren ctx ctx' → Pool ctx' → Term ctx' .bool

/-- Whether a value of these fields can be counted up. -/
def counts : Fields → Bool
  | .nil => false
  | .cons _ t r => t == .int || counts r

/-- The same fields, each number one more. -/
def countedUp : (fs : Fields) → Ren fs.tys ctx → Terms ctx fs.tys
  | .nil, _ => .nil
  | .cons _ t r, f => .cons (if h : t = .int then h ▸ Term.add (h ▸ .var (f (t := t) .here)) (.int 1) else .var (f .here))
      (countedUp r fun v => f (.there v))

mutual

/-- Takes a value apart, down to what is no custom type, and gives all its parts; and of what holds numbers
also the same with each of them one more, since messages are often counted. -/
def opened : {ctx : List Ty} → (t : Ty) → Term ctx t → Ask ctx → Term ctx .bool
  | _, .data n cs, x, k =>
      .case x (openedArms cs (fun i _ h xs => ⟨.data n cs, .con i h xs⟩) fun r pool => k r (⟨_, x.ren r⟩ :: pool))
  | _, .atom a, x, k => k (fun v => v) [⟨.atom a, x⟩]
  | _, .list a, x, k => k (fun v => v) [⟨.list a, x⟩]
  | _, .table a b, x, k => k (fun v => v) [⟨.table a b, x⟩]
  | _, .bag a, x, k => k (fun v => v) [⟨.bag a, x⟩]

def openedArms : {ctx : List Ty} → (cs : Ctors) →
    ({ctx' : List Ty} → (i : Nat) → (fs : Fields) → cs.at? i = some fs → Terms ctx' fs.tys → (t : Ty) × Term ctx' t) →
    Ask ctx → Branches ctx cs .bool
  | _, .nil, _, _ => .nil
  | _, .cons _ fs r, mk, k =>
      .cons (openedFields fs Ren.front fun q pool => k (fun v => q (Ren.skip fs.tys v))
          (pool ++ if counts fs then [mk 0 fs rfl (countedUp fs fun v => q (Ren.front v))] else []))
        (openedArms r (fun i fs h xs => mk (i + 1) fs h xs) k)

def openedFields : {ctx : List Ty} → (fs : Fields) → Ren fs.tys ctx → Ask ctx → Term ctx .bool
  | _, .nil, _, k => k (fun v => v) []
  | _, .cons _ t r, f, k =>
      opened t (.var (f (t := t) .here)) fun q pool =>
        openedFields r (fun v => q (f (.there v))) fun q' pool' => k (fun v => q' (q v)) (pool.ren q' ++ pool')

end

private def orElse {α : Type} (a b : List α) : List α := if a.isEmpty then b else a

mutual

/-- Values of a type, made of what is at hand: those of the type itself where there are any, and else one of
each constructor, of such values again. A number may also be one more than one at hand: messages are often
counted. -/
def made (p : Pool ctx) (now : Term ctx .instant) (fresh : Term ctx .fresh) : (t : Ty) → List (Term ctx t)
  | .atom .int => orElse (p.of .int ++ (p.of .int).map (Term.add · (.int 1))) [.int 0]
  | .atom a => orElse (p.of (.atom a)) (match a with
      | .bool => [.bool true, .bool false]
      | .int => [.int 0]
      | .str => [.str str!""]
      | .id => [Term.op (.newId str!"new") (Term.args1 fresh)]
      | .instant => [now]
      | .duration => [Term.op .durationMilliseconds (Term.args1 (.int 0))]
      | .date => [Term.op .dateFromEpochDay (Term.args1 (.int 0))]
      | .fresh => [fresh])
  | .data n cs => orElse (p.of (.data n cs)) ((madeCtors p now fresh cs).map fun ⟨k, _, h, xs⟩ => .con k h xs)
  | .list a => orElse (p.of (.list a)) [Term.op (.listNil a) .nil]
  | .table a b => orElse (p.of (.table a b))
      (if hk : a.simple = true then [Term.op (.tableNew a b hk) .nil] else [])
  | .bag a => orElse (p.of (.bag a)) [Term.op (.bagFromList a) (Term.args1 (Term.op (.listNil a) .nil))]

def madeCtors (p : Pool ctx) (now : Term ctx .instant) (fresh : Term ctx .fresh) :
    (cs : Ctors) → List ((k : Nat) × (fs : Fields) × (_ : cs.at? k = some fs) ×' Terms ctx fs.tys)
  | .nil => []
  | .cons _ fs r => (madeFields p now fresh fs).map (fun xs => ⟨0, fs, rfl, xs⟩) ++
      (madeCtors p now fresh r).map fun ⟨k, fs, h, xs⟩ => ⟨k + 1, fs, h, xs⟩

def madeFields (p : Pool ctx) (now : Term ctx .instant) (fresh : Term ctx .fresh) :
    (fs : Fields) → List (Terms ctx fs.tys)
  | .nil => [.nil]
  | .cons _ t r => (made p now fresh t).flatMap fun x => (madeFields p now fresh r).map (.cons x)

end

/-! ## One message -/

/-- All that was sent, as a rule is given it. -/
def allSent (sent : Term ctx (EntriesTy ts)) : Term ctx (.past ts) := State.pastWhere sent fun _ => .bool true

/-- A message of this party on this topic will do now. -/
def willDo (p : Party ts) (outside : List (Party ts)) (d : Deadline ts)
    (entry : Term ctx (EntryTy (ts.message d.after))) (sent : Term ctx (EntriesTy ts)) (now : Term ctx .instant)
    (t : ts.One) (m : Term ctx (ts.message t)) : Term ctx .bool :=
  let past := allSent sent
  let next := andNow past now [⟨t, true, Term.op (.bagFromList (ts.message t)) (Term.args1 (Term.listOf [m]))⟩]
  Term.all ((p.sends.flatMap fun x => if h : x.topic = t then
      x.promises.map fun r => r.holds.app (Term.args3 (cast (by rw [h]) m) now past) else []) ++
    [d.done.app (Term.args2 (message entry) next)] ++
    outside.flatMap fun q => q.deadlines.flatMap fun d' =>
      eachDue sent d' (Term.imp (Term.same Term.v0 now.wk2)
        (Term.imp (d'.done.app (Term.args2 (message Term.v1) past.wk2))
          (d'.done.app (Term.args2 (message Term.v1) next.wk2)))) ::
      if h : d'.after = t then
        let m : Term ctx (ts.message d'.after) := cast (by rw [h]) m
        [ifSome (d'.due.app (Term.args2 m now)) (Term.imp (notAfter Term.v0 now.wk)
          (d'.done.app (Term.args2 m next)).wk) (.bool true)]
      else [])

/-- One of these holds. -/
def oneOf (ps : List (Term ctx .bool)) : Term ctx .bool := ps.foldr Term.or (.bool false)

/-! ## The questions -/

/-- What is not known as a deadline is due. -/
abbrev owed (ts : Topics) (d : Deadline ts) : Unknowns :=
  [("entry", EntryTy (ts.message d.after)), ("sent", EntriesTy ts), ("now", .instant), ("step", .int), ("fresh", .fresh)]

def owedClock (d : Deadline ts) : Clock (owed ts d).tys := ⟨Term.v2, Term.v3, Term.v4⟩
def owedSent (d : Deadline ts) : Term (owed ts d).tys (EntriesTy ts) := Term.v1
def owedEntry (d : Deadline ts) : Term (owed ts d).tys (EntryTy (ts.message d.after)) := Term.v0

/-- What is known then: it was sent, it is due now and is not settled, and all kept their word so far. -/
def owedGiven (peers : List (Peer ts)) (d : Deadline ts) : List (Given (owed ts d).tys) :=
  inEveryRun ([ Term.anyOf (on (owedSent d) d.after) (Term.same Term.v0 (owedEntry d).wk)
  , ifSome (d.due.app (Term.args2 (message (owedEntry d)) (sentAt (owedEntry d))))
      (Term.same (latest Term.v0 (sentAt (owedEntry d).wk)) (owedClock d).now.wk) (.bool false)
  , Term.not (d.done.app (Term.args2 (message (owedEntry d)) (allSent (owedSent d)))) ] ++
    (List.finRange ts.length).flatMap fun t => noneNew [str!"new"] (owedClock d).fresh (on (owedSent d) t)) ++
  factsShared {} peers (owedSent d) (owedClock d)

/-- For each deadline of the party: there is something that it can say. -/
def wordQuestions (p : Peer ts) (outside : List (Party ts)) (peers : List (Peer ts)) : List Question :=
  p.party.deadlines.map fun d =>
    { cause := .answers p.party.name, rule := ⟨p.who, .deadline d.name⟩, basis := { us := owed ts d, given := .mk fun _ => owedGiven peers d }
      later := fun _ => opened (ts.message d.after) (message (owedEntry d)) fun r pool =>
        oneOf (((p.party.sends.map (·.topic)).eraseDups).flatMap fun t =>
          (made pool ((owedClock d).now.ren r) ((owedClock d).fresh.ren r) (ts.message t)).map
            (willDo p.party outside d ((owedEntry d).ren r) ((owedSent d).ren r) ((owedClock d).now.ren r) t)) }

end Tazuna.Questions
