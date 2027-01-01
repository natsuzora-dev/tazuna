import Tazuna.Core

/-! What the others say that can matter to a service. A search is given this and nothing else of them, so what it
finds does not hang on a part of the spec that has nothing to do with the service. -/

namespace Tazuna.Explore

open Tazuna.Core

variable {ts : Topics}

private def place {ctx : List Ty} {t : Ty} : Var ctx t → Nat
  | .here => 0
  | .there v => place v + 1

mutual

/-- The topics whose messages a term looks up in a past, by their numbers. -/
private def asks (ts : Topics) : {ctx : List Ty} → {t : Ty} → Term ctx t → List Nat
  | _, _, .bi _ args fs => asksAll ts args ++ asksLams ts fs
  | _, _, .con _ _ args => asksAll ts args
  | _, _, .case (name := name) (cs := cs) of arms =>
    asks ts of ++ match arms with
      -- `history` is a field of the past
      | .cons (.var v) _ => if Ty.data name cs == .past ts then [place v] else []
      | arms => asksArms ts arms
  | _, _, .ite c a b => asks ts c ++ asks ts a ++ asks ts b
  | _, _, .let_ e body => asks ts e ++ asks ts body
  | _, _, .var _ | _, _, .int _ | _, _, .bool _ | _, _, .str _ => []

private def asksAll (ts : Topics) : {ctx us : List Ty} → Terms ctx us → List Nat
  | _, _, .nil => []
  | _, _, .cons x xs => asks ts x ++ asksAll ts xs

private def asksArms (ts : Topics) : {ctx : List Ty} → {cs : Ctors} → {t : Ty} → Branches ctx cs t → List Nat
  | _, _, _, .nil => []
  | _, _, _, .cons x xs => asks ts x ++ asksArms ts xs

private def asksLams (ts : Topics) : {ctx : List Ty} → {as : List Arg} → Lams ctx as → List Nat
  | _, _, .nil => []
  | _, _, .cons x xs => asks ts x ++ asksLams ts xs

end

private def ofRules {takes : List Ty} (rs : List (Rule takes)) : List Nat := rs.flatMap (asks ts ·.holds)

/-- The topics that a service hears, sends or asks for. -/
private def own (s : Service ts) : List Nat :=
  s.hears.map (·.topic.1) ++ ofRules (ts := ts) s.always ++
    s.outputs.flatMap (fun o => o.topic.1 :: ofRules (ts := ts) o.promises) ++
    s.deadlines.flatMap (fun d => d.after.1 :: asks ts d.done) ++
    s.ownDeadlines.flatMap fun d => (d.after.map (·.1)).toList ++ asks ts d.done

/-- What a party says and owes that is about these topics. -/
private def about (topics : List Nat) (p : Party ts) : Party ts :=
  { p with sends := p.sends.filter fun x => topics.contains x.topic.1
           deadlines := p.deadlines.filter fun d => topics.contains d.after.1 }

/-- With those on which a promise of a message about one of these rests, and those in which a deadline after one is met. -/
private def withReasons (others : List (Party ts)) (topics : List Nat) : List Nat :=
  (topics ++ others.flatMap fun p =>
    (about topics p).sends.flatMap (fun x => ofRules (ts := ts) x.promises) ++ (about topics p).deadlines.flatMap (asks ts ·.done)).eraseDups

/-- The others, as far as they can matter to the service. -/
def near (s : Service ts) (others : List (Party ts)) : List (Party ts) :=
  let topics := ts.length.repeat (withReasons others) (own s)
  (others.map (about topics)).filter fun p => !(p.sends.isEmpty && p.deadlines.isEmpty)

end Tazuna.Explore
