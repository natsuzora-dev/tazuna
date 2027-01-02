import Tazuna.Prove.Rounds
import Tazuna.Questions.Question

/-! **The answer to a question**, as a function of what the solver says.

Once a proof is found, the solver is asked which rules it used, and the script that is settled says only these. So what
it says of them is not believed, and a proof rests on no other rule. The search itself is not asked with the rules by
name: where sums are told of, each answer then takes many times as long. -/

namespace Tazuna.Prove

open Tazuna.Core Tazuna.Meaning Tazuna.Questions Tazuna.Smt

def keeps (left : List RuleOf) : Label → Bool
  | .rule r => !left.contains r
  | .aside => true

abbrev NoProofOf (q : Question) (left : List RuleOf) : Type := NoProof q.us (q.breaks (keeps left))

inductive Outcome (q : Question) (left : List RuleOf) where
  | proved (uses : List Label) (picks : List Pick)
  | noProof (how : NoProofOf q left)

abbrev SaidOf (q : Question) : Type := Said fun K => q.us.question (q.breaks K)

def saidWithout (q : Question) (left : List RuleOf) : SaidOf q := q.said.without (!keeps left ·)

variable {q : Question} {left : List RuleOf}

def glance? (said : SaidOf q) : Option (Outcome q left) :=
  said.clash.map (.proved · [])

variable (limits : Limits)

@[irreducible] def settle (said : SaidOf q) (uses : List Label) (picks : List Pick) : Talk (Outcome q left) :=
  match h : text (said.only uses).script with
  | none => return .noProof (.gaveUp .unread)
  | some t => .settle _ t h fun
    | some .unsat => return .proved uses picks
    | v => return .noProof (.gaveUp (.of limits v))

/-- The labels that the solver says its proof used, or all of them where it does not say. -/
def usesOf {L : Type} [BEq L] {C : (L → Bool) → Interp → Asn → Prop} (s : Search C) : Talk (List L) := do
  let labels := s.said.labels
  let (lines, _) := (s.told.sayAgain s.work s.said.said.reverse labels).flush
  let names := " ".intercalate ((List.range labels.length).map (s!"a{·}"))
  let some .unsat := verdict? (← .ask s!"{lines}(check-sat-assuming ({names}))\n" .done) | return labels
  let some uses := names? 'a' (← .ask "(get-unsat-assumptions)\n" .done) | return labels
  let some uses := uses.mapM (labels[·]?) | return labels
  return uses

def look (said : SaidOf q) : Talk (Outcome q left × Cost) := do
  let _ ← .ask (header limits) .done
  let (s, how) ← rounds limits q.us (q.breaks (keeps left)) limits.rounds (Search.start said)
  match how with
  | some how => return (.noProof how, s.cost)
  | none => return (← settle limits s.said (← usesOf s) s.picks.toList, s.cost)

def prove (said : SaidOf q) : Talk (Outcome q left × Cost) := do
  if said.labels.contains .aside then
    let found ← look limits (said.without (· == .aside))
    unless found.1 matches .noProof (.gaveUp _) do return found
  look limits said

end Tazuna.Prove
