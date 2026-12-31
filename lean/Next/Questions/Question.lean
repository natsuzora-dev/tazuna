import Next.Questions.Fact
import Next.Ask.Exists
import Next.Ask.Question

/-! A question: what is not known, what is given of it, and what should follow. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Ask

/-- What is given, said in one graph, where it is first looked at. -/
abbrev Written (us : Unknowns) (premises : List (Given us.tys)) : Type :=
  Thunk (Smt.Said (Smt.All (us.facts :: (premises.map (·.says)).map us.formula)))

namespace Written

variable {us : Unknowns} {premises : List (Given us.tys)}

def of (us : Unknowns) (premises : List (Given us.tys)) : Written us premises := ⟨fun _ => .start _⟩

/-- More of the same, where there are more unknowns: it goes on from the graph that is there. `front` says what is
known of the types of the new ones. -/
def over (w : Written us premises) {us' : Unknowns} {r : Ren us.tys us'.tys} (follows : Follows r us.shapes us'.shapes)
    (front : List Smt.Exp) (facts : ∀ I ρ, Smt.Holds I ρ us'.facts → Smt.Holds I ρ us.facts ∧ Smt.All front I ρ)
    (own : List (Given us'.tys)) : Written us' (own ++ premises.map (·.ren r)) :=
  ⟨fun _ => ((w.get.alsoAll front).alsoAll (own.map fun p => us'.formula p.says)).of fun I ρ all => by
    have h := facts I ρ (all _ (List.mem_cons_self ..))
    refine ⟨⟨fun f hf => ?_, h.2⟩, fun f hf => all f (List.mem_cons_of_mem _ ?_)⟩
    · rcases List.mem_cons.1 hf with rfl | hf
      · exact h.1
      obtain ⟨_, hx, rfl⟩ := List.mem_map.1 hf
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      rw [← formula_ren follows]
      refine all _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨p.ren r, ?_, rfl⟩, rfl⟩))
      exact List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
      exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨p, List.mem_append_left _ hp, rfl⟩, rfl⟩⟩

end Written

/-- What is not known, and what is given of it. The questions about one move share theirs. -/
structure Basis where
  us : Unknowns
  given : Thunk (List (Given us.tys))
  written : Written us given.get := ⟨fun _ => .start _⟩

namespace Basis

abbrev premises (b : Basis) : List (Given b.us.tys) := b.given.get

/-- Without what these rules say. -/
def without (b : Basis) (leftOut : RuleOf → Bool) : Basis :=
  { us := b.us, given := .mk fun _ => b.premises.filter fun p => !p.rule.any leftOut }

end Basis

/-- What happens, by its name in the spec. -/
inductive Cause where
  | command (name : String)
  | hear (input : String)
  | fire (timer : String)
  | says (party : String)
  /-- what this party sent is due from it -/
  | answers (party : String)
  | clock
  deriving BEq

def Cause.text : Cause → String
  | .command n | .hear n | .fire n => n
  | .says p => s!"{p} says"
  | .answers p => s!"{p} answers"
  | .clock => "clock"

structure Question where
  cause : Cause
  /-- which answer of the input, where it has more than one -/
  branch : Option Nat := none
  /-- what has to hold after it -/
  rule : RuleOf
  basis : Basis
  /-- what should follow, made each time it is asked for: kept, it would be most of what a run holds -/
  later : Unit → Term basis.us.tys .bool

namespace Question

def move (q : Question) : String := q.cause.text ++ q.branch.elim "" (s!", branch {·}")

abbrev us (q : Question) : Unknowns := q.basis.us
abbrev premises (q : Question) : List (Given q.us.tys) := q.basis.premises
abbrev goal (q : Question) : Term q.us.tys .bool := q.later ()

/-- What it is given, whoever says it. -/
def given (q : Question) : List (Term q.us.tys .bool) := q.premises.map (·.says)

/-- The question without what these rules say. -/
def without (q : Question) (leftOut : RuleOf → Bool) : Question := { q with basis := q.basis.without leftOut }

/-- All that is said to the solver: what is given, and that the goal does not hold. -/
def asked (q : Question) : Smt.Said (Smt.All (q.us.question q.given q.goal)) :=
  (q.basis.written.get.also (Smt.Exp.negS (q.us.formula q.goal))).of fun _ _ h =>
    ⟨fun f hf => h f (List.mem_append_left _ hf), h _ (by simp [Unknowns.question])⟩

/-- **The question is true**: on every state, of values of the unknowns' types, on which all that is given
runs to true, so does the goal. -/
def True (q : Question) : Prop :=
  ∀ e : Env Run q.us.tys, EnvHas e → (∀ p, p ∈ q.premises → run p.says e = .b true) → run q.goal e = .b true

theorem true_iff {q : Question} : q.True ↔ ∀ e : Env Run q.us.tys, EnvHas e →
    (∀ p, p ∈ q.given → run p e = .b true) → run q.goal e = .b true := by
  simp [True, given]

/-- It is true where of what is given only that is taken which these rules say, or none. -/
def TrueOf (kept : RuleOf → Prop) (q : Question) : Prop :=
  ∀ e : Env Run q.us.tys, EnvHas e → (∀ p, p ∈ q.premises → p.of kept → run p.says e = .b true) →
    run q.goal e = .b true

/-- **Given less, it says more**: a question that is true without some of what is given is true with it. -/
theorem TrueOf.mono {kept more : RuleOf → Prop} {q : Question} (sub : ∀ r, kept r → more r)
    (h : q.TrueOf kept) : q.TrueOf more := fun e he hp => h e he fun p hm hk => hp p hm fun r hr => sub r (hk r hr)

theorem TrueOf.full {kept : RuleOf → Prop} {q : Question} (h : q.TrueOf kept) : q.True :=
  fun e he hp => h e he fun p hm _ => hp p hm

/-- Asked without some rules, it is true of the others alone. -/
theorem trueOf_without {q : Question} {leftOut : RuleOf → Bool} (h : (q.without leftOut).True) :
    q.TrueOf (leftOut · = false) := fun e he hp => h e he fun p hm => by
  obtain ⟨hm, hs⟩ := List.mem_filter.1 hm
  exact hp p hm fun r hr => by simpa [hr] using hs

/-- And so it is true as it was asked first. -/
theorem true_of_without {q : Question} {leftOut : RuleOf → Bool} (h : (q.without leftOut).True) : q.True :=
  (trueOf_without h).full

end Question

end Tazuna.Questions
