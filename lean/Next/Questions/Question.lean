import Next.Questions.Fact
import Next.Ask.Exists
import Next.Ask.Question

/-! A question: what is not known, what is given of it, and what should follow. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning Tazuna.Ask

/-- What is given, in one graph, with the part that each of it is. -/
structure Stated (us : Unknowns) (premises : List (Given us.tys)) where
  work : Smt.Work
  /-- what is known of the types -/
  known : List Nat
  known_lt : ∀ i, i ∈ known → i < work.graph.size
  known_holds : ∀ I ρ, Smt.Holds I ρ us.facts → ∀ i, i ∈ known → (work.graph.worth I i ρ).toBool = true
  parts : List Nat
  parts_lt : ∀ i, i ∈ parts → i < work.graph.size
  parts_eval : ∀ I ρ, (parts.map fun i => work.graph.worth I i ρ) =
    Smt.evalEL I ρ (premises.map fun p => us.formula p.says)

namespace Stated

variable {us : Unknowns} {premises : List (Given us.tys)}

/-- For all the questions that go on from it. -/
def settled (s : Stated us premises) : Stated us premises where
  work := s.work.settled
  known := s.known
  known_lt i hi := s.work.graph.ext_settled.size (s.known_lt i hi)
  known_holds I ρ h i hi := by
    show (s.work.graph.settled.worth I i ρ).toBool = true
    rw [s.work.graph.ext_settled.worth (s.known_lt i hi)]; exact s.known_holds I ρ h i hi
  parts := s.parts
  parts_lt i hi := s.work.graph.ext_settled.size (s.parts_lt i hi)
  parts_eval I ρ := (List.map_congr_left fun i hi =>
    congrFun (s.work.graph.ext_settled.worth (s.parts_lt i hi)) ρ).trans (s.parts_eval I ρ)

def start (premises : List (Given us.tys)) : Stated us premises :=
  let j := Smt.join (premises.map fun p => us.formula p.says)
  let k := (⟨j.graph, .of j.graph⟩ : Smt.Work).with_ [us.facts]
  { work := k.work
    known := k.parts
    known_lt := k.lt
    known_holds := fun I ρ h i hi => by
      have := List.mem_map_of_mem (f := fun i => k.work.graph.worth I i ρ) hi
      rw [k.eval I ρ] at this
      exact congrArg Smt.SVal.toBool (List.mem_singleton.1 this) |>.trans h
    parts := j.roots
    parts_lt := fun i hi => k.ext.size (j.lt i hi)
    parts_eval := fun I ρ => (List.map_congr_left fun i hi => congrFun (k.ext.worth (j.lt i hi)) ρ).trans (j.eval I ρ) }

/-- More of the same, where there are more unknowns: it goes on from the graph that is there. `front` says what is
known of the types of the new ones. -/
def over (s : Stated us premises) {us' : Unknowns} {r : Ren us.tys us'.tys} (follows : Follows r us.shapes us'.shapes)
    (front : List Smt.Exp) (facts : ∀ I ρ, Smt.Holds I ρ us'.facts → Smt.Holds I ρ us.facts ∧ Smt.All front I ρ)
    (own : List (Given us'.tys)) : Stated us' (own ++ premises.map (·.ren r)) :=
  let k := s.work.with_ front
  let o := k.work.with_ (own.map fun p => us'.formula p.says)
  { work := o.work
    known := k.parts ++ s.known
    known_lt := fun i hi => o.ext.size <| (List.mem_append.1 hi).elim (k.lt i) fun hi => k.ext.size (s.known_lt i hi)
    known_holds := fun I ρ h i hi => by
      rcases List.mem_append.1 hi with hi | hi
      · rw [o.ext.worth (k.lt i hi)]
        have := List.mem_map_of_mem (f := fun i => k.work.graph.worth I i ρ) hi
        rw [k.eval I ρ] at this
        obtain ⟨f, hf, he⟩ := List.mem_map.1 this
        exact he ▸ (facts I ρ h).2 f hf
      · rw [o.ext.worth (k.ext.size (s.known_lt i hi)), k.ext.worth (s.known_lt i hi)]
        exact s.known_holds I ρ (facts I ρ h).1 i hi
    parts := o.parts ++ s.parts
    parts_lt := fun i hi => (List.mem_append.1 hi).elim (o.lt i) fun hi => o.ext.size (k.ext.size (s.parts_lt i hi))
    parts_eval := fun I ρ => by
      rw [List.map_append, o.eval I ρ, List.map_append, Smt.evalEL, Smt.evalEL, List.map_append]
      congr 1
      rw [List.map_congr_left (g := fun i => s.work.graph.worth I i ρ) fun i hi => by
        rw [o.ext.worth (k.ext.size (s.parts_lt i hi)), k.ext.worth (s.parts_lt i hi)], s.parts_eval I ρ, Smt.evalEL]
      simp only [List.map_map]
      exact List.map_congr_left fun p _ => congrArg (Smt.evalE I ρ) (formula_ren follows p.says).symm }

private theorem same_place {α β γ : Type} {f : α → γ} {g : β → γ} : ∀ {xs : List α} {ys : List β},
    ys.map g = xs.map f → ∀ x y, (x, y) ∈ xs.zip ys → g y = f x
  | [], _, _, _, _, h => nomatch h
  | _ :: _, [], _, _, _, h => nomatch h
  | x :: xs, y :: ys, he, _, _, h => by
      have he := List.cons.inj he
      rcases List.mem_cons.1 h with h | h
      · cases h; exact he.1
      · exact same_place he.2 _ _ h

/-- All of it is said. -/
def all (s : Stated us premises) {wanted : List (Given us.tys)} (sub : ∀ p, p ∈ premises → p ∈ wanted) :
    Smt.Said (Smt.All (us.facts :: (wanted.map (·.says)).map us.formula)) where
  work := s.work
  said := s.known ++ s.parts
  lt i hi := (List.mem_append.1 hi).elim (s.known_lt i) (s.parts_lt i)
  holds I ρ all i hi := (List.mem_append.1 hi).elim (s.known_holds I ρ (all _ (List.mem_cons_self ..)) i) fun hi => by
    have := List.mem_map_of_mem (f := fun i => s.work.graph.worth I i ρ) hi
    rw [s.parts_eval I ρ] at this
    obtain ⟨_, hf, he⟩ := List.mem_map.1 this
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
    exact he ▸ all _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_map_of_mem (sub p hp))))

/-- Only what is wanted of it is said. The graph is the same. -/
def only (s : Stated us premises) (keep : Given us.tys → Bool) {wanted : List (Given us.tys)}
    (sub : ∀ p, p ∈ premises → keep p = true → p ∈ wanted) :
    Smt.Said (Smt.All (us.facts :: (wanted.map (·.says)).map us.formula)) where
  work := s.work
  said := s.known ++ (premises.zip s.parts).filterMap fun (p, i) => if keep p then some i else none
  lt i hi := (List.mem_append.1 hi).elim (s.known_lt i) fun hi => by
    obtain ⟨⟨p, j⟩, hj, h⟩ := List.mem_filterMap.1 hi
    dsimp only at h
    split at h <;> cases h
    exact s.parts_lt _ (List.of_mem_zip hj).2
  holds I ρ all i hi := (List.mem_append.1 hi).elim (s.known_holds I ρ (all _ (List.mem_cons_self ..)) i) fun hi => by
    obtain ⟨⟨p, j⟩, hj, h⟩ := List.mem_filterMap.1 hi
    dsimp only at h
    split at h <;> cases h
    rename_i hk
    have := s.parts_eval I ρ
    rw [Smt.evalEL, List.map_map] at this
    rw [same_place this _ _ hj]
    exact all _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_map_of_mem (sub p (List.of_mem_zip hj).1 hk))))

end Stated

/-- What is given, as it is said: of all that a graph has, some. Questions without some rules share the graph of the
one with them. -/
structure Written (us : Unknowns) (premises : List (Given us.tys)) where
  whole : Thunk (List (Given us.tys))
  stated : Thunk (Stated us whole.get)
  /-- none where all of it is said, for then nobody has to look at each -/
  keep : Option (Given us.tys → Bool) := none
  sub : ∀ p, p ∈ whole.get → keep.all (· p) = true → p ∈ premises

namespace Written

variable {us : Unknowns} {premises : List (Given us.tys)}

def get : Written us premises → Smt.Said (Smt.All (us.facts :: (premises.map (·.says)).map us.formula))
  | { stated, keep := none, sub, .. } => stated.get.all fun p hp => sub p hp rfl
  | { stated, keep := some keep, sub, .. } => stated.get.only keep fun p hp h => sub p hp h

private def start {us : Unknowns} (premises : Thunk (List (Given us.tys))) : Stated us premises.get := (Stated.start _).settled

/-- What is given is a thunk, so that it is not made before it is needed. -/
def of (premises : Thunk (List (Given us.tys))) : Written us premises.get :=
  { whole := premises, stated := ⟨fun _ => start premises⟩, sub := fun _ h _ => h }

def without (w : Written us premises) (leftOut : Given us.tys → Bool) : Written us (premises.filter fun p => !leftOut p) :=
  { w with
    keep := some fun p => w.keep.all (· p) && !leftOut p
    sub := fun p hp h => List.mem_filter.2 (by
      simp only [Option.all, Bool.and_eq_true] at h; exact ⟨w.sub p hp h.1, h.2⟩) }

end Written

/-- What is not known, and what is given of it. The questions about one move share theirs. -/
structure Setup where
  us : Unknowns
  given : Thunk (List (Given us.tys))
  written : Written us given.get := Written.of _
  /-- all but what is aside, where something is: a proof is looked for in this first -/
  less : Option (Written us given.get) := none

namespace Setup

abbrev premises (b : Setup) : List (Given b.us.tys) := b.given.get

/-- Without what these rules say. -/
def without (b : Setup) (leftOut : RuleOf → Bool) : Setup :=
  { us := b.us
    given := .mk fun _ => b.premises.filter fun p => !p.rule.any leftOut
    written := b.written.without _
    less := b.less.map (·.without _) }

end Setup

/-- What happens to a service. -/
inductive Happens {ts : Topics} (s : Service ts) where
  | command (c : Fin s.commands.length)
  | arrival (h : Fin s.hears.length)
  | timer (t : Fin s.timers.length)
  | says (p : Party ts)
  | clock

/-- What a question is about, with all that a state which answers it is played by. -/
inductive Cause where
  | step {ts : Topics} (s : Service ts) (others : List (Party ts)) (what : Happens s)
  /-- this deadline of a company outside is due -/
  | due {ts : Topics} (p : Party ts) (d : Deadline ts)

def Cause.text : Cause → String
  | .step s _ (.command c) => s.commands[c].name
  | .step s _ (.arrival h) => s.hears[h].name
  | .step s _ (.timer t) => s.timers[t].name
  | .step _ _ (.says p) => s!"{p.name} says"
  | .step _ _ .clock => "clock"
  | .due p _ => s!"{p.name} answers"

structure Question where
  cause : Cause
  /-- which answer of the input, where it has more than one -/
  branch : Option Nat := none
  /-- what has to hold after it -/
  rule : RuleOf
  setup : Setup
  /-- what should follow, made each time it is asked for: kept, it would be most of what a run holds -/
  later : Unit → Term setup.us.tys .bool
  /-- of what is given, that which may well be enough: it is looked at before the rest is made -/
  first : Thunk (List (Given setup.us.tys)) := .mk fun _ => []
  isGiven : ∀ p, p ∈ first.get → p ∈ setup.premises := by exact fun _ h => nomatch h

namespace Question

def move (q : Question) : String := q.cause.text ++ q.branch.elim "" (s!", branch {·}")

abbrev us (q : Question) : Unknowns := q.setup.us
abbrev premises (q : Question) : List (Given q.us.tys) := q.setup.premises
abbrev goal (q : Question) : Term q.us.tys .bool := q.later ()

/-- What it is given, whoever says it. -/
def given (q : Question) : List (Term q.us.tys .bool) := q.premises.map (·.says)

/-- The question without what these rules say. -/
def without (q : Question) (leftOut : RuleOf → Bool) : Question :=
  { q with
    setup := q.setup.without leftOut
    first := .mk fun _ => q.first.get.filter fun p => !p.rule.any leftOut
    isGiven := fun p hp => List.mem_filter.2 ⟨q.isGiven p (List.mem_filter.1 hp).1, (List.mem_filter.1 hp).2⟩ }

/-- The goal, made once for all that is done to answer the question, and that it does not hold. -/
structure Denies (q : Question) where
  goal : Term q.us.tys .bool
  isGoal : goal = q.goal
  says : Smt.Exp
  isSaid : says = Smt.Exp.negS (q.us.formula goal)

def denied (q : Question) : q.Denies :=
  let goal := q.goal
  { goal, isGoal := rfl, says := _, isSaid := rfl }

private def with_ (q : Question) (w : Written q.us q.premises) (no : q.Denies) :
    Smt.Said (Smt.All (q.us.question q.given q.goal)) :=
  (w.get.also no.says).of fun _ _ h =>
    ⟨fun f hf => h f (List.mem_append_left _ hf), h _ (by rw [no.isSaid, no.isGoal]; simp [Unknowns.question])⟩

/-- All that is said to the solver: what is given, and that the goal does not hold. -/
def asked (q : Question) (no : q.Denies) : Smt.Said (Smt.All (q.us.question q.given q.goal)) :=
  q.with_ q.setup.written no

/-- The same without what is aside. -/
def askedLess (q : Question) (no : q.Denies) : Option (Smt.Said (Smt.All (q.us.question q.given q.goal))) :=
  q.setup.less.map (q.with_ · no)

/-- That the goal does not hold, and of what is given only what `first` holds. -/
def glance (q : Question) (no : q.Denies) : Smt.Said (Smt.All (q.us.question q.given q.goal)) :=
  ((Smt.Said.start (q.first.get.map fun p => q.us.formula p.says)).also no.says).of fun _ _ h => by
    refine ⟨fun f hf => ?_, h _ (by rw [no.isSaid, no.isGoal]; simp [Unknowns.question])⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hf
    refine h _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem ?_)))
    exact List.mem_map.2 ⟨p, q.isGiven p hp, rfl⟩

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

end Question

end Tazuna.Questions
