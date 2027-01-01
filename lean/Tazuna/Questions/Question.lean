import Tazuna.Questions.Fact
import Tazuna.Questions.Run
import Tazuna.Ask.Exists
import Tazuna.Ask.Question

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

/-- The rules that say something of this, and maybe others. -/
def RulesOf {ctx : List Ty} (premises : List (Given ctx)) : Type :=
  { rs : List RuleOf // ∀ p, p ∈ premises → ∀ r, p.rule = some r → r ∈ rs }

def RulesOf.of {ctx : List Ty} (premises : List (Given ctx)) : RulesOf premises :=
  ⟨(premises.filterMap (·.rule)).eraseDups, fun p hp _ hr => List.mem_eraseDups.2 (List.mem_filterMap.2 ⟨p, hp, hr⟩)⟩

/-- What is given, as it is said: of all that a graph has, some. Questions without some rules share the graph of the
one with them. -/
structure Written (us : Unknowns) (premises : List (Given us.tys)) where
  whole : Unit → List (Given us.tys)
  stated : Thunk (Stated us (whole ()))
  /-- none where all of it is said, for then nobody has to look at each -/
  keep : Option (Given us.tys → Bool) := none
  sub : ∀ p, p ∈ whole () → keep.all (· p) = true → p ∈ premises
  /-- something of it is aside: a proof is looked for without that first -/
  hasAside : Thunk Bool := .mk fun _ => (whole ()).any (·.aside)
  rules : Thunk (RulesOf premises) := .mk fun _ => .of _

namespace Written

variable {us : Unknowns} {premises : List (Given us.tys)}

def get : Written us premises → Smt.Said (Smt.All (us.facts :: (premises.map (·.says)).map us.formula))
  | { stated, keep := none, sub, .. } => stated.get.all fun p hp => sub p hp rfl
  | { stated, keep := some keep, sub, .. } => stated.get.only keep fun p hp h => sub p hp h

private def start {us : Unknowns} (premises : Unit → List (Given us.tys)) : Stated us (premises ()) := (Stated.start _).settled

def of (premises : Unit → List (Given us.tys)) : Written us (premises ()) :=
  { whole := premises, stated := ⟨fun _ => start premises⟩, sub := fun _ h _ => h }

/-- The same where what is given is written in another way. -/
def as {others : List (Given us.tys)} (h : premises = others) (w : Written us premises) : Written us others := h ▸ w

/-- Of this only what is wanted. -/
def only (w : Written us premises) (wanted : Given us.tys → Bool) : Written us premises :=
  { w with
    keep := some fun p => w.keep.all (· p) && wanted p
    sub := fun p hp h => w.sub p hp (by simp only [Option.all, Bool.and_eq_true] at h; exact h.1) }

/-- Without what these rules say. -/
def without (w : Written us premises) (leftOut : RuleOf → Bool) :
    Written us (premises.filter fun p => !p.rule.any leftOut) :=
  { whole := w.whole, stated := w.stated
    keep := some fun p => w.keep.all (· p) && !p.rule.any leftOut
    sub := fun p hp h => List.mem_filter.2 (by
      simp only [Option.all, Bool.and_eq_true] at h; exact ⟨w.sub p hp h.1, h.2⟩)
    hasAside := w.hasAside
    rules := .mk fun _ => ⟨w.rules.get.1.filter (!leftOut ·), fun p hp r hr => by
      obtain ⟨hp, h⟩ := List.mem_filter.1 hp
      rw [hr] at h; exact List.mem_filter.2 ⟨w.rules.get.2 p hp r hr, h⟩⟩ }

end Written

/-- What is not known, and what is given of it. The questions about one move share theirs. -/
structure Setup where
  us : Unknowns
  /-- made each time: only a state is run on them -/
  given : Unit → List (Given us.tys)
  written : Written us (given ()) := Written.of _

namespace Setup

abbrev premises (b : Setup) : List (Given b.us.tys) := b.given ()

/-- Without what these rules say. -/
def without (b : Setup) (leftOut : RuleOf → Bool) : Setup :=
  { us := b.us
    given := fun _ => b.premises.filter fun p => !p.rule.any leftOut
    written := b.written.without leftOut }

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

/-- Each of these is so in every reading of a state where this does not hold. -/
def Denies (us : Unknowns) (holds : Env Run us.tys → Bool) (fs : List Smt.Exp) : Prop :=
  ∀ (I : Smt.Interp) (ρ : Smt.Asn) (e : Env Run us.tys), EnvHas e → EnvRel I ⟨0, ρ⟩ e us.shapes → holds e = false →
    ∀ f, f ∈ fs → Smt.Holds I ρ f

/-- What should follow: whether it holds in a state, and what has to be so in every reading of a state where it does
not, the last first. Both are made each time they are asked for: kept, they would be most of what a run holds. -/
structure Claim (us : Unknowns) where
  holds : Env Run us.tys → Bool
  denied : Unit → { fs // Denies us holds fs }

theorem holds_neg {ctx : List Ty} {I : Smt.Interp} {ρ : Smt.Asn} {e : Env Run ctx} {s : Env Shape ctx} (he : EnvHas e)
    (hs : EnvRel I ⟨0, ρ⟩ e s) {x : Term ctx .bool} (h : (run x e).toBool = false) :
    Smt.Holds I ρ (.negS (ask x 0 s).toExp) := by
  have := mt (holds_ask he hs x).1 fun g => by rw [g] at h; cases h
  unfold Smt.Holds at this ⊢; rw [Smt.evalE_negS]; simpa using this

/-- What is known at some place on the way: the shapes there, and what is so in every run that comes to it, the last
first. None where no value leads to it. -/
abbrev Seen (α : Type) : Type := Option (α × List Smt.Exp)

/-- For each state from which a run comes here, the shapes stand for the values, and the way was gone. -/
def Stands (us : Unknowns) {ctx : List Ty} (values : Env Run us.tys → Option (Env Run ctx)) (shapes : Seen (Env Shape ctx)) :
    Prop := ∀ (I : Smt.Interp) (ρ : Smt.Asn) (e : Env Run us.tys) (e' : Env Run ctx), EnvHas e → EnvRel I ⟨0, ρ⟩ e us.shapes →
  values e = some e' → ∃ s way, shapes = some (s, way) ∧ EnvHas e' ∧ EnvRel I ⟨0, ρ⟩ e' s ∧ ∀ f, f ∈ way → Smt.Holds I ρ f

/-- Some values that were made from the unknowns, and what is known where they were. What is asked of the same ones shares
them. -/
structure Place (us : Unknowns) (ctx : List Ty) where
  /-- none for a state from which a run comes to another place -/
  values : Env Run us.tys → Option (Env Run ctx)
  shapes : Seen (Env Shape ctx)
  stands : Stands us values shapes

namespace Place

variable {us : Unknowns} {ctx : List Ty}

def start (us : Unknowns) : Place us us.tys :=
  { values := some, shapes := some (us.shapes, []), stands := fun _ _ _ _ he hs hv => by
      cases hv; exact ⟨_, _, rfl, he, hs, nofun⟩ }

/-- These have names in front. -/
def give (p : Place us ctx) {ts : List Ty} (xs : Terms ctx ts) : Place us (ts ++ ctx) :=
  { values := fun e => (p.values e).map fun e => Env.append (evalArgs (V := Run) xs () e) e
    shapes := p.shapes.map fun (s, way) => (Env.append (evalArgs (V := Shape) xs (0 : Nat) s) s, way)
    stands := fun I ρ e e' he hs hv => by
      obtain ⟨e1, h1, rfl⟩ := Option.map_eq_some_iff.1 hv
      obtain ⟨s, way, hl, has, rel, hw⟩ := p.stands I ρ e e1 he hs h1
      rw [hl]
      exact ⟨_, way, rfl, (args_has xs has).append has, (args_sound xs has rel).append rel, hw⟩ }

/-- That this is so there. Where there is no place, nothing is claimed. -/
def claim (at_ : Unit → Option ((ctx : List Ty) × Place us ctx × Term ctx .bool)) : Claim us where
  holds e := match at_ () with
    | none => true
    | some ⟨_, p, x⟩ => (p.values e).all fun e => (run x e).toBool
  denied _ := match at_ () with
    | none => ⟨[], fun _ _ _ _ _ h => nomatch h⟩
    | some ⟨_, p, x⟩ =>
      ⟨p.shapes.elim [.bool false] fun (s, way) => .negS (ask x 0 s).toExp :: way, by
        intro I ρ e he hs h
        obtain ⟨e', h1, h2⟩ := (Option.all_eq_false ..).1 h
        obtain ⟨s, way, hl, has, rel, hw⟩ := p.stands I ρ e e' he hs h1
        rw [hl]
        intro f hf
        rcases List.mem_cons.1 hf with rfl | hf
        · exact holds_neg has rel (by simpa using h2)
        · exact hw f hf⟩

end Place

/-- That this term is true. -/
def Claim.of {us : Unknowns} (says : Unit → Term us.tys .bool) : Claim us :=
  Place.claim fun _ => some ⟨_, .start us, says ()⟩

theorem Claim.of_holds {us : Unknowns} {says : Unit → Term us.tys .bool} {e : Env Run us.tys}
    (h : (Claim.of says).holds e = true) : (says ()).Is e := h

/-- What a proof of a question needed: most often it is enough with less given too. -/
structure Lead where
  /-- it did without what is aside -/
  less : Bool
  picks : List Smt.Pick

structure Question where
  cause : Cause
  /-- which answer of the input, where it has more than one -/
  branch : Option Nat := none
  /-- what has to hold after it -/
  rule : RuleOf
  setup : Setup
  claim : Claim setup.us

namespace Question

def move (q : Question) : String := q.cause.text ++ q.branch.elim "" (s!", branch {·}")

abbrev us (q : Question) : Unknowns := q.setup.us
abbrev premises (q : Question) : List (Given q.us.tys) := q.setup.premises

/-- Whether all that it is given is so in this state, and what should follow is not. -/
def breaks (q : Question) (e : Env Run q.us.tys) : Bool := !q.claim.holds e && q.premises.all fun p => (p.runs e).1

theorem breaks_iff {q : Question} {e : Env Run q.us.tys} :
    q.breaks e = true ↔ q.claim.holds e = false ∧ ∀ p, p ∈ q.premises → (run p.says e).toBool = true := by
  simp only [breaks, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  exact and_congr_right fun _ => forall_congr' fun p => forall_congr' fun _ => by rw [(p.runs e).2]

/-- The question without what these rules say. -/
def without (q : Question) (leftOut : RuleOf → Bool) : Question := { q with setup := q.setup.without leftOut }

/-- What denies the goal, made once for all that is done to answer the question. -/
abbrev Denied (q : Question) : Type := { fs // Denies q.us q.claim.holds fs }

private def also {T : Smt.Interp → Smt.Asn → Prop} (s : Smt.Said T) : (fs : List Smt.Exp) →
    Smt.Said fun I ρ => T I ρ ∧ Smt.All fs I ρ
  | [] => s.of fun _ _ h => h.1
  | f :: fs => ((also s fs).also f).of fun _ _ h =>
      ⟨⟨h.1, fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩, h.2 f (List.mem_cons_self ..)⟩

private def with_ (q : Question) (w : Written q.us q.premises) (no : q.Denied) : Smt.Said (q.us.question q.breaks) :=
  (also w.get no.1).of fun I ρ ⟨e, he, hs, hb⟩ =>
    ⟨fun f hf => (List.mem_cons.1 hf).elim (fun h => h ▸ by unfold Smt.Holds; rw [(unknowns_true hs).here]; rfl) fun hf => by
      obtain ⟨p, hm, rfl⟩ := List.mem_map.1 hf
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      exact (formula_iff he hs p.says).2 ((is_iff he).1 ((breaks_iff.1 hb).2 p hp)), no.2 I ρ e he hs (breaks_iff.1 hb).1⟩

/-- One way to try a question. -/
structure Way (q : Question) where
  /-- without what is aside -/
  less : Bool := false
  /-- what a proof with more given picked -/
  lead : Option (List Smt.Pick) := none

/-- All that is said to the solver: what is given, and that the goal does not hold; and what the lead picked. -/
def Way.said {q : Question} (w : Way q) (no : q.Denied) : Smt.Said (q.us.question q.breaks) :=
  (w.lead.elim [] id).foldl Smt.Said.pick (q.with_ (if w.less then q.setup.written.only (!·.aside) else q.setup.written) no)

/-- The ways to try it, the last with all that it is given. A proof that needed what is aside needs it with less given. -/
def ways (q : Question) : Option Lead → List (Way q) × Way q
  | none => (if q.setup.written.hasAside.get then [{ less := true }] else [], {})
  | some { less := true, picks } => ([{ less := true, lead := picks }], {})
  | some { less := false, picks } => ([], { lead := picks })

/-- **The question is true**: on every state, of values of the unknowns' types, on which all that is given
runs to true, what should follow holds. -/
def True (q : Question) : Prop :=
  ∀ e : Env Run q.us.tys, EnvHas e → (∀ p, p ∈ q.premises → run p.says e = .b true) → q.claim.holds e = true

theorem true_iff {q : Question} : q.True ↔ ∀ e : Env Run q.us.tys, EnvHas e → q.breaks e = false := by
  refine forall_congr' fun e => forall_congr' fun he => ?_
  rw [← Bool.not_eq_true, breaks_iff, not_and, ← Bool.not_eq_true]
  refine ⟨fun h g hp => g (h fun p hm => (is_iff he).1 (hp p hm)), fun h hp => Classical.byContradiction fun g =>
    h g fun p hm => (is_iff he).2 (hp p hm)⟩

/-- It is true where of what is given only that is taken which these rules say, or none. -/
def TrueOf (kept : RuleOf → Prop) (q : Question) : Prop :=
  ∀ e : Env Run q.us.tys, EnvHas e → (∀ p, p ∈ q.premises → p.of kept → run p.says e = .b true) → q.claim.holds e = true

end Question

end Tazuna.Questions
