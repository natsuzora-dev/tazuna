import Tazuna.Questions.Fact
import Tazuna.Questions.Run
import Tazuna.Ask.Exists
import Tazuna.Ask.Question

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning Tazuna.Ask

def GivenTo (us : Unknowns) (premises : List (Given us.tys)) (K : Label → Bool) : Smt.Interp → Smt.Asn → Prop :=
  Smt.All (us.facts :: ((premises.filter (·.label.all K)).map (·.says)).map us.formula)

structure Stated (us : Unknowns) (premises : List (Given us.tys)) where
  work : Smt.Work
  known : List Nat
  known_lt : ∀ i, i ∈ known → i < work.graph.size
  known_holds : ∀ I ρ, Smt.Holds I ρ us.facts → ∀ i, i ∈ known → (work.graph.worth I i ρ).toBool = true
  parts : List Nat
  parts_lt : ∀ i, i ∈ parts → i < work.graph.size
  parts_eval : ∀ I ρ, (parts.map fun i => work.graph.worth I i ρ) =
    Smt.evalEL I ρ (premises.map fun p => us.formula p.says)

namespace Stated

variable {us : Unknowns} {premises : List (Given us.tys)}

def asShared (s : Stated us premises) : Stated us premises where
  work := s.work.asShared
  known := s.known
  known_lt i hi := s.work.graph.ext_asShared.size (s.known_lt i hi)
  known_holds I ρ h i hi := by
    show (s.work.graph.asShared.worth I i ρ).toBool = true
    rw [s.work.graph.ext_asShared.worth (s.known_lt i hi)]; exact s.known_holds I ρ h i hi
  parts := s.parts
  parts_lt i hi := s.work.graph.ext_asShared.size (s.parts_lt i hi)
  parts_eval I ρ := (List.map_congr_left fun i hi =>
    congrFun (s.work.graph.ext_asShared.worth (s.parts_lt i hi)) ρ).trans (s.parts_eval I ρ)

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

/-- It goes on from the graph that is there. `front` says what is known of the types of the new unknowns. -/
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

def said (s : Stated us premises) : Smt.Said (GivenTo us premises) where
  work := s.work
  said := s.known.map (·, none) ++ (premises.zip s.parts).map fun (p, i) => (i, p.label)
  lt x hx := by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx; exact s.known_lt i hi
    · obtain ⟨⟨p, i⟩, hi, rfl⟩ := List.mem_map.1 hx; exact s.parts_lt i (List.of_mem_zip hi).2
  holds K I ρ all x hx hk := by
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact s.known_holds I ρ (all _ (List.mem_cons_self ..)) i hi
    · obtain ⟨⟨p, i⟩, hi, rfl⟩ := List.mem_map.1 hx
      have this := s.parts_eval I ρ
      rw [Smt.evalEL, List.map_map] at this
      rw [same_place this _ _ hi]
      exact all _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_filter.2
        ⟨(List.of_mem_zip hi).1, hk⟩))))

end Stated

structure Setup where
  us : Unknowns
  /-- made each time: only a state is run on them -/
  given : Unit → List (Given us.tys)
  /-- made once for all the questions that are given the same -/
  said : Thunk (Smt.Said (GivenTo us (given ()))) := .mk fun _ => (Stated.start _).asShared.said

inductive Happens {ts : Topics} (s : Service ts) where
  | command (c : Fin s.commands.length)
  | arrival (h : Fin s.hears.length)
  | timer (t : Fin s.timers.length)
  | says (p : Party ts)
  | clock

inductive Cause where
  | step {ts : Topics} (s : Service ts) (others : List (Party ts)) (what : Happens s)
  | due {ts : Topics} (p : Party ts) (d : Deadline ts)

def Cause.text : Cause → String
  | .step s _ (.command c) => s.commands[c].name
  | .step s _ (.arrival h) => s.hears[h].name
  | .step s _ (.timer t) => s.timers[t].name
  | .step _ _ (.says p) => s!"{p.name} says"
  | .step _ _ .clock => "clock"
  | .due p _ => s!"{p.name} answers"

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

/-- The shapes at some place on the way, and what is so in every run that comes to it, the last first. `none` where no
value leads to it. -/
abbrev Seen (α : Type) : Type := Option (α × List Smt.Exp)

def Stands (us : Unknowns) {ctx : List Ty} (values : Env Run us.tys → Option (Env Run ctx)) (shapes : Seen (Env Shape ctx)) :
    Prop := ∀ (I : Smt.Interp) (ρ : Smt.Asn) (e : Env Run us.tys) (e' : Env Run ctx), EnvHas e → EnvRel I ⟨0, ρ⟩ e us.shapes →
  values e = some e' → ∃ s way, shapes = some (s, way) ∧ EnvHas e' ∧ EnvRel I ⟨0, ρ⟩ e' s ∧ ∀ f, f ∈ way → Smt.Holds I ρ f

structure Place (us : Unknowns) (ctx : List Ty) where
  /-- `none` for a state from which a run comes to another place -/
  values : Env Run us.tys → Option (Env Run ctx)
  shapes : Seen (Env Shape ctx)
  stands : Stands us values shapes

namespace Place

variable {us : Unknowns} {ctx : List Ty}

def start (us : Unknowns) : Place us us.tys :=
  { values := some, shapes := some (us.shapes, []), stands := fun _ _ _ _ he hs hv => by
      cases hv; exact ⟨_, _, rfl, he, hs, nofun⟩ }

def give (p : Place us ctx) {ts : List Ty} (xs : Terms ctx ts) : Place us (ts ++ ctx) :=
  { values := fun e => (p.values e).map fun e => Env.append (evalArgs (V := Run) xs () e) e
    shapes := p.shapes.map fun (s, way) => (Env.append (evalArgs (V := Shape) xs (0 : Nat) s) s, way)
    stands := fun I ρ e e' he hs hv => by
      obtain ⟨e1, h1, rfl⟩ := Option.map_eq_some_iff.1 hv
      obtain ⟨s, way, hl, has, rel, hw⟩ := p.stands I ρ e e1 he hs h1
      rw [hl]
      exact ⟨_, way, rfl, (args_has xs has).append has, (args_sound xs has rel).append rel, hw⟩ }

/-- Where there is no place, nothing is claimed. -/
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

def Claim.of {us : Unknowns} (says : Unit → Term us.tys .bool) : Claim us :=
  Place.claim fun _ => some ⟨_, .start us, says ()⟩

theorem Claim.of_holds {us : Unknowns} {says : Unit → Term us.tys .bool} {e : Env Run us.tys}
    (h : (Claim.of says).holds e = true) : (says ()).Is e := h

structure Question where
  cause : Cause
  /-- which answer of the input, where it has more than one -/
  branch : Option Nat := none
  rule : RuleOf
  setup : Setup
  claim : Claim setup.us

namespace Question

def move (q : Question) : String := q.cause.text ++ q.branch.elim "" (s!", branch {·}")

abbrev us (q : Question) : Unknowns := q.setup.us

abbrev premises (q : Question) : List (Given q.us.tys) := q.setup.given ()

def breaks (q : Question) (K : Label → Bool) (e : Env Run q.us.tys) : Bool :=
  !q.claim.holds e && q.premises.all fun p => !p.label.all K || (p.runs e).1

theorem breaks_iff {q : Question} {K : Label → Bool} {e : Env Run q.us.tys} : q.breaks K e = true ↔
    q.claim.holds e = false ∧ ∀ p, p ∈ q.premises → p.label.all K = true → (run p.says e).toBool = true := by
  simp only [breaks, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true, ← Bool.not_eq_true]
  refine and_congr_right fun _ => forall_congr' fun p => forall_congr' fun _ => ?_
  rw [(p.runs e).2]
  cases p.label.all K <;> simp

private def also {T : (Label → Bool) → Smt.Interp → Smt.Asn → Prop} (s : Smt.Said T) : (fs : List Smt.Exp) →
    Smt.Said fun K I ρ => T K I ρ ∧ Smt.All fs I ρ
  | [] => s.of fun _ _ _ h => h.1
  | f :: fs => ((also s fs).also f).of fun _ _ _ h =>
      ⟨⟨h.1, fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩, h.2 f (List.mem_cons_self ..)⟩

def said (q : Question) : Smt.Said fun K => q.us.question (q.breaks K) :=
  let no := q.claim.denied ()
  (also q.setup.said.get no.1).of fun K I ρ ⟨e, he, hs, hb⟩ =>
    ⟨fun f hf => (List.mem_cons.1 hf).elim (fun h => h ▸ by unfold Smt.Holds; rw [(unknowns_true hs).here]; rfl) fun hf => by
      obtain ⟨p, hm, rfl⟩ := List.mem_map.1 hf
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
      obtain ⟨hp, hk⟩ := List.mem_filter.1 hp
      exact (formula_iff he hs p.says).2 ((is_iff he).1 ((breaks_iff.1 hb).2 p hp hk)), no.2 I ρ e he hs (breaks_iff.1 hb).1⟩

/-- **The question is true**: on every state, of values of the unknowns' types, on which all that is given runs to true,
what should follow holds. -/
def True (q : Question) : Prop :=
  ∀ e : Env Run q.us.tys, EnvHas e → (∀ p, p ∈ q.premises → run p.says e = .b true) → q.claim.holds e = true

/-- It is true where of what is given only that is taken which these rules say, or none. -/
def TrueOf (kept : RuleOf → Prop) (q : Question) : Prop :=
  ∀ e : Env Run q.us.tys, EnvHas e → (∀ p, p ∈ q.premises → p.of kept → run p.says e = .b true) → q.claim.holds e = true

theorem true_of_none_breaks {q : Question} {uses : List Label}
    (h : ∀ e : Env Run q.us.tys, EnvHas e → q.breaks uses.contains e = false) :
    q.TrueOf (.rule · ∈ uses) := fun e he hp => Classical.byContradiction fun hn => by
  have := h e he
  rw [← Bool.not_eq_true, breaks_iff] at this
  exact this ⟨Bool.eq_false_iff.2 hn, fun p hm hk => (is_iff he).2 (hp p hm fun r hr => by
    rw [hr] at hk; exact List.contains_iff_mem.1 hk)⟩

end Question

end Tazuna.Questions
