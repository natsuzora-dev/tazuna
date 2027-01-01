import Tazuna.Questions.Branch
import Tazuna.Questions.Question

/-! **One leaf of a tree**: what its variables are, in each state from which a run comes to it, and in shapes. All that
is asked at a leaf is asked of these, so the way to it is read once. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Ask Tazuna.Smt

variable {leaf : List Ty → Type}

/-- The leaf, where its variables have the places that a question gives them. -/
structure LeafAt (us : List Ty) (leaf : List Ty → Type) where
  {ctx : List Ty}
  sees : Ren us ctx
  leaf : leaf ctx
  /-- none for a state from which a run comes to another leaf -/
  values : Env Run us → Option (Env Run ctx)
  shapes : Seen (Env Shape ctx)

/-- The other constructors, with no first one. -/
def Entries.rest {n : String} {fs : Fields} {cs : Ctors} : Entries (.cons n fs cs) → Entries cs
  | .present _ _ es => es
  | .absent es => es

variable {us : List Ty} (moves : Moves leaf)

/-- To the arm of the constructor `k`. -/
def intoArm {ctx : List Ty} (k : Nat) (fs : Fields) : Val × Env Run ctx → Option (Env Run (fs.tys ++ ctx))
  | (.con j xs, e) => if j = k then some (Env.append (Run.fill fs xs) e) else none
  | _ => none

def seenArm {ctx : List Ty} {n : String} {fs : Fields} {cs : Ctors} :
    (Entries (.cons n fs cs) × Env Shape ctx) × List Exp → Seen (Env Shape (fs.tys ++ ctx))
  | ((.present c ys _, s), way) => some (Env.append (envOfFields ys) s, c :: way)
  | ((.absent _, _), _) => none

mutual

/-- The leaf of this number. -/
def reach : {ctx ctx' : List Ty} → Tree leaf ctx → Ren ctx ctx' → Ren us ctx' → (Env Run us → Option (Env Run ctx')) →
    Seen (Env Shape ctx') → Nat → Option (LeafAt us leaf)
  | _, _, .leaf x, r, q, values, shapes, _ => some ⟨q, moves r x, values, shapes⟩
  | _, _, .case x arms, r, q, values, shapes, n =>
      let x := x.ren r
      reachArm arms 0 r q (fun e => (values e).map fun e => (run x e, e))
        (shapes.map fun (s, way) => ((entriesOf (ask x 0 s), s), way)) n
  | _, _, .ite c a b, r, q, values, shapes, n =>
      let c := c.ren r
      if n < leaves a then
        reach a r q (fun e => (values e).filter fun e => (run c e).toBool)
          (shapes.map fun (s, way) => (s, (ask c 0 s).toExp :: way)) n
      else
        reach b r q (fun e => (values e).filter fun e => !(run c e).toBool)
          (shapes.map fun (s, way) => (s, Exp.negS (ask c 0 s).toExp :: way)) (n - leaves a)
  | _, _, .let_ (u := t) x b, r, q, values, shapes, n =>
      let x := x.ren r
      reach b (ctx' := t :: _) (Ren.lift r) (fun v => .there (q v)) (fun e => (values e).map fun e => (run x e, e))
        (shapes.map fun (s, way) => ((ask x 0 s, s), way)) n

/-- Of the arms from the constructor `k` on. -/
def reachArm : {ctx ctx' : List Ty} → {cs : Ctors} → TreeArms leaf ctx cs → (k : Nat) → Ren ctx ctx' → Ren us ctx' →
    (Env Run us → Option (Val × Env Run ctx')) → Seen (Entries cs × Env Shape ctx') → Nat → Option (LeafAt us leaf)
  | _, _, _, .nil, _, _, _, _, _, _ => none
  | _, _, _, .cons (fs := fs) a as, k, r, q, values, shapes, n =>
      if n < leaves a then
        reach a (Ren.lifts fs.tys r) (fun v => Ren.skip fs.tys (q v)) (fun e => (values e).bind (intoArm k fs))
          (shapes.bind seenArm) n
      else reachArm as (k + 1) r q values (shapes.map fun ((es, s), way) => ((Entries.rest es, s), way)) (n - leaves a)

end

private def StandsArm (us : Unknowns) {ctx : List Ty} {cs : Ctors} (k : Nat) (values : Env Run us.tys → Option (Val × Env Run ctx))
    (shapes : Seen (Entries cs × Env Shape ctx)) : Prop :=
  ∀ (I : Interp) (ρ : Asn) (e : Env Run us.tys) (j : Nat) (xs : List Val) (e' : Env Run ctx), EnvHas e →
    EnvRel I ⟨0, ρ⟩ e us.shapes → values e = some (.con (k + j) xs, e') → ∃ es s way, shapes = some ((es, s), way) ∧
      EnvHas e' ∧ EnvRel I ⟨0, ρ⟩ e' s ∧ (∀ f, f ∈ way → Holds I ρ f) ∧ Val.HasCtors cs j xs ∧ RelEntries I cs ⟨0, ρ⟩ j xs es

private theorem holds_of {I : Interp} {ρ : Asn} {c : Exp} (h : Den I ⟨0, ρ⟩ c (.tf true)) : Holds I ρ c := by
  unfold Holds; rw [h.here]; rfl

private theorem more {I : Interp} {ρ : Asn} {c : Exp} {way : List Exp} (h : Holds I ρ c) (hw : ∀ f, f ∈ way → Holds I ρ f) :
    ∀ f, f ∈ c :: way → Holds I ρ f := fun f hf => (List.mem_cons.1 hf).elim (fun e => e ▸ h) (hw f)

mutual

theorem reach_stands {us : Unknowns} : ∀ {ctx ctx' : List Ty} (tree : Tree leaf ctx) {r : Ren ctx ctx'} {q : Ren us.tys ctx'}
    {values : Env Run us.tys → Option (Env Run ctx')} {shapes : Seen (Env Shape ctx')} {n : Nat} {a : LeafAt us.tys leaf},
    Stands us values shapes → reach moves tree r q values shapes n = some a → Stands us a.values a.shapes
  | _, _, .leaf _, _, _, _, _, _, _, h, ha => by cases ha; exact h
  | _, _, .case (cs := cs) x arms, r, q, values, shapes, n, a, h, ha => by
      refine arm_stands arms (fun I ρ e j xs e' he hs hv => ?_) ha
      obtain ⟨e1, h1, h2⟩ := Option.map_eq_some_iff.1 hv
      obtain ⟨hx, rfl⟩ := Prod.mk.inj h2
      obtain ⟨s, way, rfl, has, rel, hw⟩ := h I ρ e e1 he hs h1
      have hf : Val.Has _ (run (x.ren r) e1) := run_has (x.ren r) has
      have hr := eval_sound (x.ren r) has rel
      rw [Nat.zero_add] at hx
      rw [hx] at hf hr
      have hc : Val.HasCtors cs j xs := by simpa only [Val.Has] using hf
      exact ⟨_, s, way, rfl, has, rel, hw, hc, hr.entriesOf hc⟩
  | _, _, .ite c a b, r, q, values, shapes, n, o, h, ha => by
      have both (b : Bool) (I : Interp) (ρ : Asn) (e : Env Run us.tys) (e') (he : EnvHas e) (hs : EnvRel I ⟨0, ρ⟩ e us.shapes)
          (hv : (values e).filter (fun e => (run (c.ren r) e).toBool == b) = some e') : ∃ s way, shapes = some (s, way) ∧
          EnvHas e' ∧ EnvRel I ⟨0, ρ⟩ e' s ∧ (∀ f, f ∈ way → Holds I ρ f) ∧
          Den I ⟨0, ρ⟩ (ask (c.ren r) 0 s).toExp (.tf b) := by
        obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 hv
        obtain ⟨s, way, rfl, has, rel, hw⟩ := h I ρ e e' he hs h1
        have hc : Den I ⟨0, ρ⟩ (ask (c.ren r) 0 s).toExp (.tf (run (c.ren r) e').toBool) :=
          (eval_sound (c.ren r) has rel).tf (run_has (c.ren r) has)
        rw [eq_of_beq h2] at hc
        exact ⟨s, way, rfl, has, rel, hw, hc⟩
      change (if n < leaves a then _ else _) = _ at ha
      split at ha
      · refine reach_stands a (fun I ρ e e' he hs hv => ?_) ha
        obtain ⟨s, way, rfl, has, rel, hw, hc⟩ := both true I ρ e e' he hs (by simpa using hv)
        exact ⟨s, _, rfl, has, rel, more (holds_of hc) hw⟩
      · refine reach_stands b (fun I ρ e e' he hs hv => ?_) ha
        obtain ⟨s, way, rfl, has, rel, hw, hc⟩ := both false I ρ e e' he hs (by simpa using hv)
        exact ⟨s, _, rfl, has, rel, more (holds_of (den_negS hc)) hw⟩
  | _, _, .let_ (u := t) x b, r, q, values, shapes, n, a, h, ha => by
      refine reach_stands (ctx' := t :: _) b (fun I ρ e e' he hs hv => ?_) ha
      obtain ⟨e1, h1, rfl⟩ := Option.map_eq_some_iff.1 hv
      obtain ⟨s, way, rfl, has, rel, hw⟩ := h I ρ e e1 he hs h1
      exact ⟨_, way, rfl, ⟨run_has _ has, has⟩, ⟨eval_sound _ has rel, rel⟩, hw⟩

private theorem arm_stands {us : Unknowns} : ∀ {ctx ctx' : List Ty} {cs : Ctors} (arms : TreeArms leaf ctx cs) {k : Nat}
    {r : Ren ctx ctx'} {q : Ren us.tys ctx'} {values : Env Run us.tys → Option (Val × Env Run ctx')}
    {shapes : Seen (Entries cs × Env Shape ctx')} {n : Nat} {a : LeafAt us.tys leaf},
    StandsArm us k values shapes → reachArm moves arms k r q values shapes n = some a → Stands us a.values a.shapes
  | _, _, _, .nil, _, _, _, _, _, _, _, _, ha => nomatch ha
  | _, _, _, .cons (fs := fs) a as, k, r, q, values, shapes, n, o, h, ha => by
      change (if n < leaves a then _ else _) = _ at ha
      split at ha
      · refine reach_stands a (fun I ρ e e' he hs hv => ?_) ha
        obtain ⟨⟨v, e1⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hv
        unfold intoArm at h2
        split at h2
        · rename_i j xs e2 heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          split at h2
          · rename_i hj
            subst hj; cases h2
            obtain ⟨es, s, way, rfl, has, rel, hw, hx, hr⟩ := h I ρ e 0 xs e1 he hs h1
            match es, hr with
            | .present c ys es, hr =>
              exact ⟨_, _, rfl, (has_fill ((hasCtors_at rfl).1 hx)).append has, (envRel_ofFields hr.2.1).append rel,
                more (holds_of hr.1) hw⟩
            | .absent _, hr => exact hr.elim
          · cases h2
        · cases h2
      · refine arm_stands as (fun I ρ e j xs e' he hs hv => ?_) ha
        obtain ⟨es, s, way, rfl, has, rel, hw, hx, hr⟩ := h I ρ e (j + 1) xs e' he hs (by rw [hv]; congr 3; omega)
        rw [Val.HasCtors] at hx
        refine ⟨_, s, way, rfl, has, rel, hw, hx, ?_⟩
        match es, hr with
        | .present _ _ _, hr => exact hr.2
        | .absent _, hr => exact hr

end

end Tazuna.Questions
