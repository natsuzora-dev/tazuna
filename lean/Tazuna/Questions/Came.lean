import Tazuna.Questions.Reach

/-! Every run of a tree comes to one leaf, and to the same one where a question reads the way to it. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Ask

variable {leaf : List Ty → Type}

section

variable {β : Type} (f : {ctx : List Ty} → leaf ctx → β)

mutual

theorem length_ofLeaves : ∀ {ctx : List Ty} (t : Tree leaf ctx), (ofLeaves f t).length = leaves t
  | _, .leaf _ => rfl
  | _, .case _ arms => length_ofArms arms
  | _, .ite _ a b => by simp [ofLeaves, leaves, length_ofLeaves a, length_ofLeaves b]
  | _, .let_ _ b => length_ofLeaves b

theorem length_ofArms : ∀ {ctx : List Ty} {cs : Ctors} (as : TreeArms leaf ctx cs), (ofArms f as).length = armLeaves as
  | _, _, .nil => rfl
  | _, _, .cons a as => by simp [ofArms, armLeaves, length_ofLeaves a, length_ofArms as]

end

theorem mem_leavesWhere {f : {ctx : List Ty} → leaf ctx → Bool} {ctx : List Ty} {t : Tree leaf ctx} {n : Nat}
    (h : (ofLeaves f t)[n]? = some true) : n ∈ leavesWhere f t :=
  List.mem_map.2 ⟨(true, n), List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 h, rfl⟩, rfl⟩

private theorem before_app {β : Type} {a b : List β} {n : Nat} {y : β} (h : a[n]? = some y) : (a ++ b)[n]? = some y := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1, h]

private theorem after_app {β : Type} {a b : List β} {n k : Nat} {y : β} (hk : a.length = k) (h : b[n]? = some y) :
    (a ++ b)[n + k]? = some y := by
  rw [List.getElem?_append_right (by omega), show n + k - a.length = n by omega, h]

end

variable {us : List Ty} (moves : Moves leaf)

/-- The leaf that a run comes to: its number, itself, and its variables. -/
structure Came (us : List Ty) {ctx ctx' : List Ty} (tree : Tree leaf ctx) (r : Ren ctx ctx') (q : Ren us ctx')
    (u : Env Run us) (e : Env Run ctx) (e' : Env Run ctx') where
  number : Nat
  lt : number < leaves tree
  {c c' : List Ty}
  x : leaf c
  r' : Ren c c'
  q' : Ren us c'
  env : Env Run c
  env' : Env Run c'
  has : EnvHas env
  has' : EnvHas env'
  follows : Follows r' env env'
  sees : Follows q' u env'
  /-- it is the leaf of that number -/
  stands {β : Type} (f : {ctx : List Ty} → leaf ctx → β) : (ofLeaves f tree)[number]? = some (f x)
  /-- the tree runs to it -/
  term {t : Ty} (f : {ctx : List Ty} → leaf ctx → Term ctx t) : run (tree.term f) e = run (f x) env
  /-- and a question about it reads this leaf, with these values -/
  reached (values : Env Run us → Option (Env Run ctx')) (shapes : Seen (Env Shape ctx')) : values u = some e' →
    ∃ values' shapes', reach moves tree r q values shapes number = some ⟨q', moves r' x, values', shapes'⟩ ∧
      values' u = some env'

/-- The same for the arm of a constructor. -/
structure CameArm (us : List Ty) {ctx ctx' : List Ty} {cs : Ctors} (arms : TreeArms leaf ctx cs)
    (r : Ren ctx ctx') (q : Ren us ctx') (u : Env Run us) (e : Env Run ctx) (e' : Env Run ctx') (k : Nat)
    {fs : Fields} (hk : cs.at? k = some fs) (xs : List Val) where
  number : Nat
  lt : number < armLeaves arms
  {c c' : List Ty}
  x : leaf c
  r' : Ren c c'
  q' : Ren us c'
  env : Env Run c
  env' : Env Run c'
  has : EnvHas env
  has' : EnvHas env'
  follows : Follows r' env env'
  sees : Follows q' u env'
  stands {β : Type} (f : {ctx : List Ty} → leaf ctx → β) : (ofArms f arms)[number]? = some (f x)
  term {t : Ty} (f : {ctx : List Ty} → leaf ctx → Term ctx t) :
    evalArm (V := Run) (TreeArms.term f arms) () e k hk (Run.fill fs xs) = run (f x) env
  reached (m : Nat) (values : Env Run us → Option (Val × Env Run ctx')) (shapes : Seen (Entries cs × Env Shape ctx')) :
    values u = some (.con (m + k) xs, e') → ∃ values' shapes', reachArm moves arms m r q values shapes number =
      some ⟨q', moves r' x, values', shapes'⟩ ∧ values' u = some env'

mutual

/-- Every run comes to one leaf. -/
theorem came : ∀ {ctx ctx' : List Ty} (tree : Tree leaf ctx) {r : Ren ctx ctx'} {q : Ren us ctx'}
    {u : Env Run us} {e : Env Run ctx} {e' : Env Run ctx'}, EnvHas e → EnvHas e' →
    Follows r e e' → Follows q u e' → Nonempty (Came moves us tree r q u e e')
  | _, _, .leaf x, r, q, _, e, e', he, he', hr, hq =>
      ⟨{ number := 0, lt := by simp [leaves], x, r' := r, q' := q, env := e, env' := e', has := he, has' := he'
         follows := hr, sees := hq, stands := fun _ => rfl, term := fun _ => rfl
         reached := fun values shapes h => ⟨values, shapes, rfl, h⟩ }⟩
  | _, _, .case (cs := cs) x arms, r, q, _, e, e', he, he', hr, hq => by
      obtain ⟨k, xs, hv, hf⟩ := has_data (run_has x he)
      obtain ⟨fs, hk⟩ := at?_of_lt (hasCtors_lt hf)
      have hxs := has_fill ((hasCtors_at hk).1 hf)
      obtain ⟨c⟩ := cameArm arms he he' hr hq k hk xs hxs
      refine ⟨{ number := c.number, lt := c.lt, x := c.x, r' := c.r', q' := c.q', env := c.env, env' := c.env'
                has := c.has, has' := c.has', follows := c.follows, sees := c.sees
                stands := fun f => c.stands f, term := fun f => ?_, reached := fun values shapes h => ?_ }⟩
      · refine Eq.trans ?_ (c.term f)
        show Domain.case (V := Run) (run x e) _ = _
        rw [show run x e = _ from hv, run_case hk]
      · exact c.reached 0 (fun e => (values e).map fun e => (run (x.ren r) e, e)) _ (by rw [h, Nat.zero_add, Option.map_some, show run (x.ren r) e' = _ from (run_ren hr x).trans hv])
  | _, _, .ite p a b, r, q, _, e, e', he, he', hr, hq => by
      have hp : run (p.ren r) e' = run p e := run_ren hr p
      cases h' : (run p e).toBool with
      | true =>
        obtain ⟨c⟩ := came a he he' hr hq
        exact ⟨{ c with
          lt := by have := c.lt; simp only [leaves]; omega
          stands := fun f => before_app (c.stands f)
          term := fun f => (by
            show (if (run p e).toBool then _ else _) = _
            rw [h']; exact c.term f)
          reached := fun values shapes h => (by
            obtain ⟨v, s, h1, h2⟩ := c.reached (fun e => (values e).filter (fun e => (run (p.ren r) e).toBool))
              _ (show (values _).filter (fun e => (run (p.ren r) e).toBool) = some e' by
              rw [h, Option.filter_some, ite_eq_left (by rw [hp, h'])])
            exact ⟨v, s, (ite_eq_left c.lt).trans h1, h2⟩) }⟩
      | false =>
        obtain ⟨c⟩ := came b he he' hr hq
        exact ⟨{ c with
          number := c.number + leaves a
          lt := by have := c.lt; simp only [leaves]; omega
          stands := fun f => after_app (length_ofLeaves f a) (c.stands f)
          term := fun f => (by
            show (if (run p e).toBool then _ else _) = _
            rw [h']; exact c.term f)
          reached := fun values shapes h => (by
            obtain ⟨v, s, h1, h2⟩ := c.reached (fun e => (values e).filter (fun e => !(run (p.ren r) e).toBool))
              _ (show (values _).filter (fun e => !(run (p.ren r) e).toBool) = some e' by
              rw [h, Option.filter_some, ite_eq_left (by rw [hp, h']; rfl)])
            refine ⟨v, s, (ite_eq_right (by omega)).trans ?_, h2⟩
            rw [Nat.add_sub_cancel]; exact h1) }⟩
  | _, _, .let_ x b, r, q, _, e, e', he, he', hr, hq => by
      have hx : run (x.ren r) e' = run x e := run_ren hr x
      obtain ⟨c⟩ := came b (e := (run x e, e)) (e' := (run x e, e')) ⟨run_has x he, he⟩
        ⟨run_has x he, he'⟩ (Follows.lift hr _)
        (q := fun v => .there (q v)) (fun v => hq v)
      exact ⟨{ c with
        lt := c.lt
        stands := fun f => c.stands f
        term := fun f => c.term f
        reached := fun values shapes h =>
          c.reached (fun e => (values e).map fun e => (run (x.ren r) e, e)) _
            (show (values _).map _ = _ from by rw [h, ← hx]; rfl) }⟩

theorem cameArm : ∀ {ctx ctx' : List Ty} {cs : Ctors} (arms : TreeArms leaf ctx cs) {r : Ren ctx ctx'}
    {q : Ren us ctx'} {u : Env Run us} {e : Env Run ctx} {e' : Env Run ctx'}, EnvHas e → EnvHas e' →
    Follows r e e' → Follows q u e' → ∀ (k : Nat) {fs : Fields} (hk : cs.at? k = some fs) (xs : List Val), EnvHas (Run.fill fs xs) →
    Nonempty (CameArm moves us arms r q u e e' k hk xs)
  | _, _, _, .cons (fs := fs) a as, r, q, _, e, e', he, he', hr, hq, 0, _, rfl, xs, hxs => by
      obtain ⟨c⟩ := came a (EnvHas.append hxs he) (EnvHas.append hxs he') (Follows.lifts hr (Run.fill fs xs))
        (q := fun v => Ren.skip fs.tys (q v)) (fun v => (follows_skip (Run.fill fs xs) _).trans (hq v))
      exact ⟨{ c with
        lt := by have := c.lt; simp only [armLeaves]; omega
        stands := fun f => before_app (c.stands f)
        term := fun f => (by
          simp only [TreeArms.term, evalArm, Env.appendFields_eq]; exact c.term f)
        reached := fun m values shapes h => (by
          obtain ⟨v, s, h1, h2⟩ := c.reached (fun e => (values e).bind (intoArm m fs)) _ (show (values _).bind (intoArm m fs) = some (Env.append (Run.fill fs xs) e') by
            rw [h, Option.bind_some]; exact ite_eq_left rfl)
          exact ⟨v, s, (ite_eq_left c.lt).trans h1, h2⟩) }⟩
  | _, _, _, .cons a as, r, q, _, e, e', he, he', hr, hq, k + 1, _, hk, xs, hxs => by
      obtain ⟨c⟩ := cameArm as he he' hr hq k hk xs hxs
      exact ⟨{ c with
        number := c.number + leaves a
        lt := by have := c.lt; simp only [armLeaves]; omega
        stands := fun f => after_app (length_ofLeaves f a) (c.stands f)
        term := fun f => c.term f
        reached := fun m values shapes h => (by
          obtain ⟨v, s, h1, h2⟩ := c.reached (m + 1) values _ (by rw [h]; congr 3; omega)
          refine ⟨v, s, (ite_eq_right (by omega)).trans ?_, h2⟩
          rw [Nat.add_sub_cancel]; exact h1) }⟩

end

end Tazuna.Questions
