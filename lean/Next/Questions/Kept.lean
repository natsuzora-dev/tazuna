import Next.Questions.After
import Next.Questions.Came
import Next.Questions.Service

/-! **The questions of a service are enough**: in a state in which nothing was broken yet, a step breaks no
rule whose questions are all true. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning Tazuna.Ask

variable {ts : Topics} {kept : RuleOf → Prop} {s : Service ts} {around : Around ts} {v : View ts}

/-- Every question about the rule is true, of these rules alone. -/
def AllTrue (kept : RuleOf → Prop) (qs : List Question) (t : Target) : Prop :=
  ∀ q, q ∈ qs → q.rule.target = t → q.TrueOf kept

theorem AllTrue.of_sub {qs qs' : List Question} {t : Target} (h : AllTrue kept qs t) (sub : ∀ q, q ∈ qs' → q ∈ qs) :
    AllTrue kept qs' t := fun q hq => h q (sub q hq)

/-! ## The values that a question is asked of -/

/-- The state, the clock and the step, as the unknowns that every question has. -/
def baseEnv (v : View ts) : Env Run (base s).tys := (v.value, .n v.now, .n v.step, .n v.step, PUnit.unit)

theorem baseEnv_has (h : Fits s v) : EnvHas (baseEnv (s := s) v) :=
  by
  refine ⟨value_has h, ?_, ?_, ?_, trivial⟩ <;> simp [baseEnv, Val.Has]

def actEnv (x : String × Ty) (xv : Val) (v : View ts) : Env Run (x.2 :: (base s).tys) := (xv, baseEnv v)

@[reducible] def frontTys : Option Ty → List Ty
  | none => []
  | some m => [m, .bag m, .bag m]

/-- And what is singled out. -/
def fullEnv {x : String × Ty} : (extra : Option Ty) → Env Run (frontTys extra) → Env Run (x.2 :: (base s).tys) →
    Env Run (with_ s extra x).tys
  | none, _, e => e
  | some _, (a, b, c, _), e => (a, b, c, e)

theorem fullEnv_has {x : String × Ty} : ∀ {extra : Option Ty} {f : Env Run (frontTys extra)}
    {e : Env Run (x.2 :: (base s).tys)}, EnvHas f → EnvHas e → EnvHas (fullEnv (s := s) (x := x) extra f e)
  | none, _, _, _, h => h
  | some _, _, _, hf, h => ⟨hf.1, hf.2.1, hf.2.2.1, h⟩

theorem follows_past {x : String × Ty} : ∀ {extra : Option Ty} {f : Env Run (frontTys extra)}
    {e : Env Run (x.2 :: (base s).tys)}, Follows (past s x extra) e (fullEnv (s := s) (x := x) extra f e)
  | none, _, _ => fun _ => rfl
  | some _, _, _ => fun _ => rfl

theorem state_run {x : String × Ty} {xv : Val} : run (state s x) (actEnv (s := s) x xv v) = v.value := rfl
theorem clock_at {x : String × Ty} {xv : Val} : (clock s x).At (actEnv (s := s) x xv v) v.toShared := ⟨rfl, rfl, rfl⟩

theorem base_at : (baseClock s).At (baseEnv (s := s) v) v.toShared := ⟨rfl, rfl, rfl⟩

theorem Follows.comp {a b c : List Ty} {r : Ren a b} {q : Ren b c} {x : Env Run a} {y : Env Run b} {z : Env Run c}
    (h : Follows r x y) (g : Follows q y z) : Follows (fun v => q (r v)) x z := fun v => (g (r v)).trans (h v)

/-! ## One goal at the leaf that a run comes to -/

private theorem mem_sharing {leaf : List Ty → Type} {a : Input s leaf} {labels : List Gleam.Str} {around : Around ts}
    {plain : { ps : Thunk _ // ps.get = a.known around labels none }} {extra : Option Ty} {p}
    (h : p ∈ (a.sharing around labels plain extra).1.get) : p ∈ a.known around labels extra :=
  (a.sharing around labels plain extra).2 ▸ h

/-- What a true question says of the act that happens: some terms stand for it, and of them the goal holds. -/
def Answers (v : View ts) (a : Act s) {x : String × Ty} (xv : Val) (g : Goal s x) : Prop :=
  ∀ f : Env Run (frontTys g.extra), EnvHas f → ∃ (ctx : List Ty) (e : Env Run ctx)
    (q : Ren (with_ s g.extra x).tys ctx) (d : Did s ctx), EnvHas e ∧
      Follows q (fullEnv (s := s) (x := x) g.extra f (actEnv x xv v)) e ∧ d.Means e v a ∧ (g.says q d).Is e

/-- The arrival that an input tells of is the one of the act. -/
def Arrives (v : View ts) (a : Act s) {x : String × Ty} (xv : Val)
    (arrives : Option (Arrival ts (x.2 :: (base s).tys))) : Prop := match a with
  | .arrival _ key => ∃ y, arrives = some y ∧ y.topic = key.1 ∧ run y.step (actEnv (s := s) x xv v) = .n key.2.1 ∧
      run y.nth (actEnv (s := s) x xv v) = .n key.2.2
  | _ => arrives = none

theorem Input.answers {leaf : List Ty → Type} {i : Input s leaf} {what labels} {g : Goal s i.unknown}
    (hg : g ∈ i.goals) {stated} (shown : AllTrue kept (i.questions around what labels stated) g.target)
    (known : Known kept s around v) {a : Act s} {xv : Val} (hx : Val.Has i.unknown.2 xv)
    (given : ∀ p, p ∈ i.premises → p.of kept → p.says.Is (actEnv (s := s) i.unknown xv v)) (harr : Arrives v a xv i.arrives)
    /- the events of the leaf, wherever it stands, are those of the act -/
    (events : ∀ {c c' : List Ty} (l : leaf c) (r : Ren c c') (e : Env Run c) (e' : Env Run c'), Follows r e e' →
      (∀ {t : Ty} (f : {ctx : List Ty} → leaf ctx → Term ctx t),
        run (i.tree.term f) (v.data, run i.given (actEnv (s := s) i.unknown xv v), v.stepVal, PUnit.unit) = run (f l) e) →
      ∃ es, i.events (i.moves r l) = some es ∧ es.map (run · e') = (a.outcome v).events) :
    Answers v a xv g := by
  intro f hf
  have h0 : EnvHas (actEnv (s := s) i.unknown xv v) := ⟨hx, baseEnv_has known.fits⟩
  have h1 := fullEnv_has (s := s) (x := i.unknown) hf h0
  have follow : Follows (past s i.unknown g.extra) (actEnv (s := s) i.unknown xv v)
      (fullEnv (s := s) (x := i.unknown) g.extra f (actEnv i.unknown xv v)) := follows_past
  let r : Ren (i.unknown.2 :: (base s).tys) (with_ s g.extra i.unknown).tys := past s i.unknown g.extra
  let args := Term.args3 ((State.data (state s i.unknown)).ren r) (i.given.ren r) ((clock s i.unknown).val.ren r)
  have hargs : evalArgs (V := Run) args () (fullEnv g.extra f (actEnv i.unknown xv v)) =
      (v.data, run i.given (actEnv (s := s) i.unknown xv v), v.stepVal, PUnit.unit) := by
    change (run _ _, run _ _, run _ _, PUnit.unit) = _
    rw [run_ren follow, run_ren follow, run_ren follow, State.run_data state_run, clock_at.val]
  have ha := hargs ▸ args_has args h1
  obtain ⟨c⟩ := came (us := (with_ s g.extra i.unknown).tys) i.moves i.tree ha (EnvHas.append ha h1)
    (follows_front _) (follows_skip _)
  obtain ⟨es, hes, hev⟩ := events c.x c.r' c.env c.env' c.follows fun f => c.term f
  have has : (ofLeaves (fun l => (i.events l).isSome) i.tree)[c.number]? = some true := by
    rw [c.stands, ← i.refuses c.r' c.x, hes]; rfl
  have q := shown _ (List.mem_flatMap.2 ⟨g, hg, List.mem_map.2 ⟨c.number, mem_leavesWhere has, rfl⟩⟩) rfl
    (fullEnv g.extra f (actEnv i.unknown xv v)) h1 fun p hp hk => by
      replace hp := mem_sharing hp
      refine (is_iff h1).1 ?_
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨p, hm, rfl⟩ := List.mem_map.1 hp
        refine (is_ren follow).2 ?_
        rcases List.mem_append.1 hm with hp | hp
        · exact given p hp hk
        · exact factsNew_true known h0 state_run clock_at labels p hp hk
      · obtain ⟨p, hm, rfl⟩ := List.mem_map.1 hp
        have inside : Follows (inFront s i.unknown g.extra) (baseEnv (s := s) v)
            (fullEnv (s := s) (x := i.unknown) g.extra f (actEnv i.unknown xv v)) := fun w => follow (.there w)
        exact (is_ren inside).2 (facts_true known (baseEnv_has known.fits) rfl base_at p hm hk)
  change run (i.at_ g (· == c.number)) _ = _ at q
  have q := (is_iff h1).2 q
  unfold Term.Is Input.at_ at q
  rw [run_give] at q
  change (run _ (Env.append (evalArgs (V := Run) args () _) _)).toBool = true at q
  rw [hargs, c.goal] at q
  simp only [BEq.rfl, ↓reduceIte] at q
  rw [hes] at q
  have both : Follows (fun w => c.q' (r w)) (actEnv (s := s) i.unknown xv v) c.env' := Follows.comp follow c.sees
  refine ⟨c.c', c.env', c.q', _, c.has', c.sees, ?_, q⟩
  refine ⟨(run_ren both _).trans state_run, clock_at.ren both, ?_, hev⟩
  unfold Arrives at harr
  cases a with
  | arrival j key =>
    obtain ⟨y, hy, h1, h2, h3⟩ := harr
    exact ⟨_, congrArg (Option.map _) hy, h1, (run_ren both _).trans h2, (run_ren both _).trans h3⟩
  | command => exact congrArg (Option.map _) harr
  | timer => exact congrArg (Option.map _) harr

/-! ## The rules of every act -/

private theorem mem_fail {takes : List Ty} {rules : List (Rule takes)} {args : Env Run takes} {n : String} :
    n ∈ fail rules args ↔ ∃ r, r ∈ rules ∧ holds r.holds args = false ∧ r.name = n := by
  simp [fail, and_assoc]

/-- **After an act** no `always` is broken, no row is too late and no promise is broken, of those whose
questions are true. -/
theorem goals_hold {a : Act s} {x : String × Ty} {xv : Val} {t : Target} (known : Known kept s around v)
    (hc : a.can v = true) (answers : ∀ g, g ∈ goals (s := s) x → g.target = t → Answers v a xv g) :
    t ∉ brokenNow s (after v (.own a)) ∧ t ∉ brokenBySaying s.party v.toShared (a.says v) := by
  constructor
  · intro ht
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ht
      obtain ⟨r, hr, hf, rfl⟩ := mem_fail.1 hn
      obtain ⟨ctx, e, q, d, he, _, hm, hs⟩ := answers _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.2 ⟨r, hr, rfl⟩))) rfl PUnit.unit trivial
      exact absurd ((hm.always known.heard hc known.fits).1 hs) (by simp [hf])
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
      obtain ⟨hi, hl⟩ := List.mem_filter.1 hi
      cases hlate : i.lateBy with
      | noLimit => simp [lastFirings, hlate] at hl
      | atMost n =>
        obtain ⟨ctx, e, q, d, he, _, hm, hs⟩ := answers
          ⟨.rowTooLate i.name, none, fun _ d => Term.all (rowsBy d.data d.clock.now false i)⟩
          (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, hi, by simp [hlate]⟩))) rfl
          PUnit.unit trivial
        have := (is_rowsBy he hm.data hm.clock.now false).1 (is_all.1 hs)
        rw [Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true] at hl
        exact hl fun y hy => decide_eq_true (show v.now ≤ y by simpa using this y hy)
  · intro ht
    simp only [brokenBySaying, brokenPromises, List.mem_flatMap, List.mem_filter, beq_iff_eq, List.mem_map] at ht
    obtain ⟨m, hmsg, x', ⟨hx', htopic⟩, n, hn, rfl⟩ := ht
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨r, hr, hf, rfl⟩ := mem_fail.1 hn
    obtain ⟨single⟩ := promise_single (r := r) hmsg htopic.symm fun y hy => (known.shared.fits y hy).2.2
    have typed := single.has fun y hy => (events_fit known.fits hc y hy).has
    have absurd' : holds r.holds (m.message, .n m.time,
        asPast (m.before (after v (.own a)).sent), ()) = true → False := fun h => by
      have : holds r.holds (m.message, .n m.time, asPast (m.before (after v (.own a)).sent), ()) = false := hf
      rw [h] at this; cases this
    by_cases few : (s.outputs.all fun o' => o'.topic != o.topic || o'.messages.most.any (· ≤ 1)) = true
    · obtain ⟨ctx, e, q, d, he, _, hm, hs⟩ := answers
        ⟨.promise (ts.get o.topic).name r.name, none, fun _ d => d.promise r none⟩
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨o, ho, List.mem_map.2 ⟨r, hr, by simp only [few, ↓reduceIte]⟩⟩))
        rfl PUnit.unit trivial
      exact absurd' (single.keeps he hm (split := none) nofun hs)
    · obtain ⟨ctx, e, q, d, he, hq, hm, hs⟩ := answers
        ⟨.promise (ts.get o.topic).name r.name, some (ts.message o.topic), fun q d => d.promise r
          (some (.var (q .here), .var (q (.there .here)), .var (q (.there (.there .here)))))⟩
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨o, ho, List.mem_map.2 ⟨r, hr, by simp only [few]; rfl⟩⟩))
        rfl (single.one, .bag single.before, .bag single.after, PUnit.unit) ⟨typed.1, typed.2.1, typed.2.2, trivial⟩
      exact absurd' (single.keeps he hm (split := some _) (fun y hy => by
        cases hy; exact ⟨hq .here, hq (.there .here), hq (.there (.there .here))⟩) hs)

end Tazuna.Questions
