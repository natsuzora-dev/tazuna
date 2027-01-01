import Tazuna.Meaning.Kept

/-! The state of a service as one value of the language, and what a rule is given as terms over it. A
question about a service has the state as an unknown of type `State`, so it can speak of the past with
no form of its own: `bag.filter` and `bag.map` say it all. That the terms give what the meaning gives is
`run_past`, `run_ownPast` and `run_before`. -/

namespace Tazuna.Core

/-- One value for each topic, from what is said of each. -/
def Terms.each {ctx : List Ty} : (ts : Topics) →
    ((t : ts.One) → Term ctx (.bag (.timed (ts.message t)))) → Terms ctx (Ty.bags ts).tys
  | [], _ => .nil
  | _ :: ts, f => .cons (f ⟨0, Nat.succ_pos _⟩) (Terms.each ts fun t => f t.succ)

theorem run_each {ctx : List Ty} {e : Env Run ctx} : ∀ (ts : Topics)
    (f : (t : ts.One) → Term ctx (.bag (.timed (ts.message t)))),
    Run.list (Ty.bags ts) (evalArgs (Terms.each ts f) () e) =
      (List.finRange ts.length).map fun t => run (f t) e
  | [], _ => rfl
  | _ :: ts, f => by
      simp only [List.length_cons, List.finRange_succ, List.map_cons, List.map_map]
      exact congrArg (run (f ⟨0, Nat.succ_pos _⟩) e :: ·) (run_each ts fun t => f t.succ)

private theorem lookup_fill {V : List Ty} {e : Env Run V} : ∀ (fs : Fields) (k : Nat) {t : Ty}
    (hk : fs.tys[k]? = some t) {xs : List Val} {x : Val}, xs[k]? = some x →
    Env.lookup (Var.ofIndex fs.tys k hk) (Env.appendFields fs (Run.fill fs xs) e) = x
  | .nil, _, _, hk, _, _, _ => by simp [Fields.tys] at hk
  | .cons _ _ _, 0, _, hk, y :: _, _, h => by cases hk; cases h; rfl
  | .cons _ _ r, k + 1, _, hk, _ :: xs, _, h => lookup_fill r k (xs := xs) hk h

theorem run_fields {ctx : List Ty} {name c : String} {fs : Fields} {t : Ty} {r : Term ctx (.data name (.cons c fs .nil))}
    {body : Term (fs.tys ++ ctx) t} {e : Env Run ctx} {xs : List Val} (hr : run r e = .con 0 xs) :
    run (Term.fields r body) e = run body (Env.append (Run.fill fs xs) e) := by
  change Domain.case (V := Run) (run r e) _ = _
  rw [hr, ← Env.appendFields_eq]; rfl

/-- One of the variables that the fields are. -/
theorem run_fieldVar {ctx : List Ty} {fs : Fields} {k : Nat} {t : Ty} (hk : fs.tys[k]? = some t) {xs : List Val} {x : Val}
    {e : Env Run ctx} (hx : xs[k]? = some x) :
    run (.var (Var.ofIndex fs.tys k hk)) (Env.append (Run.fill fs xs) e) = x := by
  rw [← Env.appendFields_eq]; exact lookup_fill fs k hk hx

/-- Reading a field of a record gives the value in its place. -/
theorem run_field {ctx : List Ty} {name c : String} {fs : Fields} {t : Ty} {k : Nat}
    {r : Term ctx (.data name (.cons c fs .nil))} {hk : fs.tys[k]? = some t} {e : Env Run ctx}
    {xs : List Val} {x : Val} (hr : run r e = .con 0 xs) (hx : xs[k]? = some x) :
    run (Term.field k r hk) e = x := by
  have : run (Term.field k r hk) e =
      Env.lookup (Var.ofIndex fs.tys k hk) (Env.appendFields fs (Run.fill fs xs) e) := by
    change Domain.case (V := Run) (run r e) _ = _
    rw [hr]; rfl
  rw [this, lookup_fill fs k hk hx]

section
variable {ctx : List Ty} {e : Env Run ctx}

theorem run_and {a b : Term ctx .bool} :
    (run (Term.and a b) e).toBool = ((run a e).toBool && (run b e).toBool) := by
  change (if (run a e).toBool then run b e else .b false).toBool = _
  split <;> simp_all [Val.toBool]

theorem run_not {a : Term ctx .bool} : (run (Term.not a) e).toBool = !(run a e).toBool := rfl

theorem run_le {a b : Term ctx .int} :
    (run (Term.le a b) e).toBool = decide ((run a e).toInt ≤ (run b e).toInt) := rfl

theorem run_same_int {a b : Term ctx .int} {m n : Int} (ha : run a e = .n m) (hb : run b e = .n n) :
    (run (Term.same a b) e).toBool = (m == n) := by
  change Val.eqvAt .int (run a e) (run b e) = _
  rw [ha, hb]; simp [Val.eqvAt]

end

end Tazuna.Core

namespace Tazuna.Meaning

open Tazuna.Core

variable {ts : Topics}

/-! ## The type of a state -/

/-- One sent message as a service has it: `heard` says whether it has reached the service. -/
@[reducible] def EntryTy (m : Ty) : Ty :=
  .record "Entry" (.cons (some "message") m (.cons (some "at") .instant (.cons (some "step") .int
    (.cons (some "nth") .int (.cons (some "heard") .bool .nil)))))

def entryBags : Topics → Fields
  | [] => .nil
  | t :: ts => .cons (some t.name) (.bag (EntryTy t.message)) (entryBags ts)

theorem entryBags_at : ∀ (ts : Topics) (t : ts.One),
    (entryBags ts).tys[t.1]? = some (.bag (EntryTy (ts.message t)))
  | _ :: _, ⟨0, _⟩ => rfl
  | _ :: ts, ⟨n + 1, h⟩ => entryBags_at ts ⟨n, Nat.lt_of_succ_lt_succ h⟩

@[reducible] def EntriesTy (ts : Topics) : Ty := .record "Entries" (entryBags ts)

/-- The state of a service with this data and these events. The clock and the number of the step are
beside it, since a clock move changes only them. -/
@[reducible] def StateTy (ts : Topics) (data event : Ty) : Ty :=
  .record "State" (.cons (some "data") data (.cons (some "sent") (EntriesTy ts)
    (.cons (some "events") (.bag (.timed event)) .nil)))

/-! ## The value -/

def Entry.val (heard : Std.HashSet (Key ts)) (e : Entry ts) : Val :=
  .con 0 [e.message, .n e.time, .n e.step, .n e.nth, .b (heard.contains e.key)]

def entriesVal (heard : Std.HashSet (Key ts)) (sent : List (Entry ts)) : Val :=
  .con 0 ((List.finRange ts.length).map fun t => .bag ((sent.filter (·.topic == t)).map (·.val heard)))

def View.value (v : View ts) : Val :=
  .con 0 [v.data, entriesVal v.heard v.sent, .bag (v.events.map (·.val))]

private theorem entries_has : ∀ (ts : Topics) {f : ts.One → Val},
    (∀ t, Val.Has (.bag (EntryTy (ts.message t))) (f t)) →
    Val.HasFields (entryBags ts) ((List.finRange ts.length).map f)
  | [], _, _ => by simp [entryBags, Val.HasFields]
  | _ :: ts, f, h => by
      simp only [List.length_cons, List.finRange_succ, List.map_cons, List.map_map, entryBags, Val.HasFields]
      exact ⟨h ⟨0, Nat.succ_pos _⟩, entries_has ts fun t => h t.succ⟩

/-- The state of a run is a value of its type, so what a question says of all such values it says of
this one. -/
theorem value_has {s : Service ts} {v : View ts} (h : Fits s v) :
    Val.Has (StateTy ts s.data s.event) v.value := by
  have h1 := h.data.has
  have h2 := entries_has ts (f := fun t =>
      .bag ((v.sent.filter (·.topic == t)).map (·.val v.heard))) fun t => by
    simp only [Val.Has, List.mem_map, List.mem_filter, beq_iff_eq]
    rintro _ ⟨e, ⟨he, rfl⟩, rfl⟩
    have := (h.sent e he).1.has
    simpa [Entry.val, Val.Has, Val.HasCtors, Val.HasFields] using this
  have h3 : Val.Has (.bag (.timed s.event)) (.bag (v.events.map (·.val))) := by
    simp only [Val.Has, List.mem_map]
    rintro _ ⟨e, he, rfl⟩
    have := (h.events e he).1.has
    simpa [Timed.val, Val.Has, Val.HasCtors, Val.HasFields] using this
  simp only [View.value, entriesVal, Val.Has, Val.HasCtors, Val.HasFields, and_true]
  exact ⟨h1, h2, by simpa only [Val.Has] using h3⟩

/-! ## What a rule is given, as terms -/

namespace State

variable {ctx : List Ty} {d event : Ty}

def data (s : Term ctx (StateTy ts d event)) : Term ctx d := Term.field 0 s
def sent (s : Term ctx (StateTy ts d event)) : Term ctx (EntriesTy ts) := Term.field 1 s

/-- The entries that are to be kept, as a `Past`. -/
def pastWhere (sent : Term ctx (EntriesTy ts))
    (keep : (t : ts.One) → Term (EntryTy (ts.message t) :: ctx) .bool) : Term ctx (.past ts) :=
  each_ (entryBags ts) sent (entryBags_at ts)
where
  /-- The type of all topics is an argument, so that it is made once. -/
  each_ (fs : Fields) (sent : Term ctx (.record "Entries" fs))
      (at_ : ∀ t : ts.One, fs.tys[t.1]? = some (.bag (EntryTy (ts.message t)))) : Term ctx (.past ts) :=
    let r : Ren ctx (fs.tys ++ ctx) := Ren.skip fs.tys
    Term.fields sent (Term.rcd (Terms.each ts fun t =>
      Term.op1 (.bagMap (EntryTy (ts.message t)) (.timed (ts.message t)))
        (Term.args1 (Term.op1 (.bagFilter (EntryTy (ts.message t)))
          (Term.args1 (.var (Var.ofIndex fs.tys t.1 (at_ t)))) ((keep t).ren (Ren.lift r))))
        (Term.rcd (Term.args2 (Term.field 0 Term.v0) (Term.field 1 Term.v0)))))

/-- What was sent, as a rule is given it. -/
def past (s : Term ctx (StateTy ts d event)) : Term ctx (.past ts) :=
  pastWhere (sent s) fun _ => .bool true

def ownPast (s : Term ctx (StateTy ts d event)) : Term ctx (.ownPast ts event) :=
  Term.rcd (Term.args3 (past s) (pastWhere (sent s) fun _ => Term.field 4 Term.v0) (Term.field 2 s))

/-- What a promise on a message is given: all that left by its step, but itself. The message is named by
its topic, its step and its place in the step. -/
def before (sent : Term ctx (EntriesTy ts)) (topic : ts.One) (step nth : Var ctx .int) :
    Term ctx (.past ts) :=
  pastWhere sent fun t => Term.and (Term.le (Term.field 2 Term.v0) (.var (.there step)))
    (if t = topic then
      Term.not (Term.and (Term.same (Term.field 2 Term.v0) (.var (.there step)))
        (Term.same (Term.field 3 Term.v0) (.var (.there nth))))
    else .bool true)

/-! ## They give what the meaning gives -/

theorem run_pastWhere {r : Term ctx (EntriesTy ts)}
    {keep : (t : ts.One) → Term (EntryTy (ts.message t) :: ctx) .bool} {e : Env Run ctx}
    {heard : Std.HashSet (Key ts)} {l : List (Entry ts)} {p : Entry ts → Bool}
    (hr : run r e = entriesVal heard l)
    (hp : ∀ x, (run (keep x.topic) (x.val heard, e)).toBool = p x) :
    run (pastWhere r keep) e = asPast (l.filter p) := by
  refine (run_fields hr).trans (congrArg (Val.con 0) ((run_each ts _).trans (List.map_congr_left fun t _ => ?_)))
  let xs := (List.finRange ts.length).map fun t => Val.bag ((l.filter (·.topic == t)).map (·.val heard))
  have hf := run_fieldVar (e := e) (entryBags_at ts t) (xs := xs) (x := .bag ((l.filter (·.topic == t)).map (·.val heard))) (by simp [xs])
  change Val.bag (List.map _ (List.filter _ (run (.var (Var.ofIndex _ t.1 (entryBags_at ts t))) _).items)) = _
  rw [hf]
  show Val.bag _ = Val.bag _
  rw [show ∀ xs, (Val.bag xs).items = xs from fun _ => rfl, List.filter_map, List.map_map, List.filter_filter]
  congr 1
  have same : l.filter (fun x => (run ((keep t).ren (Ren.lift (Ren.skip (entryBags ts).tys))) (x.val heard, Env.append (Run.fill (entryBags ts) xs) e)).toBool &&
      (x.topic == t)) =
      l.filter fun x => (x.topic == t) && p x := List.filter_congr fun x _ => by
    by_cases h : x.topic = t
    · subst h; rw [run_ren (Follows.lift (follows_skip (Run.fill (entryBags ts) xs)) _)]; simp [hp]
    · rw [show (x.topic == t) = false from beq_false_of_ne h, Bool.and_false, Bool.false_and]
  exact (congrArg (List.map _) (same.trans List.filter_filter.symm)).trans rfl

variable {st : Term ctx (StateTy ts d event)} {e : Env Run ctx} {v : View ts}

theorem run_data (h : run st e = v.value) : run (data st) e = v.data := run_field (k := 0) h rfl

theorem run_sent (h : run st e = v.value) : run (sent st) e = entriesVal v.heard v.sent := run_field (k := 1) h rfl

theorem run_past (h : run st e = v.value) : run (past st) e = asPast v.sent := by
  refine (run_pastWhere (p := fun _ => true) (run_sent h) fun _ => rfl).trans ?_
  rw [List.filter_eq_self.2 fun _ _ => rfl]

theorem run_ownPast (h : run st e = v.value) : run (ownPast st) e = v.ownPast := by
  have h1 := run_past h
  have h2 := run_pastWhere (keep := fun _ => Term.field 4 Term.v0)
    (p := fun x => v.heard.contains x.key) (run_sent h) fun x =>
      congrArg Val.toBool (a₂ := .b (v.heard.contains x.key)) (run_field (hk := rfl) rfl rfl)
  have h3 : run (Term.field 2 st) e = .bag (v.events.map (·.val)) := run_field (k := 2) h rfl
  change Val.con 0 [run (past st) e, run (pastWhere (sent st) _) e, run (Term.field 2 st) e] = _
  rw [h1, h2, h3]; rfl

theorem run_before {r : Term ctx (EntriesTy ts)} {step nth : Var ctx .int} {heard : Std.HashSet (Key ts)}
    {l : List (Entry ts)} {a : Entry ts} (hr : run r e = entriesVal heard l)
    (hs : Env.lookup step e = .n a.step) (hn : Env.lookup nth e = .n a.nth) :
    run (before r a.topic step nth) e = asPast (a.before l) := by
  refine run_pastWhere hr fun x => ?_
  have h2 : run (Term.field 2 (Term.v0 (t := EntryTy (ts.message x.topic)) (ctx := ctx))) (x.val heard, e) =
      .n x.step := run_field (hk := rfl) rfl rfl
  have h3 : run (Term.field 3 (Term.v0 (t := EntryTy (ts.message x.topic)) (ctx := ctx))) (x.val heard, e) =
      .n x.nth := run_field (hk := rfl) rfl rfl
  have h2' : (run (Term.var (ctx := EntryTy (ts.message x.topic) :: ctx) (t := .int) (.there step)) (x.val heard, e) : Val) = .n a.step := by
    simpa only [run, eval, Env.lookup] using hs
  have h3' : (run (Term.var (ctx := EntryTy (ts.message x.topic) :: ctx) (t := .int) (.there nth)) (x.val heard, e) : Val) = .n a.nth := by
    simpa only [run, eval, Env.lookup] using hn
  have byStep : (run (Term.le (Term.field 2 (Term.v0 (t := EntryTy (ts.message x.topic)) (ctx := ctx)))
      (.var (.there step))) (x.val heard, e)).toBool = decide (x.step ≤ a.step) := by
    refine run_le.trans ?_
    rw [h2, h2']; rfl
  refine run_and.trans (congr (congrArg _ byStep) ?_)
  by_cases h : x.topic = a.topic
  · rw [ite_eq_left h]
    refine (congrArg (!·) (run_and.trans
      (congr (congrArg _ (run_same_int h2 h2')) (run_same_int h3 h3')))).trans ?_
    simp only [bne, Entry.key]
    congr 1
    rw [Bool.eq_iff_iff]
    simp [h, Int.ofNat_inj]
  · rw [ite_eq_right h]
    exact (bne_iff_ne.2 fun hk => h (congrArg (·.1) hk)).symm

end State

end Tazuna.Meaning
