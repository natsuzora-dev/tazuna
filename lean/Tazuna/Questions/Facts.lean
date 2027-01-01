import Tazuna.Questions.Run
import Tazuna.Questions.Known

/-! **Every fact of a question is true of what is known.** So a question may take them all, and none
hides a state that a run leads to. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning

variable {ts : Topics} {ctx : List Ty} {e : Env Run ctx}

/-- The terms of the clock stand for these numbers. -/
structure Clock.At (c : Clock ctx) (e : Env Run ctx) (sh : Shared ts) : Prop where
  now : run c.now e = .n sh.now
  step : run c.step e = .n sh.step
  fresh : run c.fresh e = .n sh.step

theorem Clock.At.ren {c : Clock ctx} {sh : Shared ts} (h : c.At e sh) {ctx' : List Ty} {r : Ren ctx ctx'}
    {e' : Env Run ctx'} (f : Follows r e e') : (c.ren r).At e' sh :=
  ⟨(run_ren f _).trans h.now, (run_ren f _).trans h.step, (run_ren f _).trans h.fresh⟩

theorem Clock.At.val {c : Clock ctx} {sh : Shared ts} (h : c.At e sh) : run c.val e = sh.stepVal := by
  change Val.con 0 [run c.now e, run c.fresh e] = _
  rw [h.now, h.fresh]; rfl

/-! ## What was sent -/

section

variable {sent : Term ctx (EntriesTy ts)} {heard : Std.HashSet (Key ts)} {l : List (Entry ts)}

theorem run_pastUpTo (h : run sent e = entriesVal heard l) {time : Term ctx .instant} {t : Int}
    (ht : run time e = .n t) : run (pastUpTo sent time) e = asPast (l.filter (·.time ≤ t)) :=
  State.run_pastWhere h fun x => by
    rw [Bool.eq_iff_iff]
    exact (is_notAfter (ctx := EntryTy (ts.message x.topic) :: ctx) (e := (x.val heard, e)) (run_sentAt rfl)
      (run_wk.trans ht)).trans (by simp)

theorem run_beforeOf (h : run sent e = entriesVal heard l) {a : Entry ts} {step nth : Term ctx .int}
    (hs : run step e = .n a.step) (hn : run nth e = .n a.nth) :
    run (before sent a.topic step nth) e = asPast (a.before l) :=
  (run_give _ _).trans (State.run_before (heard := heard) ((run_ren (follows_skip _) sent).trans h) hs hn)

theorem is_eachDue (he : EnvHas e) (h : run sent e = entriesVal heard l) {d : Deadline ts}
    {hold : Term (.instant :: EntryTy (ts.message d.after) :: ctx) .bool} :
    (eachDue sent d hold).Is e ↔ ∀ a, a ∈ l → a.topic = d.after → ∀ t, dueTime d.due a.toTimed = some t →
      hold.Is (ctx := _ :: _ :: ctx) (.n t, a.val heard, e) := by
  refine (is_eachOn h).trans (forall_congr' fun a => forall_congr' fun ha => forall_congr' fun ht => ?_)
  have hv : Val.Has (EntryTy (ts.message d.after)) (a.val heard) := by
    have := items_has (run_has (on sent d.after) he) (a.val heard)
    refine this ?_
    change _ ∈ (run (on sent d.after) e).items
    rw [run_on h]
    exact List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simp [ht]⟩, rfl⟩
  refine (is_ifSome (ctx := EntryTy (ts.message d.after) :: ctx) (e := (a.val heard, e)) ⟨hv, he⟩).trans ?_
  have hm : run (message (Term.v0 (t := EntryTy (ts.message d.after)) (ctx := ctx))) (a.val heard, e) = a.message :=
    run_message rfl
  have hw : run (sentAt (Term.v0 (t := EntryTy (ts.message d.after)) (ctx := ctx))) (a.val heard, e) = .n a.time :=
    run_sentAt rfl
  have : run (d.due.app (Term.args2 (message Term.v0) (sentAt Term.v0)))
      (ctx := EntryTy (ts.message d.after) :: ctx) (a.val heard, e) = run d.due (a.message, .n a.time, ()) := by
    refine run_app.trans ?_; exact congrArg (run d.due) (congr (congrArg _ hm) (congrArg (·, ()) hw))
  rw [this]
  unfold dueTime
  cases instantOf (run d.due (a.message, .n a.time, ())) with
  | none => exact iff_of_true is_true nofun
  | some n =>
    simp only [Option.map_some, Option.some.injEq, forall_eq']
    have hl : run (latest (ctx := .instant :: EntryTy (ts.message d.after) :: ctx) Term.v0 (sentAt Term.v1))
        (.n n, a.val heard, e) = .n (max n a.time) := run_latest rfl (run_sentAt rfl)
    have hf : Follows (Ren.lift fun v => .there v) (ctx := .instant :: EntryTy (ts.message d.after) :: ctx)
        (ctx' := .instant :: .instant :: EntryTy (ts.message d.after) :: ctx)
        (.n (max n a.time), a.val heard, e) (.n (max n a.time), .n n, a.val heard, e) :=
      Follows.lift (Follows.there _ _) _
    refine Iff.trans ?_ (is_ren hf)
    exact iff_of_eq (congrArg (fun x : Val => x.toBool = true) (run_let hl))

theorem is_promiseAt (h : run sent e = entriesVal heard l) {a : Entry ts}
    {r : Rule [ts.message a.topic, .instant, .past ts]} {x : Term ctx (EntryTy (ts.message a.topic))}
    (hx : run x e = a.val heard) : (promiseAt sent a.topic r x).Is e ↔
      holds r.holds (a.message, .n a.time, asPast (a.before l), ()) = true := by
  refine is_app.trans ?_
  have h1 : run (message x) e = a.message := run_message hx
  have h2 : run (sentAt x) e = .n a.time := run_sentAt hx
  have h3 := run_beforeOf h (a := a) (step := stepOf x) (nth := nthOf x) (run_stepOf hx) (run_nthOf hx)
  exact iff_of_eq (congrArg (fun x => (run r.holds x).toBool = true)
    (congr (congrArg _ h1) (congr (congrArg _ h2) (congrArg (·, ()) h3))))

theorem is_promiseKept (h : run sent e = entriesVal heard l) {t : ts.One}
    {r : Rule [ts.message t, .instant, .past ts]} : (promiseKept sent t r).Is e ↔
      ∀ a, a ∈ l → a.topic = t → holds r.holds (a.message, .n a.time, asPast (a.before l), ()) = true := by
  refine (is_eachOn h).trans (forall_congr' fun a => forall_congr' fun _ => forall_congr' fun ht => ?_)
  subst ht
  exact is_promiseAt (ctx := EntryTy (ts.message a.topic) :: ctx) (e := (a.val heard, e)) (run_wk.trans h) rfl

theorem is_deadlineMet (he : EnvHas e) (h : run sent e = entriesVal heard l) {d : Deadline ts}
    {now : Term ctx .instant} {n : Int} (hn : run now e = .n n) : (deadlineMet sent now d).Is e ↔
      ∀ a, a ∈ l → a.topic = d.after → ∀ t, dueTime d.due a.toTimed = some t → t < n →
        holds d.done (a.message, asPast (l.filter (·.time ≤ t)), ()) = true := by
  refine (is_eachDue he h).trans (forall_congr' fun a => forall_congr' fun _ => forall_congr' fun ht =>
    forall_congr' fun t => forall_congr' fun _ => is_imp.trans ?_)
  have hw : ∀ {u : Ty} (x : Term ctx u), run (x.wk2 (u := .instant) (w := EntryTy (ts.message d.after)))
      (.n t, a.val heard, e) = run x e := fun x => run_wk.trans run_wk
  refine imp_congr (is_before rfl ((hw _).trans hn)) (is_app.trans ?_)
  have h1 : run (message (Term.v1 (u := EntryTy (ts.message d.after)) (t := .instant) (ctx := ctx)))
      (.n t, a.val heard, e) = a.message := run_message rfl
  have h2 := run_pastUpTo (ctx := .instant :: EntryTy (ts.message d.after) :: ctx) (e := (.n t, a.val heard, e))
    (sent := sent.wk2) ((hw _).trans h) (time := Term.v0) (t := t) rfl
  exact iff_of_eq (congrArg (fun x => (run d.done x).toBool = true)
    (congr (congrArg _ h1) (congrArg (·, ()) h2)))

end

/-! ## Rows -/

theorem is_eachRow {data event : Ty} (he : EnvHas e) {t : Timer data event} {d : Term ctx data} {dv : Val}
    (hd : run d e = dv) {body : Term (.instant :: t.key :: t.value :: ctx) .bool} :
    (eachRow t d body).Is e ↔ ∀ r, r ∈ dueRows t dv →
      body.Is (ctx := _ :: _ :: _ :: ctx) (.n r.time, r.key, r.value, e) := by
  have hr : run (t.rows.app (Term.args1 d)) e = run t.rows (dv, ()) := by
    rw [run_app]; exact congrArg (fun x => run t.rows (x, ())) hd
  have ht : Val.Has (.table t.key t.value) (run t.rows (dv, ())) := hr ▸ run_has _ he
  have rows := rows_has ht
  unfold eachRow
  rw [dite_eq_left rows.simple]
  have all : (Term.op1 (.tableAll t.key t.value rows.simple) (Term.args1 (t.rows.app (Term.args1 d)))
      (ifSome (t.due.app (Term.args1 Term.v1)) body (.bool true))).Is e ↔
      ∀ x, x ∈ (run (t.rows.app (Term.args1 d)) e).rows →
        (ifSome (t.due.app (Term.args1 Term.v1)) body (.bool true)).Is (ctx := t.key :: t.value :: ctx)
          (x.1, x.2, e) := by
    change (List.all _ fun x => _) = true ↔ _
    rw [List.all_eq_true]; rfl
  rw [all, hr]
  have one : ∀ x, x ∈ (run t.rows (dv, ())).rows →
      ((ifSome (t.due.app (Term.args1 Term.v1)) body (.bool true)).Is (ctx := t.key :: t.value :: ctx) (x.1, x.2, e) ↔
        ∀ n, instantOf (run t.due (x.2, ())) = some n → body.Is (ctx := _ :: _ :: _ :: ctx) (.n n, x.1, x.2, e)) :=
    fun x hx => by
      refine (is_ifSome (ctx := t.key :: t.value :: ctx) (e := (x.1, x.2, e))
        ⟨rows.key x hx, rows.value x hx, he⟩).trans ?_
      rw [show run (t.due.app (Term.args1 Term.v1)) (ctx := t.key :: t.value :: ctx) (x.1, x.2, e) =
        run t.due (x.2, ()) from run_app]
      cases instantOf (run t.due (x.2, ())) with
      | none => exact iff_of_true is_true nofun
      | some n => simp
  unfold dueRows
  constructor
  · intro h r hr
    obtain ⟨x, hx, hf⟩ := List.mem_filterMap.1 hr
    obtain ⟨n, hn, rfl⟩ := Option.map_eq_some_iff.1 hf
    exact (one x hx).1 (h x hx) n hn
  · intro h x hx
    exact (one x hx).2 fun n hn => h ⟨x.1, x.2, n⟩ (List.mem_filterMap.2 ⟨x, hx, by simp [hn]⟩)

/-- That no row is too late, or will be once the clock has gone on. -/
theorem is_rowsBy {data event : Ty} (he : EnvHas e) {t : Timer data event} {d : Term ctx data} {dv : Val}
    (hd : run d e = dv) {now : Term ctx .instant} {n : Int} (hn : run now e = .n n) (goesOn : Bool) :
    (∀ p, p ∈ rowsBy d now goesOn t → p.Is e) ↔ ∀ x, x ∈ lastFirings t dv → n + (if goesOn then 1 else 0) ≤ x := by
  unfold rowsBy lastFirings
  cases t.lateBy with
  | noLimit => simp
  | atMost ms =>
    simp only [List.mem_singleton, forall_eq, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine (is_eachRow he hd).trans (forall_congr' fun r => forall_congr' fun _ => ?_)
    have hw : run (now.wk3 (u := .instant) (w := t.key) (y := t.value)) (.n r.time, r.key, r.value, e) = .n n :=
      (run_wk.trans (run_wk.trans run_wk)).trans hn
    have hl : run (later (Term.v0 (t := .instant) (ctx := t.key :: t.value :: ctx)) ms)
        (.n r.time, r.key, r.value, e) = .n (r.time + ms) := run_later rfl
    cases goesOn with
    | false => exact (is_notAfter hw hl).trans (by simp)
    | true => exact (is_before hw hl).trans (by simp; omega)

theorem is_heardBy {data event : Ty} {sent : Term ctx (EntriesTy ts)} {v : View ts}
    (h : run sent e = entriesVal v.heard v.sent) {now : Term ctx .instant} (hn : run now e = .n v.now)
    (goesOn : Bool) (i : Hear ts data event) : (∀ p, p ∈ heardBy sent now goesOn i → p.Is e) ↔
      ∀ n, i.lateBy = .atMost n → ∀ a, a ∈ v.sent → a.topic = i.topic →
        v.heard.contains a.key = true ∨ v.now + (if goesOn then 1 else 0) ≤ a.time + n := by
  unfold heardBy
  cases i.lateBy with
  | noLimit => simp
  | atMost ms =>
    simp only [List.mem_singleton, forall_eq, Delay.atMost.injEq, forall_eq']
    refine (is_eachOn h).trans (forall_congr' fun a => forall_congr' fun _ => forall_congr' fun _ =>
      is_or.trans (or_congr (is_heard rfl) ?_))
    have hw : run (now.wk (u := EntryTy (ts.message i.topic))) (a.val v.heard, e) = .n v.now := run_wk.trans hn
    have hl : run (later (sentAt (Term.v0 (t := EntryTy (ts.message i.topic)) (ctx := ctx))) ms)
        (a.val v.heard, e) = .n (a.time + ms) := run_later (run_sentAt rfl)
    cases goesOn with
    | false => exact (is_notAfter hw hl).trans (by simp)
    | true => exact (is_before hw hl).trans (by simp; omega)

/-! ## Ids -/

section

variable {n : Int} {label : Gleam.Str}

mutual

theorem is_absent : ∀ {ctx : List Ty} {e : Env Run ctx} (t : Ty) (x : Term ctx t) (i : Term ctx .id),
    EnvHas e → (run x e).Fits n t → run i e = .id (.made n label) → (absent t x i).Is e
  | _, _, .atom a, x, i, _, hx, hi => by
      cases a <;> try (rw [absent]; exact is_true; all_goals nofun)
      rw [absent]
      refine is_not.2 fun h => ?_
      obtain ⟨hh, ho⟩ := hx
      rw [is_same, hi] at h
      generalize run x _ = xv at *
      cases xv <;> simp [Val.Has] at hh
      simp only [Val.eqvAt, beq_iff_eq] at h
      subst h
      simp [Val.old] at ho
  | ctx, e, .data name cs, x, i, he, hx, hi => by
      rw [absent]
      obtain ⟨k, xs, hv, hf⟩ : ∃ k xs, run x e = .con k xs ∧ _ := has_data hx.has
      obtain ⟨fs, hk⟩ := at?_of_lt (hasCtors_lt hf)
      have ho := hx.old
      rw [hv, Val.old, oldCtor_at hk] at ho
      have hf := (hasCtors_at hk).1 hf
      unfold Term.Is
      change (Domain.case (V := Run) (run x e) _).toBool = true
      rw [hv, run_case hk]
      exact is_absentCtors cs i he hi hk (has_fill hf) (old_fill hf ho)
  | ctx, e, .list a, x, i, he, hx, hi => by
      rw [absent]
      change (List.all _ fun y => _) = true
      refine List.all_eq_true.2 fun y hy => ?_
      have := elems_fit hx y hy
      exact is_absent (ctx := a :: ctx) (e := (y, e)) a Term.v0 i.wk ⟨this.has, he⟩ this (run_wk.trans hi)
  | ctx, e, .bag a, x, i, he, hx, hi => by
      rw [absent]
      change (List.all _ fun y => _) = true
      refine List.all_eq_true.2 fun y hy => ?_
      have := items_fit hx y hy
      exact is_absent (ctx := a :: ctx) (e := (y, e)) a Term.v0 i.wk ⟨this.has, he⟩ this (run_wk.trans hi)
  | ctx, e, .table k v, x, i, he, hx, hi => by
      have rows := rows_has hx.has
      have old := rows_old hx.old
      rw [absent, dite_eq_left rows.simple]
      change (List.all _ fun y => _) = true
      refine List.all_eq_true.2 fun y hy => ?_
      have hw : run (i.wk2 (u := k) (w := v)) (y.1, y.2, e) = .id (.made n label) := (run_wk.trans run_wk).trans hi
      have he' : EnvHas (ts := k :: v :: ctx) (y.1, y.2, e) := ⟨rows.key y hy, rows.value y hy, he⟩
      exact (is_and (ctx := k :: v :: ctx) (e := (y.1, y.2, e))).2
        ⟨is_absent k Term.v0 i.wk2 he' ⟨rows.key y hy, (old y hy).1⟩ hw,
          is_absent v Term.v1 i.wk2 he' ⟨rows.value y hy, (old y hy).2⟩ hw⟩
  termination_by _ _ t => sizeOf t

theorem is_absentCtors : ∀ {ctx : List Ty} {e : Env Run ctx} (cs : Ctors) (i : Term ctx .id), EnvHas e →
    run i e = .id (.made n label) → ∀ {k : Nat} {fs : Fields} (hk : cs.at? k = some fs) {xs : Env Run fs.tys},
    EnvHas xs → EnvOld n xs → (evalArm (V := Run) (absentCtors cs i) () e k hk xs).toBool = true
  | _, _, .cons _ fs _, i, he, hi, 0, _, rfl, xs, hx, ho => by
      rw [absentCtors, evalArm, Env.appendFields_eq]
      exact is_absentFields fs Ren.front _ (EnvHas.append hx he) (follows_front xs) hx ho
        ((run_ren (follows_skip xs) i).trans hi)
  | _, _, .cons _ _ r, i, he, hi, k + 1, _, hk, xs, hx, ho => by
      rw [absentCtors]; exact is_absentCtors r i he hi (k := k) hk hx ho
  termination_by _ _ cs => sizeOf cs

theorem is_absentFields : ∀ {ctx : List Ty} {e : Env Run ctx} (fs : Fields) (f : Ren fs.tys ctx)
    (i : Term ctx .id), EnvHas e → ∀ {xs : Env Run fs.tys}, Follows f xs e → EnvHas xs → EnvOld n xs →
    run i e = .id (.made n label) → (absentFields fs f i).Is e
  | _, _, .nil, _, _, _, _, _, _, _, _ => is_true
  | _, _, .cons _ t r, f, i, he, xs, hf, hx, ho, hi => by
      have h0 : run (.var (f (t := t) .here)) _ = xs.1 := hf (t := t) .here
      exact is_and.2 ⟨is_absent t _ i he (h0 ▸ ⟨hx.1, ho.1⟩) hi,
        is_absentFields r (fun v => f (.there v)) i he (xs := xs.2) (fun v => hf (.there v)) hx.2 ho.2 hi⟩
  termination_by _ _ fs => sizeOf fs

end

theorem is_noneNew {labels : List Gleam.Str} {fresh : Term ctx .fresh} {t : Ty} {x : Term ctx t} (he : EnvHas e)
    (hf : run fresh e = .n n) (hx : (run x e).Fits n t) : ∀ p, p ∈ noneNew labels fresh x → p.Is e := by
  unfold noneNew
  split
  · intro p hp
    obtain ⟨l, _, rfl⟩ := List.mem_map.1 hp
    refine is_absent (label := l) t x _ he hx ?_
    change Val.id (.made (run fresh e).toInt l) = _
    rw [hf]; rfl
  · nofun

end

/-! ## All of them -/

section

variable {kept : RuleOf → Prop}

theorem inEveryRun_true {e : Env Run ctx} {ps : List (Term ctx .bool)}
    (h : ∀ p, p ∈ ps → p.Is e) :
    ∀ g, g ∈ inEveryRun ps → g.of kept → g.says.Is e := fun g hg _ => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg; exact h p hp

theorem ruleSays_true {e : Env Run ctx} {who : Who} {t : Target}
    {p : Unit → Term ctx .bool} (h : kept ⟨who, t⟩ → (p ()).Is e) :
    ∀ g, g ∈ ruleSays who t p → g.of kept → g.says.Is e := fun g hg hk => by
  obtain rfl := List.mem_singleton.1 hg; exact h (hk _ rfl)


theorem promisesKept_true {peers : List (Peer ts)} {sh : Shared ts} (h : SharedKnown kept peers sh)
    {sent : Term ctx (EntriesTy ts)} {heard : Std.HashSet (Key ts)} (hs : run sent e = entriesVal heard sh.sent)
    {q : Peer ts} (hq : q ∈ peers) : ∀ g, g ∈ promisesKept peers q sent → g.of kept → g.says.Is e := by
  intro g hg hk
  obtain ⟨x, hx, hg⟩ := List.mem_flatMap.1 hg
  split at hg
  · obtain ⟨r, hr, hg⟩ := List.mem_flatMap.1 hg
    refine ruleSays_true (fun hk => ?_) g hg hk
    exact (is_promiseKept hs).2 fun a ha hta => h.promises q hq x hx (by assumption) r hr hk a ha hta
  · cases hg

theorem factsShared_true {near : Near ts} {peers : List (Peer ts)} {sh : Shared ts} (h : SharedKnown kept peers sh) (he : EnvHas e)
    {sent : Term ctx (EntriesTy ts)} {heard : Std.HashSet (Key ts)} (hs : run sent e = entriesVal heard sh.sent)
    {c : Clock ctx} (hc : c.At e sh) :
    ∀ g, g ∈ factsShared near peers sent c → g.of kept → g.says.Is e := by
  intro g hg hk
  rcases List.mem_append.1 hg with hg | hg
  rotate_left
  · obtain ⟨q, hq, hg⟩ := List.mem_flatMap.1 hg
    replace hq := (List.mem_filter.1 hq).1
    rcases List.mem_append.1 hg with hg | hg
    · exact promisesKept_true h hs hq g hg hk
    · obtain ⟨d, hd, hg⟩ := List.mem_flatMap.1 hg
      refine ruleSays_true (fun hk => ?_) g hg hk
      exact (is_deadlineMet he hs hc.now).2 fun a ha hta t hdue hlt => h.deadlines q hq d hd hk a ha hta t hdue hlt
  refine inEveryRun_true (fun p hp => ?_) g hg hk
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hp
  rcases hp with (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩) | ⟨t, _, u, _, rfl⟩
  · refine (is_eachOn hs).2 fun a ha _ => is_and.2 ⟨?_, ?_⟩
    · exact (is_notAfter (run_sentAt rfl) (run_wk.trans hc.now)).2 (h.fits a ha).2.1
    · exact (is_lt (run_stepOf rfl) (run_wk.trans hc.step)).2 (h.fits a ha).2.2
  · refine (is_eachOn hs).2 fun a ha hta => (is_eachOn (run_wk.trans hs)).2 fun b hb htb => ?_
    refine is_imp.2 fun hk => ?_
    obtain ⟨h1, h2⟩ := is_and.1 hk
    have h1 := (is_same_int (run_stepOf rfl) (run_stepOf rfl)).1 h1
    have h2 := (is_same_int (run_nthOf rfl) (run_nthOf rfl)).1 h2
    have same : a = b := by
      refine Classical.byContradiction fun hne => ?_
      have key : a.key = b.key := by
        simp only [Entry.key, hta, htb, h1, Prod.mk.injEq, true_and]; omega
      have := h.apart
      rcases List.pairwise_iff_getElem.1 this with this
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
      rcases Nat.lt_trichotomy i j with hij | rfl | hij
      · exact this i j hi hj hij key
      · exact hne rfl
      · exact this j i hj hi hij key.symm
    subst same
    refine is_same.2 (eqvAt_refl ?_)
    have := items_has (run_has (on sent t) he) (a.val heard)
    refine this ?_
    change _ ∈ (run (on sent t) e).items
    rw [run_on hs]
    exact List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simp [hta]⟩, rfl⟩
  · refine (is_eachOn hs).2 fun a ha _ => (is_eachOn (run_wk.trans hs)).2 fun b hb _ => is_imp.2 fun hk => ?_
    exact (is_notAfter (run_sentAt rfl) (run_sentAt rfl)).2
      (h.order a ha b hb ((is_le (run_stepOf rfl) (run_stepOf rfl)).1 hk))

/-- **What a question takes as given is true** in every state in which nothing was broken yet. -/
theorem facts_true {s : Service ts} {around : Around ts} {v : View ts} (h : Known kept s around v)
    (he : EnvHas e) {st : Term ctx (StateTy ts s.data s.event)} (hs : run st e = v.value) {c : Clock ctx}
    (hc : c.At e v.toShared) :
    ∀ g, g ∈ facts s around st c → g.of kept → g.says.Is e := by
  have hd := State.run_data hs
  have hsent := State.run_sent hs
  intro g hg hk
  simp only [facts, List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · obtain ⟨r, hr, hg⟩ := List.mem_flatMap.1 hg
    refine ruleSays_true (fun hk => ?_) g hg hk
    rw [is_app]
    have : holds r.holds (v.data, v.ownPast, ()) = true := Classical.byContradiction fun hn =>
      h.now _ hk (List.mem_append_left _ (List.mem_map.2 ⟨r.name, List.mem_map.2
        ⟨r, List.mem_filter.2 ⟨hr, by simpa using hn⟩, rfl⟩, rfl⟩))
    unfold holds at this
    unfold Term.Is
    rw [← this]
    exact congrArg (fun x => (run r.holds x).toBool)
      (congr (congrArg _ hd) (congrArg (·, ()) (State.run_ownPast hs)))
  · obtain ⟨t, ht, hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨p, hp, hg⟩ := List.mem_flatMap.1 hg
    refine ruleSays_true (fun hk => ?_) g hg hk
    refine (is_rowsBy he hd hc.now false).2 (fun x hx => ?_) p hp
    refine Classical.byContradiction fun hn => h.now _ hk (List.mem_append_right _ (List.mem_map.2
      ⟨t, List.mem_filter.2 ⟨ht, ?_⟩, rfl⟩))
    rw [Bool.not_eq_true', ← Bool.not_eq_true, List.all_eq_true]
    exact fun all => hn (by simpa using all x hx)
  · refine inEveryRun_true (fun p hp => ?_) g hg hk
    rcases List.mem_append.1 hp with hp | hp
    · split at hp
      · obtain rfl := List.mem_singleton.1 hp
        refine is_allOf.2 fun x hx => ?_
        have events : run (Term.field 2 st) e = .bag (v.events.map (·.val)) := run_field (k := 2) hs rfl
        rw [events] at hx
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        exact (is_notAfter (run_field (k := 1) rfl rfl) (run_wk.trans hc.now)).2 (h.events a ha).2
      · cases hp
    obtain ⟨i, hi, hp⟩ := List.mem_flatMap.1 hp
    exact (is_heardBy hsent hc.now false i).2 (fun n hn a ha hta => by
      simpa using h.arrived i hi n hn a ha hta) p hp
  · exact factsShared_true h.shared he hsent hc g hg hk

/-- What was promised of a message that was sent is true of it. -/
theorem promisedOf_true {peers : List (Peer ts)} {sh : Shared ts} (h : SharedKnown kept peers sh)
    {sent : Term ctx (EntriesTy ts)} {heard} (hs : run sent e = entriesVal heard sh.sent) {a : Entry ts}
    (ha : a ∈ sh.sent) {t : ts.One} (ht : a.topic = t) {x : Term ctx (EntryTy (ts.message t))}
    (hx : run x e = a.val heard) : ∀ g, g ∈ promisedOf peers sent t x → g.of kept → g.says.Is e := by
  subst ht
  intro g hg hk
  unfold promisedOf at hg
  split at hg
  · rename_i one
    obtain ⟨p, hp, hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨s, hs', hg⟩ := List.mem_flatMap.1 hg
    obtain ⟨r, hr, hg⟩ := List.mem_flatMap.1 hg
    refine ruleSays_true (fun hk => ?_) g hg hk
    refine (is_promiseAt hs hx).2 ?_
    unfold Sends.promisesOn at hr
    split at hr
    · rename_i hst
      obtain ⟨u, promises⟩ := s
      obtain rfl : u = a.topic := hst
      exact h.promises p hp _ hs' one r hr hk a ha rfl
    · cases hr
  · cases hg

/-- And no id of this step was there before. -/
theorem factsNew_true {s : Service ts} {around : Around ts} {v : View ts} (h : Known kept s around v)
    (he : EnvHas e) {st : Term ctx (StateTy ts s.data s.event)} (hs : run st e = v.value) {c : Clock ctx}
    (hc : c.At e v.toShared) (labels : List Gleam.Str) :
    ∀ g, g ∈ factsNew s around labels st c → g.of kept → g.says.Is e := by
  have hd := State.run_data hs
  have hsent := State.run_sent hs
  intro g hg hk
  refine inEveryRun_true (fun p hp => ?_) g hg hk
  simp only [List.mem_append] at hp
  rcases hp with (hp | hp) | hp
  · exact is_noneNew he hc.fresh (hd ▸ h.data) p hp
  · refine is_noneNew he hc.fresh ⟨run_has _ he, ?_⟩ p hp
    have : run (Term.field 2 st) e = .bag (v.events.map (·.val)) := run_field (k := 2) hs rfl
    rw [this, Val.old]
    refine List.all_eq_true.2 fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    have := (h.events a ha).1.old
    simpa [Timed.val, Val.old, Val.oldCtor, Val.oldFields] using this
  · obtain ⟨t, _, hp⟩ := List.mem_flatMap.1 hp
    refine is_noneNew he hc.fresh ⟨run_has _ he, ?_⟩ p hp
    rw [run_on hsent, Val.old]
    refine List.all_eq_true.2 fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨ha, hta⟩ := List.mem_filter.1 ha
    have := (h.shared.fits a ha).1.old
    rw [beq_iff_eq.1 hta] at this
    simpa [Entry.val, Val.old, Val.oldCtor, Val.oldFields] using this

end

end Tazuna.Questions
