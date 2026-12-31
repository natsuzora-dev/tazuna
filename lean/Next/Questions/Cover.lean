import Next.Questions.Kept

/-! Each move of a service against its questions. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning Tazuna.Ask

variable {ts : Topics} {kept : RuleOf → Prop} {s : Service ts} {around : Around ts} {v : View ts}

private theorem run_listOf {ctx : List Ty} {e : Env Run ctx} {a : Ty} : ∀ (xs : List (Term ctx a)),
    (run (Term.listOf xs) e).elems = xs.map (run · e)
  | [] => rfl
  | x :: xs => by
      change run x e :: (run (Term.listOf xs) e).elems = _
      rw [run_listOf xs]; rfl

private theorem record_of_has {n : String} {l l' : Option String} {a b : Ty} {x : Val}
    (h : Val.Has (.record n (.cons l a (.cons l' b .nil))) x) : ∃ y z, x = .con 0 [y, z] := by
  obtain ⟨k, xs, rfl, hx⟩ := has_data h
  match k, xs, hx with
  | 0, [y, z], _ => exact ⟨y, z, rfl⟩
  | 0, [], hx | 0, [_], hx | 0, _ :: _ :: _ :: _, hx | _ + 1, _, hx =>
    simp [Val.HasCtors, Val.HasFields] at hx

/-! ## A command -/

private theorem moved {c c' : List Ty} {a : Ty} {r : Ren c c'} {e : Env Run c} {e' : Env Run c'}
    (h : Follows r e e') (es : List (Term c a)) : (es.map (·.ren r)).map (run · e') = es.map (run · e) := by
  rw [List.map_map]; exact List.map_congr_left fun x _ => run_ren h x

/-- What was so stays so where nothing happened. -/
private theorem refused_nothing {a : Act s} (h : (a.outcome v).events = []) (hk : ∀ i k, a ≠ .arrival i k) :
    brokenNow s (after v (.own a)) = brokenNow s v ∧ brokenBySaying s.party v.toShared (a.says v) = [] := by
  have says : a.says v = [] := by unfold Act.says; rw [h]; rfl
  have own : a.own v = v.toOwn := by
    unfold Act.own
    rw [h]
    cases a with
    | arrival i k => exact absurd rfl (hk i k)
    | _ => rfl
  constructor
  · unfold brokenNow
    change (fail s.always ((a.own v).data, View.ownPast ⟨v.toShared.say (a.says v), a.own v⟩, ())).map _ ++
      tooLate s ⟨v.toShared.say (a.says v), a.own v⟩ = _
    rw [says, own]; rfl
  · rw [says]; rfl

theorem command_kept (known : Known kept s around v) {i : Fin s.commands.length} {ask : Val}
    (hc : can v (.own (s := s) (.command i ask)) = true) {t : Target} (was : t ∉ brokenNow s v)
    {stated} (shown : AllTrue kept (command (s := s) around stated i) t) : t ∉ broken s v (.own (.command i ask)) := by
  have hc' := hc
  change Act.can v (.command i ask) = true at hc'
  simp only [Act.can, Bool.and_eq_true, letsIn, List.all_eq_true] at hc'
  obtain ⟨⟨hb, hold⟩, hallow, hreq⟩ := hc'
  have hask := belongs_iff.1 hb
  unfold command at shown
  generalize hci : s.commands[i] = c at shown hallow hreq hold hask
  have hout : (Act.command (s := s) i ask).outcome v =
      match run (c.events.term Answer.term) (v.data, ask, v.stepVal, ()) with
      | .con 0 [events] => .done events.elems
      | .con _ [why] => .refused why
      | _ => .done [] := by subst hci; rfl
  have he : EnvHas (actEnv (s := s) (commandInput c).unknown ask v) := ⟨hask, baseEnv_has known.fits⟩
  cases ho : (Act.command (s := s) i ask).outcome v with
  | refused why =>
    have h := refused_nothing (s := s) (v := v) (a := .command i ask) (by rw [ho]; rfl) nofun
    simpa only [broken, brokenEnsures, ho, brokenTime, h.1, h.2, List.append_nil] using was
  | done es =>
    have answers : ∀ g, g ∈ (commandInput c).goals → g.target = t → Answers v (.command i ask) ask g :=
      fun g hg ht => by
      subst ht
      refine Input.answers hg shown known hask ?_ rfl ?_
      · refine inEveryRun_true fun p hp => ?_
        rcases List.mem_append.1 hp with hp | hp
        · rcases List.mem_cons.1 hp with rfl | hp
          · exact is_app.2 hallow
          · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
            have h := hreq r hr
            obtain ⟨who, what, rfl⟩ := record_of_has hask
            exact is_app.2 h
        · exact is_noneNew (n := v.step) he rfl ⟨hask, hold⟩ p hp
      · intro c₁ c' l r e₁ e' hf hl
        have hl : run (c.events.term Answer.term) (v.data, ask, v.stepVal, ()) = run l.term e₁ := hl Answer.term
        cases l with
        | error why =>
          exfalso
          have : run (Answer.term (.error why : Answer c.refusal s.event c₁)) e₁ = .con 1 [run why e₁] := rfl
          rw [hl, this] at hout
          rw [ho] at hout; cases hout
        | ok xs =>
          refine ⟨_, rfl, (moved hf xs).trans ?_⟩
          have : run (Answer.term (.ok xs : Answer c.refusal s.event c₁)) e₁ = .con 0 [run (Term.listOf xs) e₁] := rfl
          rw [hl, this] at hout
          rw [hout]; exact (run_listOf xs).symm
    have h := goals_hold known (a := .command i ask) hc fun g hg => answers g (List.mem_append_left _ hg)
    intro hm
    simp only [broken, List.mem_append] at hm
    rcases hm with hm | (hm | hm) | hm
    · exact h.1 hm
    · exact h.2 hm
    · simp only [brokenEnsures, ho] at hm
      rw [show s.commands[i] = c from hci] at hm
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
      simp only [fail, List.mem_map, List.mem_filter, Bool.not_eq_true'] at hn
      obtain ⟨r, ⟨hr, hf⟩, rfl⟩ := hn
      obtain ⟨ctx, e', q, d, he', hq, hd, hs⟩ := answers _ (List.mem_append_right _ (List.mem_map.2 ⟨r, hr, rfl⟩))
        rfl PUnit.unit trivial
      have hs := is_app.1 hs
      have henv : (Val.con 0 [run (State.data d.st) e', run d.data e'], Env.lookup (q .here) e',
          run d.clock.val e', PUnit.unit) =
          ((.con 0 [v.data, (after v (.own (.command i ask))).data], ask, v.stepVal, ()) :
            Env Run [.change s.data, .ask c.caller c.payload, .step]) := by
        rw [State.run_data hd.st, hd.data, hd.clock.val, hq .here]; rfl
      have hs : holds r.holds (Val.con 0 [run (State.data d.st) e', run d.data e'], Env.lookup (q .here) e',
          run d.clock.val e', PUnit.unit) = true := hs
      have hs := (congrArg (holds r.holds) henv).symm.trans hs
      exact absurd (hs.symm.trans hf) (by simp)
    · exact absurd hm (by simp [brokenTime])

/-! ## A message that arrives -/

theorem hear_kept (known : Known kept s around v) {i : Fin s.hears.length} {key : Key ts}
    (hc : can v (.own (s := s) (.arrival i key)) = true) {t : Target}
    {stated} (shown : AllTrue kept (arrival (s := s) around stated i) t) : t ∉ broken s v (.own (.arrival i key)) := by
  have hc' := hc
  change Act.can v (.arrival i key) = true at hc'
  simp only [Act.can, Option.any_eq_true, beq_iff_eq] at hc'
  obtain ⟨a, ha, htopic⟩ := hc'
  have hm := List.mem_of_find?_eq_some ha
  have hkey : a.key = key := by simpa using List.find?_some ha
  have hout : (Act.arrival (s := s) i key).outcome v =
      .done (run (s.hears[i].events.term Term.listOf) (v.data, a.message, v.stepVal, ())).elems := by
    simp only [Act.outcome, ha]
  unfold arrival at shown
  generalize hci : s.hears[i] = h at shown htopic hout
  have hon := run_on (State.run_sent (state_run (s := s) (xv := a.val v.heard)
    (x := ("entry", EntryTy (ts.message h.topic))) (v := v))) h.topic
  have hin : a.val v.heard ∈ (run (on (State.sent (state s ("entry", EntryTy (ts.message h.topic)))) h.topic)
      (actEnv ("entry", EntryTy (ts.message h.topic)) (a.val v.heard) v)).items := by
    rw [hon]; exact List.mem_map.2 ⟨a, List.mem_filter.2 ⟨hm, by simp [htopic]⟩, rfl⟩
  have hhas : Val.Has (EntryTy (ts.message h.topic)) (a.val v.heard) := by
    have := (known.shared.fits a hm).1.has
    rw [htopic] at this
    simpa [Entry.val, Val.Has, Val.HasCtors, Val.HasFields] using this
  have answers : ∀ g, g ∈ goals (s := s) (messageInput around h).unknown → g.target = t →
      Answers v (.arrival i key) (a.val v.heard) g := fun g hg ht => by
    subst ht
    refine Input.answers (i := messageInput around h) hg shown known hhas ?_ ?_ ?_
    · intro p hp hk
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨q, hq, says⟩ : ∃ q, q ∈ [Term.anyOf (on (State.sent (state s ("entry", EntryTy (ts.message h.topic)))) h.topic)
            (Term.same Term.v0 Term.v1)] ∧ p.says = q := by
          split at hp <;> obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp <;> exact ⟨q, hq, rfl⟩
        rw [says, List.mem_singleton.1 hq]
        exact is_anyOf.2 ⟨_, hin, is_same.2 (eqvAt_refl hhas)⟩
      · exact promisedOf_true (e := actEnv (s := s) (messageInput around h).unknown (a.val v.heard) v) known.shared
          (State.run_sent state_run) hm htopic (x := Term.v0) rfl p hp hk
    · exact ⟨_, rfl, by rw [← hkey]; exact htopic.symm, by rw [← hkey]; rfl, by rw [← hkey]; rfl⟩
    · intro c₁ c' l r e₁ e' hf hl
      have hl : run (h.events.term Term.listOf) (v.data, a.message, v.stepVal, ()) = run (Term.listOf l) e₁ :=
        hl Term.listOf
      refine ⟨_, rfl, (moved hf l).trans ?_⟩
      rw [hout, hl]; exact (run_listOf l).symm
  have h := goals_hold known (a := .arrival i key) hc answers
  simp only [broken, brokenEnsures, brokenTime, List.append_nil, List.mem_append, not_or]
  exact h

/-! ## A timer that fires -/

private theorem table_get_of {k w : Ty} {rows : List (Val × Val)} {key val : Val} (h : Rows k w rows)
    (hm : (key, val) ∈ rows) : Table.get (Val.eqvAt k) key rows = some val := by
  obtain ⟨hk, h1, h2, h3⟩ := h
  induction rows with
  | nil => cases hm
  | cons x rows ih =>
    rw [Table.get]
    rcases List.mem_cons.1 hm with rfl | hm
    · rw [ite_eq_left (eqvAt_refl (h1 (key, val) (by simp)))]
    · split
      · rename_i heq
        have : key = x.1 := eq_of_eqvAt hk (h1 x (by simp)) heq
        exact absurd (List.mem_map.2 ⟨_, hm, this⟩) (List.nodup_cons.1 h3).1
      · exact ih hm (fun y hy => h1 y (by simp [hy])) (fun y hy => h2 y (by simp [hy])) (List.nodup_cons.1 h3).2

private theorem row_there {ctx : List Ty} {e : Env Run ctx} {t : Timer s.data s.event} {data : Term ctx s.data}
    {row : Term ctx (.row t.key t.value)} {dv key val : Val} (hd : run data e = dv)
    (hr : run row e = .con 0 [key, val]) (rows : Rows t.key t.value (run t.rows (dv, ())).rows)
    (hm : (key, val) ∈ (run t.rows (dv, ())).rows) : ∀ p, p ∈ rowThere t data row → p.Is e := by
  intro p hp
  unfold rowThere at hp
  rw [dite_eq_left rows.simple] at hp
  obtain rfl := List.mem_singleton.1 hp
  have h1 : run (Term.op (.tableGet t.key t.value rows.simple)
      (Term.args2 (t.rows.app (Term.args1 data)) (Term.field 0 row))) e = .con 0 [val] := by
    change (match Table.get (Val.eqvAt t.key) (run (Term.field 0 row) e) (run (t.rows.app (Term.args1 data)) e).rows with
      | some v => Val.con 0 [v] | none => _) = _
    rw [show run (Term.field 0 row) e = key from run_field (k := 0) hr rfl,
      show run (t.rows.app (Term.args1 data)) e = run t.rows (dv, ()) from
        run_app.trans (by change run t.rows (run data e, ()) = _; rw [hd]), table_get_of rows hm]
  have h2 : run (Term.ok_ (e := .nil) (Term.field 1 row)) e = .con 0 [val] := by
    change Val.con 0 [run (Term.field 1 row) e] = _
    rw [show run (Term.field 1 row) e = val from run_field (k := 1) hr rfl]
  have h3 : Val.Has (.res t.value .nil) (.con 0 [val]) := by
    simpa [Val.Has, Val.HasCtors, Val.HasFields] using rows.value _ hm
  refine is_same.2 ?_
  rw [h1, h2]
  exact eqvAt_refl h3

theorem fire_kept (known : Known kept s around v) {f : Fin s.timers.length} {key : Val}
    (hc : can v (.own (s := s) (.timer f key)) = true) {t : Target}
    {stated} (shown : AllTrue kept (timer (s := s) around stated f) t) : t ∉ broken s v (.own (.timer f key)) := by
  have hc' := hc
  change Act.can v (.timer f key) = true at hc'
  simp only [Act.can, Option.any_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨r, hr, hdue⟩ := hc'
  obtain ⟨rfl, hrow, htime⟩ := dueRow_mem known.data.has hr
  have rows := table_rows s.timers[f] known.data.has
  have hout : (Act.timer (s := s) f r.key).outcome v = .done
      (run (s.timers[f].events.term Term.listOf) (v.data, .con 0 [r.key, r.value], v.stepVal, ())).elems := by
    simp only [Act.outcome, hr]
  have hhas : Val.Has (.row s.timers[f].key s.timers[f].value) (.con 0 [r.key, r.value]) := by
    have h1 := rows.key _ hrow
    have h2 := rows.value _ hrow
    simpa [Val.Has, Val.HasCtors, Val.HasFields] using ⟨h1, h2⟩
  have he : EnvHas (actEnv (s := s) (timerInput f).unknown (.con 0 [r.key, r.value]) v) :=
    ⟨hhas, baseEnv_has known.fits⟩
  have answers : ∀ g, g ∈ (timerInput f).goals → g.target = t →
      Answers v (.timer f r.key) (.con 0 [r.key, r.value]) g := fun g hg ht => by
    subst ht
    refine Input.answers (i := timerInput f) hg shown known hhas ?_ rfl ?_
    · refine inEveryRun_true fun p hp => ?_
      rcases List.mem_append.1 hp with hp | hp
      · exact row_there (State.run_data (state_run (s := s))) rfl rows hrow p hp
      · obtain rfl := List.mem_singleton.1 hp
        have due : ∀ {x : Term _ s.timers[f].value}, run x (actEnv (s := s) (timerInput f).unknown
            (.con 0 [r.key, r.value]) v) = r.value → instantOf (run (s.timers[f].due.app (Term.args1 x))
              (actEnv (s := s) (timerInput f).unknown (.con 0 [r.key, r.value]) v)) = some r.time := fun hx => by
          rw [run_app]
          change instantOf (run s.timers[f].due (run _ _, ())) = _
          rw [hx, htime]
        refine (is_ifSome he).2 ?_
        split
        · rename_i n hn
          cases (due rfl).symm.trans hn
          exact (is_notAfter rfl rfl).2 hdue
        · rename_i hn
          cases (due rfl).symm.trans hn
    · intro c₁ c' l r' e₁ e' hf hl
      have hl : run (s.timers[f].events.term Term.listOf) (v.data, .con 0 [r.key, r.value], v.stepVal, ()) =
        run (Term.listOf l) e₁ := hl Term.listOf
      refine ⟨_, rfl, (moved hf l).trans ?_⟩
      rw [hout, hl]; exact (run_listOf l).symm
  have h := goals_hold known (a := .timer f r.key) hc fun g hg => answers g (List.mem_append_left _ hg)
  intro hm
  simp only [broken, brokenEnsures, List.append_nil, List.mem_append] at hm
  rcases hm with hm | hm | hm
  · exact h.1 hm
  · exact h.2 hm
  · simp only [brokenTime] at hm
    split at hm
    · cases hm
    · rename_i hno
      rw [Bool.or_eq_true, not_or] at hno
      obtain rfl := List.mem_singleton.1 hm
      have hlim : isLimited s.timers[f] = true := by simpa using hno.1
      obtain ⟨ctx, e', q, d, he', hq, hd, hs⟩ := answers (timeGoal f) (List.mem_append_right _ (by
        rw [ite_eq_left hlim]; exact List.mem_singleton.2 rfl)) rfl PUnit.unit trivial
      refine hno.2 (hd.goesOn he' hr known.data.has ?_ ?_ hs)
      · exact run_field (k := 0) (hq .here) rfl
      · exact run_field (k := 1) (hq .here) rfl

/-! ## What another party says -/

private theorem run_eachEntry {ctx : List Ty} {e : Env Run ctx} : ∀ (ts : Topics)
    (f : (t : ts.One) → Term ctx (.bag (EntryTy (ts.message t)))),
    Run.list (entryBags ts) (evalArgs (eachEntry ts f) () e) = (List.finRange ts.length).map fun t => run (f t) e
  | [], _ => rfl
  | _ :: ts, f => by
      simp only [List.length_cons, List.finRange_succ, List.map_cons, List.map_map]
      exact congrArg (run (f ⟨0, Nat.succ_pos _⟩) e :: ·) (run_eachEntry ts fun t => f t.succ)

theorem other_kept (known : Known kept s around v) {q : Peer ts} (hq : q ∈ around.others)
    {ms : List (ts.One × Val)} (hc : can v (.other (s := s) q.party ms) = true)
    (keeps : ∀ t, kept ⟨q.who, t⟩ → t ∉ brokenBySaying q.party v.toShared ms) {t : Target}
    (was : t ∉ brokenNow s v)
    (shown : AllTrue kept (other (s := s) around q) t) : t ∉ broken s v (.other q.party ms) := by
  change t ∉ (fail s.always (v.data, View.ownPast (after (s := s) v (.other q.party ms)), ())).map _ ++ tooLate s v
  intro ht
  rcases List.mem_append.1 ht with ht | ht
  rotate_left
  · exact was (List.mem_append_right _ ht)
  obtain ⟨n, hn, rfl⟩ := List.mem_map.1 ht
  simp only [fail, List.mem_map, List.mem_filter, Bool.not_eq_true'] at hn
  obtain ⟨r, ⟨hr, hf⟩, rfl⟩ := hn
  have can' : canSay q.party v.toShared ms = true := hc
  unfold other at shown
  cases hs : q.party.sends with
  | nil =>
    have : ms = [] := by
      cases ms with
      | nil => rfl
      | cons m ms => simp [canSay, hs] at can'
    subst this
    exact was (List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, by
      have hf : holds r.holds (v.data, v.ownPast, ()) = false := hf
      rw [hf]; rfl⟩, rfl⟩, rfl⟩))
  | cons x xs =>
    simp only [hs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at shown
    have fits := after_fits known.fits hc
    let w := after (s := s) v (.other q.party ms)
    let e := baseEnv (s := s) { w with step := v.step }
    have he : EnvHas e := by
      refine ⟨value_has (v := w) fits, ?_, ?_, ?_, trivial⟩ <;> simp [e, baseEnv, Val.Has]
    have hst : run (baseState s) e = w.value := rfl
    have hsent := State.run_sent hst
    have hcl : (baseClock s).At e v.toShared := ⟨rfl, rfl, rfl⟩
    have all := (known.shared.say (List.mem_cons_of_mem _ hq) can' keeps)
    have hold : run (beforeSaid q (baseState s)
        (baseClock s).step) e = v.value := by
      change Val.con 0 [run (State.data (baseState s)) e, .con 0 (Run.list (entryBags ts) (evalArgs (eachEntry ts _) () e)),
        run (Term.field 2 (baseState s)) e] = _
      rw [run_eachEntry, State.run_data hst, show run (Term.field 2 (baseState s)) e = _ from
        run_field (k := 2) hst rfl]
      refine congrArg (fun x => Val.con 0 [v.data, .con 0 x, _]) (List.map_congr_left fun t _ => ?_)
      have hon := run_on hsent t
      have leave : (v.toShared.leaving ms).filter (fun a => a.topic == t && decide (a.step < v.step)) = [] :=
        List.filter_eq_nil_iff.2 fun a ha => by have := (mem_leaving ha).2.2; simp; omega
      have there : v.sent.filter (fun a => a.topic == t && decide (a.step < v.step)) = v.sent.filter (·.topic == t) :=
        List.filter_congr fun a ha => by have := (known.shared.fits a ha).2.2; simp; omega
      split
      · change Val.bag ((run (on _ t) e).items.filter _) = _
        rw [hon]
        change Val.bag (List.filter _ (List.map _ _)) = _
        rw [List.filter_map, List.filter_filter]
        refine congrArg (fun x => Val.bag (List.map _ x)) (Eq.trans ?_ there)
        change (v.toShared.leaving ms ++ v.sent).filter _ = _
        rw [← List.nil_append (List.filter _ v.sent), ← leave, ← List.filter_append]
        refine List.filter_congr fun a _ => ?_
        rw [Bool.and_comm]
        refine congrArg (_ && ·) ?_
        rw [Bool.eq_iff_iff, decide_eq_true_eq]
        exact is_lt (ctx := EntryTy (ts.message t) :: (base s).tys) (e := (a.val v.heard, e))
          (run_stepOf (x := Term.v0 (t := EntryTy (ts.message t)) (ctx := (base s).tys)) (heard := v.heard) (a := a) rfl)
          (run_wk.trans hcl.step)
      · rename_i hno
        rw [hon]
        refine congrArg (fun x => Val.bag (List.map _ x)) ?_
        change (v.toShared.leaving ms ++ v.sent).filter _ = _
        rw [List.filter_append, List.filter_eq_nil_iff.2, List.nil_append]
        intro a ha h
        exact hno (by have := canSay_speaks can' ha; rwa [beq_iff_eq.1 h] at this)
    have goal := shown _ (List.mem_map.2 ⟨⟨r, hr⟩, List.mem_attach _ _, rfl⟩) rfl e he fun p hp hk => by
      refine (is_iff he).1 ?_
      rcases (List.mem_append.1 hp).imp_left List.mem_append.1 with (hp | hp) | hp
      · refine inEveryRun_true (fun p hp => ?_) p hp hk
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 hp
        refine (is_eachOn hsent).2 fun a ha _ => is_or.2 ?_
        rcases List.mem_append.1 ha with ha | ha
        · obtain ⟨_, h1, h2⟩ := mem_leaving ha
          refine .inr (is_and.2 ⟨is_and.2 ⟨(is_same_int (run_stepOf rfl) (run_wk.trans hcl.step)).2 h2,
            (is_same_instant (run_sentAt rfl) (run_wk.trans hcl.now)).2 h1⟩, is_not.2 fun h => ?_⟩)
          have := known.heard _ ((is_heard rfl).1 h)
          change a.step < _ at this; omega
        · exact .inl ((is_lt (run_stepOf rfl) (run_wk.trans hcl.step)).2 (known.shared.fits a ha).2.2)
      · split at hp
        · exact promisesKept_true all hsent (List.mem_cons_of_mem _ hq) p hp hk
        · cases hp
      · exact facts_true known he hold hcl p hp hk
    have goal := is_app.1 ((is_iff he).2 goal)
    have henv := congr (congrArg Prod.mk (State.run_data hst)) (congrArg (·, PUnit.unit) (State.run_ownPast hst))
    have goal := (congrArg (fun q => (run r.holds q).toBool = true) henv).mp goal
    exact absurd (goal.symm.trans hf) (by simp)

/-! ## The clock -/

private theorem run_ofOwn {ctx : List Ty} {e : Env Run ctx} {st : Term ctx (StateTy ts s.data s.event)}
    (h : run st e = v.value) : ∀ a : Option ts.One, run (ofOwn st a) e =
      .bag ((v.about a).map (·.val))
  | none => run_field (k := 2) h rfl
  | some t => by
      have : run (Term.history (State.past st) t) e = .bag ((v.sent.filter (·.topic == t)).map (·.toTimed.val)) :=
        run_field (State.run_past h) (by simp)
      refine this.trans ?_
      exact congrArg Val.bag ((List.map_map (l := v.sent.filter (·.topic == t))
        (f := fun x : Entry ts => x.toTimed) (g := Timed.val)).symm)

theorem tick_kept (known : Known kept s around v) (hc : can v (.clock (s := s)) = true) {t : Target}
    (was : t ∉ brokenNow s v)
    {stated} (shown : AllTrue kept (tick (s := s) around stated) t) : t ∉ broken s v .clock := by
  have wait : mayWait s v 1 = true := hc
  simp only [mayWait, List.all_eq_true, List.mem_append, List.mem_flatMap, decide_eq_true_eq] at wait
  have he := baseEnv_has known.fits
  have hst : run (baseState s) (baseEnv v) = v.value := rfl
  have hsent := State.run_sent hst
  have hcl := base_at (s := s) (v := v)
  have given : ∀ p, p ∈ waited (s := s) ++ (baseFacts s around).map (·.ren fun v => v) → p.of kept →
      run p.says (baseEnv v) = .b true := fun p hp hk => by
    refine (is_iff he).1 ?_
    rcases List.mem_append.1 hp with hp | hp
    rotate_left
    · obtain ⟨p, hm, rfl⟩ := List.mem_map.1 hp
      exact (is_ren fun _ => rfl).2 (facts_true known he hst hcl p hm hk)
    refine inEveryRun_true (fun p hp => ?_) p hp hk
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨i, hi, hp⟩ := List.mem_flatMap.1 hp
      refine (is_heardBy hsent hcl.now true i).2 (fun n hn a ha hta => ?_) p hp
      refine Classical.or_iff_not_imp_left.2 fun hno => ?_
      refine wait _ (.inl ⟨i, hi, ?_⟩)
      simp only [lastArrivals, hn, List.mem_map, List.mem_filter]
      exact ⟨a, ⟨ha, by simp [hta, hno]⟩, rfl⟩
    · obtain ⟨i, hi, hp⟩ := List.mem_flatMap.1 hp
      exact (is_rowsBy he (State.run_data hst) hcl.now true).2 (fun x hx => wait x (.inr ⟨i, hi, hx⟩)) p hp
  intro ht
  simp only [broken, brokenByWaiting, List.mem_append] at ht
  rcases ht with ht | ht | ht
  · have b : tooLate s (v.wait 1) = [] := by
      simp only [tooLate, List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false,
        List.all_eq_true, decide_eq_true_eq]
      exact fun i hi x hx => wait x (.inr ⟨i, hi, hx⟩)
    change t ∈ (fail s.always (v.data, v.ownPast, ())).map _ ++ tooLate s (v.wait 1) at ht
    rw [b, List.append_nil] at ht
    exact was (List.mem_append_left _ ht)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
    obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem, unmetOf, unmet, List.mem_filter,
      Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at hn
    obtain ⟨m, hm, ⟨n, hdue, h1, h2⟩, hdone⟩ := hn
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
    obtain ⟨ha, hta⟩ := List.mem_filter.1 ha
    have hn : n = v.now := by change v.now ≤ n at h1; change n < v.now + 1 at h2; omega
    subst hn
    have goal := (is_iff he).2 (shown _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)) rfl (baseEnv v) he given)
    have goal := (is_eachDue he hsent).1 goal a ha (beq_iff_eq.1 hta) _ hdue
    have hw : ∀ {u : Ty} (x : Term (base s).tys u), run (x.wk2 (u := .instant) (w := EntryTy (ts.message d.after)))
        (.n v.now, a.val v.heard, baseEnv v) = run x (baseEnv v) := fun x => run_wk.trans run_wk
    have goal := is_app.1 (is_imp.1 goal ((is_same_instant rfl ((hw _).trans hcl.now)).2 rfl))
    have h1 : run (message (Term.v1 (u := EntryTy (ts.message d.after)) (t := .instant) (ctx := (base s).tys)))
      (.n v.now, a.val v.heard, baseEnv v) = a.message := run_message rfl
    have henv := congr (congrArg Prod.mk h1) (congrArg (·, PUnit.unit) ((hw _).trans (State.run_past hst)))
    have goal := (congrArg (fun q => (run d.done q).toBool = true) henv).mp goal
    exact absurd (hdone.symm.trans goal) (by simp)
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 ht
    obtain ⟨hd, hn⟩ := List.mem_filter.1 hd
    simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem, unmet, List.mem_filter,
      Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at hn
    obtain ⟨m, hm, ⟨n, hdue, h1, h2⟩, hdone⟩ := hn
    have hn : n = v.now := by omega
    subst hn
    have goal := (is_iff he).2 (shown _ (List.mem_append_right _ (List.mem_map.2 ⟨d, hd, rfl⟩)) rfl (baseEnv v) he given)
    have hbag := run_ofOwn hst d.after
    have hin : m.val ∈ (run (ofOwn (baseState s) d.after) (baseEnv v)).items := by
      rw [hbag]; exact List.mem_map.2 ⟨m, hm, rfl⟩
    have hv := items_has (run_has (ofOwn _ d.after) he) _ hin
    have goal := is_allOf.1 goal _ hin
    have goal := (is_ifSome (ctx := .timed (ts.orEvents s.event d.after) :: (base s).tys) (e := (m.val, baseEnv v)) ⟨hv, he⟩).1 goal
    rw [show run (d.due.app (Term.args2 (Term.message Term.v0) (Term.sentAt Term.v0)))
      (ctx := .timed (ts.orEvents s.event d.after) :: (base s).tys) (m.val, baseEnv v) = run d.due (m.message, .n m.time, ()) from run_app] at goal
    obtain ⟨k, hk, hmax⟩ := Option.map_eq_some_iff.1 hdue
    rw [hk] at goal
    have hw : ∀ {u : Ty} (x : Term (base s).tys u), run (x.wk2 (u := .instant) (w := .timed (ts.orEvents s.event d.after)))
        (.n k, m.val, baseEnv v) = run x (baseEnv v) := fun x => run_wk.trans run_wk
    have goal := is_app.1 (is_imp.1 goal ((is_same_instant (run_latest rfl rfl) ((hw _).trans hcl.now)).2 hmax))
    have henv := congrArg (fun q => (m.message, q, PUnit.unit)) ((hw _).trans (State.run_ownPast hst))
    have goal := (congrArg (fun q => (run d.done q).toBool = true) henv).mp goal
    exact absurd (hdone.symm.trans goal) (by simp)

end Tazuna.Questions
