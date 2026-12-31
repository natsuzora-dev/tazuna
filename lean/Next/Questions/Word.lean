import Next.Questions.Named

/-! **Whether a company outside can keep its word.** It has no code, so tazuna looks for a message that it
could send as a deadline is due: one made of what is at hand. One question for each deadline asks whether,
whatever was said before, one of these messages keeps its promises, settles what is owed, and leaves
nothing that was settled unsettled. Where they are true, so is `CanKeepWord`. Where one is open, a state was
found in which none of these messages will do; another may, and then a spec has to make it plainer. -/

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning Tazuna.Ask

variable {ts : Topics} {ctx : List Ty}

/-! ## What is at hand -/

/-- Terms of any types. -/
abbrev Pool (ctx : List Ty) : Type := List ((t : Ty) × Term ctx t)

def Pool.ren {ctx' : List Ty} (p : Pool ctx) (r : Ren ctx ctx') : Pool ctx' := p.map fun ⟨t, x⟩ => ⟨t, x.ren r⟩

def Pool.of (p : Pool ctx) (t : Ty) : List (Term ctx t) :=
  p.filterMap fun ⟨u, x⟩ => if h : u = t then some (h ▸ x) else none

/-- What is asked once the parts of a value have names. -/
abbrev Ask (ctx : List Ty) : Type := {ctx' : List Ty} → Ren ctx ctx' → Pool ctx' → Term ctx' .bool

/-- Whether a value of these fields can be counted up. -/
def counts : Fields → Bool
  | .nil => false
  | .cons _ t r => t == .int || counts r

/-- The same fields, each number one more. -/
def countedUp : (fs : Fields) → Ren fs.tys ctx → Terms ctx fs.tys
  | .nil, _ => .nil
  | .cons _ t r, f => .cons (if h : t = .int then h ▸ Term.add (h ▸ .var (f (t := t) .here)) (.int 1) else .var (f .here))
      (countedUp r fun v => f (.there v))

mutual

/-- Takes a value apart, down to what is no custom type, and gives all its parts; and of what holds numbers
also the same with each of them one more, since messages are often counted. -/
def opened : {ctx : List Ty} → (t : Ty) → Term ctx t → Ask ctx → Term ctx .bool
  | _, .data n cs, x, k =>
      .case x (openedArms cs (fun i _ h xs => ⟨.data n cs, .con i h xs⟩) fun r pool => k r (⟨_, x.ren r⟩ :: pool))
  | _, .atom a, x, k => k (fun v => v) [⟨.atom a, x⟩]
  | _, .list a, x, k => k (fun v => v) [⟨.list a, x⟩]
  | _, .table a b, x, k => k (fun v => v) [⟨.table a b, x⟩]
  | _, .bag a, x, k => k (fun v => v) [⟨.bag a, x⟩]

def openedArms : {ctx : List Ty} → (cs : Ctors) →
    ({ctx' : List Ty} → (i : Nat) → (fs : Fields) → cs.at? i = some fs → Terms ctx' fs.tys → (t : Ty) × Term ctx' t) →
    Ask ctx → Branches ctx cs .bool
  | _, .nil, _, _ => .nil
  | _, .cons _ fs r, mk, k =>
      .cons (openedFields fs Ren.front fun q pool => k (fun v => q (Ren.skip fs.tys v))
          (pool ++ if counts fs then [mk 0 fs rfl (countedUp fs fun v => q (Ren.front v))] else []))
        (openedArms r (fun i fs h xs => mk (i + 1) fs h xs) k)

def openedFields : {ctx : List Ty} → (fs : Fields) → Ren fs.tys ctx → Ask ctx → Term ctx .bool
  | _, .nil, _, k => k (fun v => v) []
  | _, .cons _ t r, f, k =>
      opened t (.var (f (t := t) .here)) fun q pool =>
        openedFields r (fun v => q (f (.there v))) fun q' pool' => k (fun v => q' (q v)) (pool.ren q' ++ pool')

end

private def orElse {α : Type} (a b : List α) : List α := if a.isEmpty then b else a

mutual

/-- Values of a type, made of what is at hand: those of the type itself where there are any, and else one of
each constructor, of such values again. A number may also be one more than one at hand: messages are often
counted. -/
def made (p : Pool ctx) (now : Term ctx .instant) (fresh : Term ctx .fresh) : (t : Ty) → List (Term ctx t)
  | .atom .int => orElse (p.of .int ++ (p.of .int).map (Term.add · (.int 1))) [.int 0]
  | .atom a => orElse (p.of (.atom a)) (match a with
      | .bool => [.bool true, .bool false]
      | .int => [.int 0]
      | .str => [.str str!""]
      | .id => [Term.op (.newId str!"new") (Term.args1 fresh)]
      | .instant => [now]
      | .duration => [Term.op .durationMilliseconds (Term.args1 (.int 0))]
      | .date => [Term.op .dateFromEpochDay (Term.args1 (.int 0))]
      | .fresh => [fresh])
  | .data n cs => orElse (p.of (.data n cs)) ((madeCtors p now fresh cs).map fun ⟨k, _, h, xs⟩ => .con k h xs)
  | .list a => orElse (p.of (.list a)) [Term.op (.listNil a) .nil]
  | .table a b => orElse (p.of (.table a b))
      (if hk : a.simple = true then [Term.op (.tableNew a b hk) .nil] else [])
  | .bag a => orElse (p.of (.bag a)) [Term.op (.bagFromList a) (Term.args1 (Term.op (.listNil a) .nil))]

def madeCtors (p : Pool ctx) (now : Term ctx .instant) (fresh : Term ctx .fresh) :
    (cs : Ctors) → List ((k : Nat) × (fs : Fields) × (_ : cs.at? k = some fs) ×' Terms ctx fs.tys)
  | .nil => []
  | .cons _ fs r => (madeFields p now fresh fs).map (fun xs => ⟨0, fs, rfl, xs⟩) ++
      (madeCtors p now fresh r).map fun ⟨k, fs, h, xs⟩ => ⟨k + 1, fs, h, xs⟩

def madeFields (p : Pool ctx) (now : Term ctx .instant) (fresh : Term ctx .fresh) :
    (fs : Fields) → List (Terms ctx fs.tys)
  | .nil => [.nil]
  | .cons _ t r => (made p now fresh t).flatMap fun x => (madeFields p now fresh r).map (.cons x)

end

/-! ## One message -/

/-- All that was sent, as a rule is given it. -/
def allSent (sent : Term ctx (EntriesTy ts)) : Term ctx (.past ts) := State.pastWhere sent fun _ => .bool true

/-- A message of this party on this topic will do now. -/
def willDo (p : Party ts) (outside : List (Party ts)) (d : Deadline ts)
    (entry : Term ctx (EntryTy (ts.message d.after))) (sent : Term ctx (EntriesTy ts)) (now : Term ctx .instant)
    (t : ts.One) (m : Term ctx (ts.message t)) : Term ctx .bool :=
  let past := allSent sent
  let next := andNow past now [⟨t, true, Term.op (.bagFromList (ts.message t)) (Term.args1 (Term.listOf [m]))⟩]
  Term.all ((p.sends.flatMap fun x => if h : x.topic = t then
      x.promises.map fun r => r.holds.app (Term.args3 (cast (by rw [h]) m) now past) else []) ++
    [d.done.app (Term.args2 (message entry) next)] ++
    outside.flatMap fun q => q.deadlines.flatMap fun d' =>
      eachDue sent d' (Term.imp (Term.same Term.v0 now.wk2)
        (Term.imp (d'.done.app (Term.args2 (message Term.v1) past.wk2))
          (d'.done.app (Term.args2 (message Term.v1) next.wk2)))) ::
      if h : d'.after = t then
        let m : Term ctx (ts.message d'.after) := cast (by rw [h]) m
        [ifSome (d'.due.app (Term.args2 m now)) (Term.imp (notAfter Term.v0 now.wk)
          (d'.done.app (Term.args2 m next)).wk) (.bool true)]
      else [])

/-- One of these holds. -/
def oneOf (ps : List (Term ctx .bool)) : Term ctx .bool := ps.foldr Term.or (.bool false)

/-! ## The questions -/

/-- What is not known as a deadline is due. -/
abbrev owed (ts : Topics) (d : Deadline ts) : Unknowns :=
  [("entry", EntryTy (ts.message d.after)), ("sent", EntriesTy ts), ("now", .instant), ("step", .int), ("fresh", .fresh)]

def owedClock (d : Deadline ts) : Clock (owed ts d).tys := ⟨Term.v2, Term.v3, Term.v4⟩
def owedSent (d : Deadline ts) : Term (owed ts d).tys (EntriesTy ts) := Term.v1
def owedEntry (d : Deadline ts) : Term (owed ts d).tys (EntryTy (ts.message d.after)) := Term.v0

/-- What is known then: it was sent, it is due now and is not settled, and all kept their word so far. -/
def owedGiven (peers : List (Peer ts)) (d : Deadline ts) : List (Given (owed ts d).tys) :=
  inEveryRun ([ Term.anyOf (on (owedSent d) d.after) (Term.same Term.v0 (owedEntry d).wk)
  , ifSome (d.due.app (Term.args2 (message (owedEntry d)) (sentAt (owedEntry d))))
      (Term.same (latest Term.v0 (sentAt (owedEntry d).wk)) (owedClock d).now.wk) (.bool false)
  , Term.not (d.done.app (Term.args2 (message (owedEntry d)) (allSent (owedSent d)))) ] ++
    (List.finRange ts.length).flatMap fun t => noneNew [str!"new"] (owedClock d).fresh (on (owedSent d) t)) ++
  factsShared {} peers (owedSent d) (owedClock d)

/-- For each deadline of the party: there is something that it can say. -/
def wordQuestions (p : Peer ts) (outside : List (Party ts)) (peers : List (Peer ts)) : List Question :=
  p.party.deadlines.map fun d =>
    { cause := .answers p.party.name, rule := ⟨p.who, .deadline d.name⟩, basis := { us := owed ts d, given := .mk fun _ => owedGiven peers d }
      later := fun _ => opened (ts.message d.after) (message (owedEntry d)) fun r pool =>
        oneOf (((p.party.sends.map (·.topic)).eraseDups).flatMap fun t =>
          (made pool ((owedClock d).now.ren r) ((owedClock d).fresh.ren r) (ts.message t)).map
            (willDo p.party outside d ((owedEntry d).ren r) ((owedSent d).ren r) ((owedClock d).now.ren r) t)) }

/-- The questions about every company outside of the spec. -/
def wordsOf (spec : Spec) : List Question :=
  (outsidePeers spec).flatMap fun x => wordQuestions x spec.outside (everyone spec)

/-! ## They are enough -/

/-- What is asked of the parts holds of them, wherever they stand. -/
private def AsksAt (n : Int) (e : Env Run ctx) (k : Ask ctx) : Prop :=
  ∃ (ctx' : List Ty) (r : Ren ctx ctx') (pool : Pool ctx') (e' : Env Run ctx'),
    EnvFits n e' ∧ Follows r e e' ∧ (k r pool).Is e'

private theorem fits_append {n : Int} {bs : List Ty} {x : Env Run bs} {e : Env Run ctx} (hx : EnvFits n x)
    (he : EnvFits n e) : EnvFits n (Env.append x e) := ⟨EnvHas.append hx.has he.has, EnvOld.append hx.old he.old⟩

mutual

private theorem opened_is : ∀ {ctx : List Ty} (t : Ty) (x : Term ctx t) (k : Ask ctx) {n : Int} {e : Env Run ctx},
    EnvFits n e → (opened t x k).Is e → AsksAt n e k
  | _, .data dn cs, x, k, n, e, he, h => by
      have hf := run_fits x he
      obtain ⟨i, xs, hv, hc⟩ := has_data hf.has
      obtain ⟨fs, hk⟩ := at?_of_lt (hasCtors_lt hc)
      have hxs := (hasCtors_at hk).1 hc
      have hold : Val.oldFields n fs xs = true := by
        have := hf.old
        rw [hv, Val.old, oldCtor_at hk] at this; exact this
      unfold opened at h
      change (Domain.case (V := Run) (run x e) _).toBool = true at h
      rw [hv, run_case hk] at h
      obtain ⟨ctx', r, pool, e', h1, h2, h3⟩ := arms_is cs _ _ he hk (xs := Run.fill fs xs)
        ⟨has_fill hxs, old_fill hxs hold⟩ h
      exact ⟨ctx', r, _, e', h1, h2, h3⟩
  | _, .atom _, _, _, _, e, he, h | _, .list _, _, _, _, e, he, h | _, .table _ _, _, _, _, e, he, h
  | _, .bag _, _, _, _, e, he, h => ⟨_, fun v => v, _, e, he, fun _ => rfl, h⟩

private theorem arms_is : ∀ {ctx : List Ty} (cs : Ctors) (mk) (k : Ask ctx) {n : Int} {e : Env Run ctx}, EnvFits n e →
    ∀ {i : Nat} {fs : Fields} (hk : cs.at? i = some fs) {xs : Env Run fs.tys}, EnvFits n xs →
    (evalArm (V := Run) (openedArms cs mk k) () e i hk xs).toBool = true → AsksAt n e k
  | _, .cons _ fs r, _, k, n, e, he, 0, _, rfl, xs, hx, h => by
      unfold openedArms at h
      rw [evalArm, Env.appendFields_eq] at h
      obtain ⟨ctx', q, pool, e', h1, h2, h3⟩ := fields_is fs _ _ (fits_append hx he) h
      exact ⟨ctx', _, _, e', h1, fun v => (h2 _).trans (follows_skip xs v), h3⟩
  | _, .cons _ _ r, _, k, n, e, he, i + 1, _, hk, xs, hx, h => arms_is r _ k he (i := i) hk hx h

private theorem fields_is : ∀ {ctx : List Ty} (fs : Fields) (f : Ren fs.tys ctx) (k : Ask ctx) {n : Int}
    {e : Env Run ctx}, EnvFits n e → (openedFields fs f k).Is e → AsksAt n e k
  | _, .nil, _, _, _, e, he, h => ⟨_, fun v => v, _, e, he, fun _ => rfl, h⟩
  | _, .cons _ t r, f, k, n, e, he, h => by
      obtain ⟨c1, q, pool, e1, h1, h2, h3⟩ := opened_is t _ _ he h
      obtain ⟨c2, q', pool', e2, h4, h5, h6⟩ := fields_is r _ _ h1 h3
      exact ⟨c2, _, _, e2, h4, fun v => (h5 _).trans (h2 v), h6⟩

end

private theorem is_oneOf {e : Env Run ctx} : ∀ {ps : List (Term ctx .bool)}, (oneOf ps).Is e → ∃ p, p ∈ ps ∧ p.Is e
  | [], h => absurd (show false = true from h) (by decide)
  | p :: ps, h => by
      rcases is_or.1 h with h | h
      · exact ⟨p, by simp, h⟩
      · obtain ⟨q, hq, h⟩ := is_oneOf h; exact ⟨q, by simp [hq], h⟩

/-- What a due time that is now is, where it is read from a state. -/
private theorem due_is {m : Ty} {due : Term [m, .instant] (.opt .instant)} {a : Timed} {n k : Int}
    (h : instantOf (run due (a.message, .n a.time, ())) = some k) : dueTime due a = some n ↔ max k a.time = n := by
  unfold dueTime; rw [h]; simp

private theorem willDo_is {p : Party ts} {outside : List (Party ts)} {d : Deadline ts} {sh : Shared ts}
    {heard : Std.HashSet (Key ts)} {e : Env Run ctx} (he : EnvFits (sh.step + 1) e)
    {entry : Term ctx (EntryTy (ts.message d.after))} {sent : Term ctx (EntriesTy ts)} {now : Term ctx .instant}
    {a : Entry ts} (hent : run entry e = a.val heard) (hs : run sent e = entriesVal heard sh.sent)
    (hn : run now e = .n sh.now) (known : ∀ b, b ∈ sh.sent → b.step < sh.step) {t : ts.One}
    (ht : p.sends.any (·.topic == t) = true) {m : Term ctx (ts.message t)}
    (h : (willDo p outside d entry sent now t m).Is e) :
    canSay p sh [(t, run m e)] = true ∧ brokenBySaying p sh [(t, run m e)] = [] ∧
      holds d.done (a.message, asPast (sh.say [(t, run m e)]).sent, ()) = true ∧
      ∀ q, q ∈ outside → ∀ d', d' ∈ q.deadlines → ∀ b, b ∈ unmetOf d' (sh.say [(t, run m e)]) 1 →
        b ∈ unmetOf d' sh 1 := by
  let x : Entry ts := { message := run m e, time := sh.now, topic := t, step := sh.step, nth := 0 }
  have hsay : (sh.say [(t, run m e)]).sent = x :: sh.sent := rfl
  have hpast : run (allSent sent) e = asPast sh.sent := by
    refine (State.run_pastWhere (p := fun _ => true) hs fun _ => rfl).trans ?_
    rw [List.filter_eq_self.2 fun _ _ => rfl]
  let new : Source ts ctx := ⟨t, true, Term.op (.bagFromList (ts.message t)) (Term.args1 (Term.listOf [m]))⟩
  have hnext : run (andNow (allSent sent) now [new]) e = asPast (x :: sh.sent) := run_andNow hpast hn rfl
  have h := is_all.1 h
  have hbefore : x.before (x :: sh.sent) = sh.sent := by
    unfold Entry.before
    rw [List.filter_cons_of_neg (by simp), List.filter_eq_self.2]
    intro b hb
    have := known b hb
    have ne : b.key ≠ x.key := fun hk => by
      have : b.step = x.step := congrArg (·.2.1) hk
      change b.step = sh.step at this; omega
    simp only [bne_iff_ne.2 ne, Bool.and_true, decide_eq_true_eq]
    change b.step ≤ sh.step; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [canSay, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    have := run_fits m he
    exact ⟨⟨ht, belongs_iff.2 this.has⟩, this.old⟩
  · refine List.eq_nil_iff_forall_not_mem.2 fun u hu => ?_
    simp only [brokenBySaying, brokenPromises, List.mem_flatMap, List.mem_filter, beq_iff_eq, List.mem_map, fail] at hu
    obtain ⟨y, hy, s, ⟨hs', hst⟩, _, ⟨r, ⟨hr, hf⟩, _⟩, _⟩ := hu
    obtain rfl : y = x := by simpa [Shared.leaving] using hy
    have hst : s.topic = t := hst
    subst hst
    have one := h _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨s, hs', by
      rw [dite_eq_left rfl]; exact List.mem_map.2 ⟨r, hr, rfl⟩⟩)))
    have one := is_app.1 one
    have one : holds r.holds (run m e, .n sh.now, asPast sh.sent, ()) = true := by
      rw [← hn, ← hpast]; exact one
    have hb : asPast (x.before (sh.say [(s.topic, run m e)]).sent) = asPast sh.sent := by rw [hsay, hbefore]
    rw [hb] at hf
    change (!holds r.holds (run m e, .n sh.now, asPast sh.sent, ())) = true at hf
    rw [one] at hf; cases hf
  · have one := is_app.1 (h _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton.2 rfl))))
    rw [hsay]
    change (run d.done (run (message entry) e, run (andNow (allSent sent) now [new]) e, PUnit.unit)).toBool = true at one
    rw [run_message hent, hnext] at one; exact one
  · intro q hq d' hd' b hb
    simp only [unmetOf, unmet, List.mem_filter, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hb ⊢
    obtain ⟨hb, ⟨k, hk, h1, h2⟩, hdone⟩ := hb
    have hk' : k = sh.now := by change sh.now ≤ k at h1; change k < sh.now + 1 at h2; omega
    subst hk'
    have each := fun g hg => h g (List.mem_append_right _ (List.mem_flatMap.2 ⟨q, hq, List.mem_flatMap.2 ⟨d', hd', hg⟩⟩))
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    obtain ⟨hc, htc⟩ := List.mem_filter.1 hc
    rw [hsay] at hc hdone
    rcases List.mem_cons.1 hc with rfl | hc
    · /- the message itself is settled where it is due now -/
      exfalso
      have htc : t = d'.after := beq_iff_eq.1 htc
      subst htc
      have one := each _ (List.mem_cons_of_mem _ (by rw [dite_eq_left rfl]; exact List.mem_singleton.2 rfl))
      simp only [cast_eq] at one
      have one := (is_ifSome he.has).1 one
      rw [show run (d'.due.app (Term.args2 m now)) e = run d'.due (run m e, .n sh.now, ()) from
        run_app.trans (by change run d'.due (run m e, run now e, ()) = _; rw [hn])] at one
      obtain ⟨j, hj, hmax⟩ := Option.map_eq_some_iff.1 hk
      have hj : instantOf (run d'.due (run m e, .n sh.now, ())) = some j := hj
      rw [hj] at one
      have hmax : max j sh.now = sh.now := hmax
      have one := is_imp.1 one ((is_notAfter rfl (run_wk.trans hn)).2 (by omega))
      have one := is_app.1 ((is_ren (Follows.there e _)).1 one)
      change (run d'.done (run m e, run (andNow (allSent sent) now [new]) e, PUnit.unit)).toBool = true at one
      rw [hnext] at one
      exact absurd (hdone.symm.trans one) (by simp)
    · refine ⟨List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, htc⟩, rfl⟩, ⟨sh.now, hk, h1, h2⟩, ?_⟩
      refine Bool.eq_false_iff.2 fun was => ?_
      have one := (is_eachDue he.has hs).1 (each _ (List.mem_cons_self ..)) c hc (beq_iff_eq.1 htc) _ hk
      have hw : ∀ {u : Ty} (x : Term ctx u), run (x.wk2 (u := .instant) (w := EntryTy (ts.message d'.after)))
          (.n sh.now, c.val heard, e) = run x e := fun x => run_wk.trans run_wk
      have hm : run (message (Term.v1 (u := EntryTy (ts.message d'.after)) (t := .instant) (ctx := ctx)))
        (.n sh.now, c.val heard, e) = c.message := run_message rfl
      have one := is_imp.1 (is_imp.1 one ((is_same_instant rfl ((hw _).trans hn)).2 rfl)) (is_app.2 (by
        have henv := congr (congrArg Prod.mk hm) (congrArg (·, PUnit.unit) ((hw _).trans hpast))
        exact (congrArg (fun q => (run d'.done q).toBool = true) henv).mpr was))
      have one := is_app.1 one
      have henv := congr (congrArg Prod.mk hm) (congrArg (·, PUnit.unit) ((hw _).trans hnext))
      have one := (congrArg (fun q => (run d'.done q).toBool = true) henv).mp one
      exact absurd (hdone.symm.trans one) (by simp)

/-- In a run of parties that keep their word, what is known of what was sent holds. -/
theorem shared_known {peers : List (Peer ts)} {sh : Shared ts} (h : SharedReached (peers.map (·.party)) sh) :
    SharedKnown (fun _ => True) peers sh := by
  induction h with
  | start now => exact .start _ now
  | say _ hp can kept ih =>
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact ih.say hq can fun t _ ht => by rw [kept] at ht; cases ht
  | clock _ met ih =>
    exact ih.wait fun q hq t _ ht => by rw [met _ (List.mem_map.2 ⟨q, hq, rfl⟩)] at ht; cases ht

private theorem bags_fields {n : Int} : ∀ (ts : Topics) {f : ts.One → Val},
    (∀ t, (f t).Fits n (.bag (EntryTy (ts.message t)))) →
    Val.HasFields (entryBags ts) ((List.finRange ts.length).map f) ∧
      Val.oldFields n (entryBags ts) ((List.finRange ts.length).map f) = true
  | [], _, _ => by simp [entryBags, Val.HasFields, Val.oldFields]
  | _ :: ts, f, h => by
      simp only [List.length_cons, List.finRange_succ, List.map_cons, List.map_map, entryBags, Val.HasFields,
        Val.oldFields, Bool.and_eq_true]
      have rest := bags_fields ts fun t => h t.succ
      exact ⟨⟨(h ⟨0, Nat.succ_pos _⟩).has, rest.1⟩, (h ⟨0, Nat.succ_pos _⟩).old, rest.2⟩

private theorem bags_fit {n : Int} {f : ts.One → Val} (h : ∀ t, (f t).Fits n (.bag (EntryTy (ts.message t)))) :
    (Val.con 0 ((List.finRange ts.length).map f)).Fits n (EntriesTy ts) := by
  have := bags_fields ts h
  exact ⟨by simpa only [Val.Has, Val.HasCtors] using this.1, by simpa only [Val.old, Val.oldCtor] using this.2⟩

/-- **A deadline of a company outside can be met** in the instant when it is due, where the question about it
is true of rules that were not broken before: there is something that the company can say, with its promises
kept, that settles it and leaves nothing newly unmet. -/
theorem can_settle {kept : RuleOf → Prop} {p : Peer ts} {outside : List (Party ts)} {peers : List (Peer ts)}
    {sh : Shared ts} (known : SharedKnown kept peers sh) {d : Deadline ts} (hd : d ∈ p.party.deadlines)
    (shown : Shown kept (wordQuestions p outside peers) (.deadline d.name)) {x : Timed} (hx : x ∈ unmetOf d sh 1) :
    ∃ messages, canSay p.party sh messages = true ∧ brokenBySaying p.party sh messages = [] ∧
      x ∉ unmetOf d (sh.say messages) 1 ∧
      ∀ q, q ∈ outside → ∀ d', d' ∈ q.deadlines →
        ∀ e', e' ∈ unmetOf d' (sh.say messages) 1 → e' ∈ unmetOf d' sh 1 := by
  have hx' := hx
  simp only [unmetOf, unmet, List.mem_filter, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq,
    Bool.not_eq_true'] at hx
  obtain ⟨hx, ⟨k, hdue, h1, h2⟩, hdone⟩ := hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  obtain ⟨ha, hta⟩ := List.mem_filter.1 ha
  have hta := beq_iff_eq.1 hta
  have hk : k = sh.now := by change sh.now ≤ k at h1; change k < sh.now + 1 at h2; omega
  subst hk
  let heard : Std.HashSet (Key ts) := {}
  let e : Env Run (owed ts d).tys := (a.val heard, entriesVal heard sh.sent, .n sh.now, .n sh.step, .n sh.step, PUnit.unit)
  have hsent : run (owedSent d) e = entriesVal heard sh.sent := rfl
  have hent : run (owedEntry d) e = a.val heard := rfl
  have hcl : (owedClock d).At e sh := ⟨rfl, rfl, rfl⟩
  have entryFits : ∀ b, b ∈ sh.sent → (b.val heard).Fits sh.step (EntryTy (ts.message b.topic)) := fun b hb => by
    have := (known.fits b hb).1
    exact ⟨by simpa [Entry.val, Val.Has, Val.HasCtors, Val.HasFields] using this.has,
      by simpa [Entry.val, Val.old, Val.oldCtor, Val.oldFields] using this.old⟩
  have he : EnvFits (sh.step + 1) e := by
    refine .cons ((hta ▸ entryFits a ha).mono (by omega)) (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))
    · exact bags_fit fun t => ⟨by
          rw [Val.Has]; intro y hy
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
          obtain ⟨hb, htb⟩ := List.mem_filter.1 hb
          exact beq_iff_eq.1 htb ▸ (entryFits b hb).has, by
          rw [Val.old]; refine List.all_eq_true.2 fun y hy => ?_
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
          obtain ⟨hb, htb⟩ := List.mem_filter.1 hb
          exact old_mono (by omega) (beq_iff_eq.1 htb ▸ (entryFits b hb).old)⟩
    · exact ⟨by simp [Val.Has], by simp [Val.old]⟩
    · exact ⟨by simp [Val.Has], by simp [Val.old]⟩
    · exact ⟨by simp [Val.Has], by simp [Val.old]; omega⟩
  have goal := shown _ (List.mem_map.2 ⟨d, hd, rfl⟩) rfl e he.has fun q hq hk => by
    refine (is_iff he.has).1 ?_
    rcases List.mem_append.1 hq with hq | hq
    rotate_left
    · exact factsShared_true known he.has hsent hcl q hq hk
    refine inEveryRun_true (fun q hq => ?_) q hq hk
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (rfl | rfl | rfl) | hq
    · refine (is_someOn hsent).2 ⟨a, ha, hta, is_same.2 ?_⟩
      exact eqvAt_refl (hta ▸ (entryFits a ha).has)
    · refine (is_ifSome he.has).2 ?_
      rw [show run (d.due.app (Term.args2 (message (owedEntry d)) (sentAt (owedEntry d)))) e =
        run d.due (a.message, .n a.time, ()) from run_app]
      obtain ⟨j, hj, hmax⟩ := Option.map_eq_some_iff.1 hdue
      rw [hj]
      exact (is_same_instant (run_latest rfl (run_sentAt (run_wk.trans hent))) (run_wk.trans hcl.now)).2 hmax
    · refine is_not.2 fun h => ?_
      have h := is_app.1 h
      have hp : run (allSent (owedSent d)) e = asPast sh.sent := by
        refine (State.run_pastWhere (p := fun _ => true) hsent fun _ => rfl).trans ?_
        rw [List.filter_eq_self.2 fun _ _ => rfl]
      change (run d.done (run (message (owedEntry d)) e, run (allSent (owedSent d)) e, PUnit.unit)).toBool = true at h
      rw [run_message hent, hp] at h
      exact absurd (hdone.symm.trans h) (by simp)
    · obtain ⟨t, _, hq⟩ := List.mem_flatMap.1 hq
      refine is_noneNew he.has hcl.fresh ⟨run_has _ he.has, ?_⟩ q hq
      rw [run_on hsent, Val.old]
      refine List.all_eq_true.2 fun x hx => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hb, htb⟩ := List.mem_filter.1 hb
      exact beq_iff_eq.1 htb ▸ (entryFits b hb).old
  obtain ⟨ctx', r, pool, e', he', hf, hdo⟩ := opened_is _ _ _ he ((is_iff he.has).2 goal)
  obtain ⟨c, hc, hdo⟩ := is_oneOf hdo
  obtain ⟨t, ht, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨m, _, rfl⟩ := List.mem_map.1 hc
  have ht : p.party.sends.any (·.topic == t) = true := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 ht)
    exact List.any_eq_true.2 ⟨s, hs, by simp⟩
  obtain ⟨w1, w2, w3, w4⟩ := willDo_is (sh := sh) (heard := heard) he' ((run_ren hf _).trans hent)
    ((run_ren hf _).trans hsent) ((run_ren hf _).trans hcl.now) (fun b hb => (known.fits b hb).2.2) ht hdo
  refine ⟨_, w1, w2, fun hu => ?_, w4⟩
  simp only [unmetOf, unmet, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hu
  exact absurd (hu.2.2.symm.trans w3) (by simp)

/-- **A company outside can keep its word** where the questions about it are true. -/
theorem word_kept {p : Peer ts} {outside : List (Party ts)} {peers : List (Peer ts)}
    (all : ∀ q, q ∈ wordQuestions p outside peers → q.True) : CanKeepWord p.party outside (peers.map (·.party)) :=
  fun _ hsh _ hd _ hx => can_settle (shared_known hsh) hd (fun q hq _ e he hp =>
    all q hq e he fun g hg => hp g hg fun _ _ => trivial) hx

theorem words_named {p : Peer ts} {outside : List (Party ts)} {peers : List (Peer ts)} :
    ∀ q, q ∈ wordQuestions p outside peers → q.us.Named := fun q hq => by
  obtain ⟨d, _, rfl⟩ := List.mem_map.1 hq
  refine named_of (?_ : ["entry", "sent", "now", "step", "fresh"].Nodup)
    (?_ : ∀ n, n ∈ ["entry", "sent", "now", "step", "fresh"] → n ∈ allNames) <;> decide

/-- **A spec is right** where nothing is broken at a start, and all questions are true: of each service,
and of each company outside. -/
theorem right_of_all {spec : Spec}
    (start : ∀ i : Fin spec.services.length, brokenStart spec.services[i] = [])
    (services : ∀ i, ∀ q, q ∈ questionsOf spec i → q.True) (words : ∀ q, q ∈ wordsOf spec → q.True) :
    Right spec :=
  right_of_questions start services fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := word_kept fun q hq => words q (List.mem_flatMap.2
      ⟨⟨spec.externals[i].toParty, .outside i⟩, List.mem_map.2 ⟨⟨i, hi⟩, List.mem_finRange _, rfl⟩, hq⟩)
    have all : (everyone spec).map (·.party) = spec.parties := by
      rw [everyone, List.map_append, outsidePeers_parties, List.map_map, Spec.parties]
      exact congrArg (· ++ _) (List.ext_getElem (by simp) fun n h1 h2 => by simp)
    exact all ▸ this

end Tazuna.Questions
