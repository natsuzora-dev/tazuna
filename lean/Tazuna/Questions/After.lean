import Tazuna.Questions.Facts

/-! What the terms of an act give is what the meaning gives after it. -/

namespace Tazuna.Core

/-! ## How many items there are at the most -/

/-- How many items a list or a bag has. -/
def Val.count : Val → Nat
  | .lst xs | .bag xs => xs.length
  | _ => 0

private theorem count_elems (v : Val) : v.elems.length ≤ v.count := by cases v <;> simp [Val.elems, Val.count]
theorem count_items (v : Val) : v.items.length ≤ v.count := by cases v <;> simp [Val.items, Val.count]

/-- Each argument has no more items than its text shows. -/
def AtMost : (ts : List Ty) → List (Option Nat) → Env Run ts → Prop
  | _ :: ts, o :: os, e => (∀ n, o = some n → Val.count e.1 ≤ n) ∧ AtMost ts os e.2
  | _, _, _ => True

mutual

theorem most_sound : ∀ {ctx : List Ty} {t : Ty} (x : Term ctx t) {n : Nat} {e : Env Run ctx}, EnvHas e →
    x.most = some n → (run x e).count ≤ n
  | _, _, .bi b args fs, n, e, he, h => by
      have ih := most_args args he
      rw [Term.most] at h
      cases b <;> first | (simp [Bi.most] at h; done) | skip
      case listNil => cases h; exact Nat.zero_le _
      case listCons =>
        match args, h, ih with
        | .cons x (.cons xs .nil), h, ih =>
          simp only [Terms.most, Bi.most, Option.map_eq_some_iff] at h
          obtain ⟨m, hm, rfl⟩ := h
          have : (run xs e).count ≤ m := ih.2.1 m hm
          have := count_elems (run xs e)
          change (run xs e).elems.length + 1 ≤ m + 1
          omega
      case bagFromList =>
        match args, h, ih with
        | .cons x .nil, h, ih =>
          have : (run x e).count ≤ n := ih.1 n h
          have := count_elems (run x e)
          change (run x e).elems.length ≤ n
          omega
      case listMap =>
        match args, h, ih with
        | .cons x .nil, h, ih =>
          have : (run x e).count ≤ n := ih.1 n h
          have := count_elems (run x e)
          change ((run x e).elems.map _).length ≤ n
          rw [List.length_map]; omega
      case bagMap =>
        match args, h, ih with
        | .cons x .nil, h, ih =>
          have : (run x e).count ≤ n := ih.1 n h
          have := count_items (run x e)
          change ((run x e).items.map _).length ≤ n
          rw [List.length_map]; omega
      case bagFilter =>
        match args, h, ih with
        | .cons x .nil, h, ih =>
          have : (run x e).count ≤ n := ih.1 n h
          have := count_items (run x e)
          change ((run x e).items.filter _).length ≤ n
          refine Nat.le_trans (List.length_filter_le _ _) ?_; omega
  | _, _, .case x bs, n, e, he, h => by
      obtain ⟨k, xs, hv, hf⟩ : ∃ k xs, run x e = .con k xs ∧ _ := has_data (run_has x he)
      obtain ⟨fs, hk⟩ := at?_of_lt (hasCtors_lt hf)
      change (Domain.case (V := Run) (run x e) _).count ≤ n
      rw [hv, run_case hk]
      exact most_arm bs he h hk (has_fill ((hasCtors_at hk).1 hf))
  | _, _, .ite c a b, n, e, he, h => by
      simp only [Term.most, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨m, hm, k, hk, rfl⟩ := h
      have := most_sound a he hm
      have := most_sound b he hk
      rw [run_ite]; split <;> omega
  | _, _, .let_ x b, n, e, he, h => most_sound b (e := (run x e, e)) ⟨run_has x he, he⟩ h
  | _, _, .var _, _, _, _, h | _, _, .int _, _, _, _, h | _, _, .bool _, _, _, _, h | _, _, .str _, _, _, _, h
  | _, _, .con .., _, _, _, h => by simp [Term.most] at h

theorem most_args : ∀ {ctx ts : List Ty} (xs : Terms ctx ts) {e : Env Run ctx}, EnvHas e →
    AtMost ts xs.most (evalArgs (V := Run) xs () e)
  | _, _, .nil, _, _ => trivial
  | _, _, .cons x xs, _, he => ⟨fun _ h => most_sound x he h, most_args xs he⟩

theorem most_arm : ∀ {ctx : List Ty} {cs : Ctors} {t : Ty} (bs : Branches ctx cs t) {n : Nat} {e : Env Run ctx},
    EnvHas e → bs.most = some n → ∀ {k : Nat} {fs : Fields} (hk : cs.at? k = some fs) {xs : Env Run fs.tys},
    EnvHas xs → (evalArm (V := Run) bs () e k hk xs).count ≤ n
  | _, _, _, .cons b bs, n, e, he, h, k, _, hk, xs, hx => by
      simp only [Branches.most, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨m, hm, j, hj, rfl⟩ := h
      cases k with
      | zero =>
        cases hk
        rw [evalArm, Env.appendFields_eq]
        have := most_sound b (EnvHas.append hx he) hm
        exact Nat.le_trans this (by omega)
      | succ k =>
        have := most_arm bs he hj (k := k) hk hx
        exact Nat.le_trans this (by omega)

end

/-! ## What equals a key is that key -/

mutual

theorem eq_of_eqvAt : ∀ {t : Ty} {a b : Val}, t.simple = true → Val.Has t b → Val.eqvAt t a b = true → a = b
  | .atom a, x, y, _, hy, h => by
      cases a <;> cases x <;> cases y <;> simp_all [Val.Has, Val.eqvAt, Subtype.ext_iff]
  | .data _ cs, x, y, hs, hy, h => by
      obtain ⟨j, ys, rfl, hys⟩ := has_data hy
      cases x <;> simp only [Val.eqvAt, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rw [Ty.simple] at hs
      obtain ⟨rfl, h⟩ := h
      rw [eq_of_eqvCtors hs hys h]
  | .list _, _, _, hs, _, _ | .table _ _, _, _, hs, _, _ | .bag _, _, _, hs, _, _ => by
      simp [Ty.simple] at hs

theorem eq_of_eqvCtors : ∀ {cs : Ctors} {k : Nat} {xs ys : List Val}, cs.simple = true →
    Val.HasCtors cs k ys → Val.eqvCtors cs k xs ys = true → xs = ys
  | .nil, _, _, _, _, h, _ => by simp [Val.HasCtors] at h
  | .cons _ _ _, 0, _, _, hs, hy, h => by
      rw [Ctors.simple, Bool.and_eq_true] at hs
      rw [Val.HasCtors] at hy
      rw [Val.eqvCtors] at h; exact eq_of_eqvFields hs.1 hy h
  | .cons _ _ _, _ + 1, _, _, hs, hy, h => by
      rw [Ctors.simple, Bool.and_eq_true] at hs
      rw [Val.HasCtors] at hy
      rw [Val.eqvCtors] at h; exact eq_of_eqvCtors hs.2 hy h

theorem eq_of_eqvFields : ∀ {fs : Fields} {xs ys : List Val}, fs.simple = true →
    Val.HasFields fs ys → Val.eqvFields fs xs ys = true → xs = ys
  | .nil, [], [], _, _, _ => rfl
  | .nil, _, _ :: _, _, h, _ => by simp [Val.HasFields] at h
  | .nil, _ :: _, [], _, _, h => by simp [Val.eqvFields] at h
  | .cons _ _ _, _, [], _, h, _ => by simp [Val.HasFields] at h
  | .cons _ _ _, [], _ :: _, _, _, h => by simp [Val.eqvFields] at h
  | .cons _ _ _, x :: xs, y :: ys, hs, hy, h => by
      rw [Fields.simple, Bool.and_eq_true] at hs
      rw [Val.HasFields] at hy
      rw [Val.eqvFields, Bool.and_eq_true] at h
      rw [eq_of_eqvAt hs.1 hy.1 h.1, eq_of_eqvFields hs.2 hy.2 h.2]

end

end Tazuna.Core

namespace Tazuna.Questions

open Tazuna.Core Tazuna.Meaning

variable {ts : Topics} {ctx : List Ty} {e : Env Run ctx}

private theorem flatMap_congr {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ x, x ∈ l → f x = g x) →
    l.flatMap f = l.flatMap g
  | [], _ => rfl
  | x :: l, h => by
      rw [List.flatMap_cons, List.flatMap_cons, h x (by simp), flatMap_congr fun y hy => h y (by simp [hy])]

/-! ## Messages that leave now -/

/-- What a past shows of an entry. -/
abbrev Entry.shown (a : Entry ts) : ts.One × Timed := (a.topic, a.toTimed)

theorem asPast_eq (l : List (Entry ts)) : asPast l = .con 0 ((List.finRange ts.length).map fun t =>
    .bag (((l.map Entry.shown).filter (·.1 == t)).map (·.2.val))) := by
  refine congrArg (Val.con 0) (List.map_congr_left fun t _ => congrArg Val.bag ?_)
  rw [List.filter_map, List.map_map]; rfl

/-- The messages of these sources, each as it is sent now. -/
def stamped (now : Int) (ms : List (ts.One × Val)) : List (ts.One × Timed) := ms.map fun (t, m) => (t, ⟨m, now⟩)

theorem leaving_shown (sh : Shared ts) (ms : List (ts.One × Val)) :
    (sh.leaving ms).map Entry.shown = stamped sh.now ms := by
  unfold Shared.leaving stamped
  rw [List.map_map]
  conv => rhs; rw [← List.zipIdx_map_fst 0 ms, List.map_map]
  rfl

/-- What a source says, by topic. -/
def Source.vals (x : Source ts ctx) (e : Env Run ctx) : List (ts.One × Val) :=
  (run x.messages e).items.map (x.topic, ·)

private theorem run_joined {a : Ty} {old : Term ctx (.bag a)} {o : List Val} (ho : run old e = .bag o) :
    ∀ new : List (Term ctx (.bag a)), run (joined new old) e = .bag (new.flatMap (fun x => (run x e).items) ++ o)
  | [] => ho
  | x :: new => by
      change Val.bag ((run x e).items ++ (run (joined new old) e).items) = _
      rw [run_joined ho new, List.flatMap_cons, List.append_assoc]; rfl

private theorem on_items {now : Term ctx .instant} {n : Int} (hn : run now e = .n n) (t : ts.One)
    (xs : List (Source ts ctx)) : (xs.filterMap (·.on now t)).flatMap (fun x => (run x e).items) =
      ((stamped n (xs.flatMap (·.vals e))).filter (·.1 == t)).map (·.2.val) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have split : ((stamped n ((x :: xs).flatMap (·.vals e))).filter (·.1 == t)).map (·.2.val) =
        ((stamped n (x.vals e)).filter (·.1 == t)).map (·.2.val) ++
        ((stamped n (xs.flatMap (·.vals e))).filter (·.1 == t)).map (·.2.val) := by
      simp only [stamped, List.flatMap_cons, List.map_append, List.filter_append]
    rw [split, ← ih, List.filterMap_cons]
    obtain ⟨u, few, messages⟩ := x
    by_cases h : u = t
    · subst h
      simp only [Source.on, ↓reduceDIte]
      rw [List.flatMap_cons]
      congr 1
      simp only [stamped, Source.vals]
      rw [List.filter_eq_self.2 (by simp), List.map_map, List.map_map]
      change (run messages e).items.map (fun x => Val.con 0 [x, run now.wk (x, e)]) = _
      refine List.map_congr_left fun m _ => ?_
      rw [show run now.wk (ctx := _ :: ctx) (m, e) = .n n from run_wk.trans hn]; rfl
    · simp only [Source.on, h, ↓reduceDIte]
      rw [List.filter_eq_nil_iff.2, List.map_nil, List.nil_append]
      intro y hy
      simp only [stamped, Source.vals, List.mem_map] at hy
      obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hy
      simpa using h

/-- The past with the messages of these sources in it. -/
theorem run_andNow {past : Term ctx (.past ts)} {l l' : List (Entry ts)} (hp : run past e = asPast l)
    {now : Term ctx .instant} {n : Int} (hn : run now e = .n n) {xs : List (Source ts ctx)}
    (h : l'.map Entry.shown = stamped n (xs.flatMap (·.vals e)) ++ l.map Entry.shown) :
    run (andNow past now xs) e = asPast l' := by
  rw [asPast_eq l']
  refine (run_fields hp).trans (congrArg (Val.con 0) ((run_each ts _).trans (List.map_congr_left fun t _ => ?_)))
  have old := run_fieldVar (e := e) (Ty.bags_at ts t) (xs := (List.finRange ts.length).map fun t =>
    .bag ((l.filter (·.topic == t)).map (·.toTimed.val))) (x := .bag ((l.filter (·.topic == t)).map (·.toTimed.val))) (by simp)
  rw [run_joined old, List.flatMap_map,
    funext fun x => congrArg Val.items (run_ren (follows_skip _) x), on_items hn, h, List.filter_append, List.map_append]
  congr 2
  rw [List.filter_map, List.map_map]; rfl

/-! ## An act -/

variable {s : Service ts}

/-- What the terms of an act stand for: the state before it, what arrived, and the events. -/
structure Did.Means (d : Did s ctx) (e : Env Run ctx) (v : View ts) (a : Act s) : Prop where
  st : run d.st e = v.value
  clock : d.clock.At e v.toShared
  arrives : match a with
    | .arrival _ key => ∃ x, d.arrives = some x ∧ x.topic = key.1 ∧ run x.step e = .n key.2.1 ∧ run x.nth e = .n key.2.2
    | _ => d.arrives = none
  events : d.events.map (run · e) = (a.outcome v).events

variable {d : Did s ctx} {v : View ts} {a : Act s}

theorem Did.Means.nextData (h : d.Means e v a) : run d.nextData e = (a.own v).data := by
  have : ∀ (es : List (Term ctx s.event)) (x : Term ctx s.data) (y : Val), run x e = y →
      run (es.foldl (fun x e => s.apply.appAt (Term.args2 x e) (.there .here) Term.v0) x) e =
        (es.map (run · e)).foldl (fun d e => run s.apply (d, e, ())) y := by
    intro es
    induction es with
    | nil => exact fun _ _ h => h
    | cons x xs ih =>
      intro y z hy
      refine ih _ _ (run_appAt.trans ?_)
      exact congrArg (fun q => run s.apply (q, run x e, ())) hy
  exact (this _ _ _ (State.run_data h.st)).trans (by rw [h.events]; rfl)

theorem Did.Means.says (h : d.Means e v a) : d.sources.flatMap (·.vals e) = a.says v := by
  unfold Did.sources Act.says Act.told
  rw [← h.events, List.flatMap_map, List.flatMap_assoc]
  refine flatMap_congr fun x _ => ?_
  rw [List.flatMap_map]
  refine flatMap_congr fun o _ => ?_
  exact congrArg (fun q => (Val.items q).map (o.topic, ·)) run_appAt

theorem Did.Means.past (h : d.Means e v a) :
    run (andNow (State.past d.st) d.clock.now d.sources) e = asPast (after v (.own a)).sent := by
  refine run_andNow (State.run_past h.st) h.clock.now ?_
  change ((v.toShared.leaving _ ++ v.sent).map _) = _
  rw [List.map_append, leaving_shown, h.says]

theorem Did.Means.heard (h : d.Means e v a) (known : ∀ k, v.heard.contains k = true → k.2.1 < v.step)
    (arrived : a.can v = true) (fits : Fits s v) : run d.heard e =
    asPast ((after v (.own a)).sent.filter fun x => (after v (.own a)).heard.contains x.key) := by
  have hs := State.run_sent h.st
  have old : (after v (.own a)).sent.filter (fun x => (after v (.own a)).heard.contains x.key) =
      v.sent.filter fun x => (a.own v).heard.contains x.key := by
    change (v.toShared.leaving _ ++ v.sent).filter _ = _
    rw [List.filter_append, List.filter_eq_nil_iff.2, List.nil_append]; rfl
    intro x hx hc
    have hx := (mem_leaving hx).2.2
    change (a.own v).heard.contains x.key = true at hc
    have no : v.heard.contains x.key = true → False := fun hc => by
      have := known _ hc; change x.step < _ at this; omega
    cases a with
    | arrival i key =>
      change (v.heard.insert key).contains x.key = true at hc
      rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with rfl | hc
      · simp only [Act.can, Option.any_eq_true] at arrived
        obtain ⟨y, hy, _⟩ := arrived
        have hm := (fits.sent y (List.mem_of_find?_eq_some hy)).2.2
        have hk : y.key = x.key := by simpa using List.find?_some hy
        have : y.step = x.step := congrArg (·.2.1) hk
        omega
      · exact no hc
    | command => exact no hc
    | timer => exact no hc
  rw [old]
  refine State.run_pastWhere hs fun x => ?_
  rw [Bool.eq_iff_iff]
  have was : (isHeard (Term.v0 (t := EntryTy (ts.message x.topic)) (ctx := ctx))).Is (x.val v.heard, e) ↔
      v.heard.contains x.key = true := is_heard rfl
  have harr := h.arrives
  cases a with
  | arrival i key =>
    obtain ⟨y, hy, ht, hs, hn⟩ := harr
    simp only [hy]
    change _ ↔ (v.heard.insert key).contains x.key = true
    rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
    split
    · rename_i hx
      refine (is_or (ctx := EntryTy (ts.message x.topic) :: ctx) (e := (x.val v.heard, e))).trans ?_
      refine Or.comm.trans (or_congr ?_ was)
      refine (is_and.trans (and_congr (is_same_int (run_stepOf rfl) (run_wk.trans hs))
        (is_same_int (run_nthOf rfl) (run_wk.trans hn)))).trans ?_
      obtain ⟨k1, k2, k3⟩ := key
      simp only [Entry.key, Prod.mk.injEq]
      simp only at ht
      rw [hx, ht]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨rfl, h1.symm, by omega⟩
      · rintro ⟨_, h1, h2⟩; exact ⟨h1.symm, by omega⟩
    · rename_i hx
      refine was.trans (or_iff_right ?_).symm
      rintro rfl
      exact hx ht.symm
  | command => simp only [harr]; exact was
  | timer => simp only [harr]; exact was

/-- **What the rules of the service are given after the act.** -/
theorem Did.Means.nextOwn (h : d.Means e v a) (known : ∀ k, v.heard.contains k = true → k.2.1 < v.step)
    (can : a.can v = true) (fits : Fits s v) : run d.nextOwn e = (after v (.own a)).ownPast := by
  have hev : ∀ es : List (Term ctx s.event), run (es.foldr (fun x acc => Term.op (.bagInsert (.timed s.event))
      (Term.args2 acc (Term.rcd (Term.args2 x d.clock.now)))) (Term.field 2 d.st)) e =
        .bag (es.map (fun x => (Timed.mk (run x e) v.now).val) ++ v.events.map (·.val)) := by
    intro es
    induction es with
    | nil => exact run_field (k := 2) h.st rfl
    | cons x xs ih =>
      change Val.bag (Val.con 0 [run x e, run d.clock.now e] :: (run (List.foldr _ _ xs) e).items) = _
      rw [ih, h.clock.now]; rfl
  change Val.con 0 [run (andNow _ _ _) e, run d.heard e, run (List.foldr _ _ d.events) e] = _
  rw [h.past, h.heard known can fits, hev]
  change _ = Val.con 0 [_, _, .bag ((((a.outcome v).events.map fun x => Timed.mk x v.now) ++ v.events).map _)]
  rw [← h.events, List.map_append, List.map_map, List.map_map]; rfl

/-! ## The goals -/

/-- What the terms of a finished act stand for. -/
structure Done.Means (d : Done s ctx) (e : Env Run ctx) (v : View ts) (a : Act s) : Prop extends d.toDid.Means e v a where
  data : run d.data e = (a.own v).data
  own : run d.own e = (after v (.own a)).ownPast

theorem Did.Means.done (h : d.Means e v a) (known : ∀ k, v.heard.contains k = true → k.2.1 < v.step)
    (can : a.can v = true) (fits : Fits s v) : d.done.Means (run d.nextData e, run d.nextOwn e, e) v a :=
  have past : Follows (fun v => .there (.there v)) e (run d.nextData e, run d.nextOwn e, e) := fun _ => rfl
  { st := (run_ren past _).trans h.st
    clock := h.clock.ren past
    arrives := by
      have := h.arrives
      cases a with
      | arrival j key =>
        obtain ⟨y, hy, h1, h2, h3⟩ := this
        exact ⟨_, congrArg (Option.map _) hy, h1, (run_ren past _).trans h2, (run_ren past _).trans h3⟩
      | command => exact congrArg (Option.map _) this
      | timer => exact congrArg (Option.map _) this
    events := by
      rw [← h.events]
      change (d.events.map _).map _ = _
      rw [List.map_map]
      exact List.map_congr_left fun x _ => run_ren past x
    data := h.nextData
    own := h.nextOwn known can fits }

theorem Done.Means.always {d : Done s ctx} (h : d.Means e v a) {r : Rule [s.data, .ownPast ts s.event]} :
    (d.always r).Is e ↔ holds r.holds ((after v (.own a)).data, (after v (.own a)).ownPast, ()) = true := by
  refine is_app.trans (iff_of_eq (congrArg (fun x => (run r.holds x).toBool = true) ?_))
  exact congr (congrArg _ h.data) (congrArg (·, ()) h.own)

/-- Taking one out of what leaves. -/
private theorem leaving_split {sh : Shared ts} {ms : List (ts.One × Val)} {x : Entry ts} (h : x ∈ sh.leaving ms) :
    ∃ A B, ms = A ++ (x.topic, x.message) :: B ∧
      ((sh.leaving ms).filter fun o => o.step ≤ x.step && o.key != x.key).map Entry.shown = stamped sh.now (A ++ B) := by
  obtain ⟨⟨⟨t, m⟩, i⟩, hm, rfl⟩ := List.mem_map.1 h
  have hi := List.mk_mem_zipIdx_iff_getElem?.1 hm
  obtain ⟨hlt, hi⟩ := List.getElem?_eq_some_iff.1 hi
  refine ⟨ms.take i, ms.drop (i + 1), ?_, ?_⟩
  · conv => lhs; rw [← List.take_append_drop i ms, List.drop_eq_getElem_cons hlt, hi]
  · have split : ms = ms.take i ++ (t, m) :: ms.drop (i + 1) := by
      conv => lhs; rw [← List.take_append_drop i ms, List.drop_eq_getElem_cons hlt, hi]
    have len : (ms.take i).length = i := by rw [List.length_take]; omega
    unfold Shared.leaving
    conv => lhs; rw [split, List.zipIdx_append, List.zipIdx_cons, len]
    rw [List.map_append, List.map_cons, List.filter_append, List.filter_cons_of_neg (by simp),
      List.filter_eq_self.2, List.filter_eq_self.2]
    · rw [List.map_append, List.map_map, List.map_map]
      unfold stamped
      rw [List.map_append]
      congr 1
      · conv => rhs; rw [← List.zipIdx_map_fst 0 (ms.take i), List.map_map]
        rfl
      · conv => rhs; rw [← List.zipIdx_map_fst (0 + i + 1) (ms.drop (i + 1)), List.map_map]
        rfl
    · intro o ho
      obtain ⟨⟨y, j⟩, hy, rfl⟩ := List.mem_map.1 ho
      have := List.le_snd_of_mem_zipIdx hy
      simp [Entry.key]
      intro _; omega
    · intro o ho
      obtain ⟨⟨y, j⟩, hy, rfl⟩ := List.mem_map.1 ho
      have := List.snd_lt_of_mem_zipIdx hy
      simp [Entry.key]
      intro _; omega

private theorem flatMap_split {α β : Type} {f : α → List β} {x : β} : ∀ {S : List α} {A B : List β},
    S.flatMap f = A ++ x :: B → ∃ F y R b c, S = F ++ y :: R ∧ f y = b ++ x :: c ∧
      A = F.flatMap f ++ b ∧ B = c ++ R.flatMap f
  | [], A, B, h => by simp at h
  | y :: S, A, B, h => by
      rw [List.flatMap_cons] at h
      rcases List.append_eq_append_iff.1 h with ⟨z, hA, hz⟩ | ⟨z, hy, hz⟩
      · obtain ⟨F, w, R, b, c, rfl, hw, rfl, rfl⟩ := flatMap_split hz
        exact ⟨y :: F, w, R, b, c, rfl, hw, by rw [hA, List.flatMap_cons, List.append_assoc], rfl⟩
      · cases z with
        | nil =>
          rw [List.nil_append] at hz
          obtain ⟨F, w, R, b, c, rfl, hw, hb, rfl⟩ := flatMap_split (A := []) hz.symm
          refine ⟨y :: F, w, R, b, c, rfl, hw, ?_, rfl⟩
          rw [List.append_nil] at hy
          rw [List.flatMap_cons, List.append_assoc, ← hb, List.append_nil, hy]
        | cons z zs =>
          rw [List.cons_append, List.cons.injEq] at hz
          obtain ⟨rfl, rfl⟩ := hz
          exact ⟨[], y, S, A, zs, rfl, hy, rfl, rfl⟩

/-- What the outputs say of these events, by value. -/
def saidBy (s : Service ts) (events : List Val) : List (ts.One × List Val) :=
  events.flatMap fun x => s.outputs.map fun (o : Output ts s.event) => (o.topic, (run o.messages (x, ())).items)

private theorem sources_said (h : d.Means e v a) :
    d.sources.map (fun x => (x.topic, (run x.messages e).items)) = saidBy s (a.outcome v).events := by
  unfold Did.sources saidBy
  rw [← h.events, List.map_flatMap, List.flatMap_map]
  refine flatMap_congr fun x _ => ?_
  rw [List.map_map]
  exact List.map_congr_left fun o _ => congrArg (fun q => (o.topic, Val.items q)) run_appAt

private theorem go_mem {t : ts.One} {r : Rule [ts.message t, .instant, .past ts]}
    {split : Option (Did.Split ctx (ts.message t))} {x : Source ts ctx} {rest : List (Source ts ctx)}
    {p : Term ctx .bool} : ∀ {front pre : List (Source ts ctx)},
    p ∈ Did.promise.go d r split (pre ++ front) (x :: rest) → p ∈ Did.promise.go d r split pre (front ++ x :: rest)
  | [], pre, h => by simpa using h
  | y :: front, pre, h => by
      rw [List.cons_append, Did.promise.go]
      exact List.mem_append_right _ (go_mem (by simpa using h))

private theorem few_source {y : Source ts ctx} (typed : EnvHas e) (mem : y ∈ d.sources) (hf : y.few = true) :
    (run y.messages e).items.length ≤ 1 := by
  obtain ⟨w, hw, hmem⟩ := List.mem_flatMap.1 mem
  obtain ⟨o, _, rfl⟩ := List.mem_map.1 hmem
  obtain ⟨n, hn, hle⟩ := (Option.any_eq_true _ _).1 hf
  have := most_sound o.messages (e := (run w e, ())) ⟨run_has w typed, trivial⟩ hn
  have hc := count_items (run o.messages (run w e, ()))
  simp only [decide_eq_true_eq] at hle
  change (run (o.messages.appAt (Term.args1 w) .here noItems) e).items.length ≤ 1
  rw [run_appAt]
  exact Nat.le_trans hc (Nat.le_trans this hle)

private theorem bag_of_has {a : Ty} {v : Val} (h : Val.Has (.bag a) v) : v = .bag v.items := by
  cases v <;> simp [Val.Has] at h; rfl

/-- One message, and those before and after it of the same event and output. -/
structure Single (t : ts.One) (r : Rule [ts.message t, .instant, .past ts]) (v : View ts) (a : Act s)
    (x : Entry ts) where
  one : Val
  before : List Val
  after : List Val
  has : (∀ y, y ∈ (a.outcome v).events → Val.Has s.event y) → Val.Has (ts.message t) one ∧
    Val.Has (.bag (ts.message t)) (.bag before) ∧ Val.Has (.bag (ts.message t)) (.bag after)
  keeps {ctx : List Ty} {e : Env Run ctx} {d : Did s ctx} (typed : EnvHas e) (h : d.Means e v a)
    {split : Option (Did.Split ctx (ts.message t))}
    (hs : ∀ y, split = some y → run y.1 e = one ∧ run y.2.1 e = .bag before ∧ run y.2.2 e = .bag after) :
    (d.promise r split).Is e →
      holds r.holds (x.message, .n x.time, asPast (x.before (Meaning.after v (.own a)).sent), ()) = true

/-- **A promise is asked of each message that leaves**, judged by all but itself. -/
theorem promise_single {t : ts.One} {r : Rule [ts.message t, .instant, .past ts]} {x : Entry ts}
    (hx : x ∈ v.toShared.leaving (a.says v)) (ht : x.topic = t) (fits : ∀ y, y ∈ v.sent → y.step < v.step) :
    Nonempty (Single t r v a x) := by
  obtain ⟨A, B, hms, hshown⟩ := leaving_split hx
  have hflat : (saidBy s (a.outcome v).events).flatMap (fun y => y.2.map (y.1, ·)) = a.says v := by
    unfold saidBy Act.says
    rw [List.flatMap_assoc]
    exact flatMap_congr fun y _ => List.flatMap_map ..
  obtain ⟨F, ⟨u, items⟩, R, b, c, hS, hy, hA, hB⟩ := flatMap_split (hflat.trans hms)
  simp only at hy
  obtain ⟨b', q, hi, hb, hq⟩ := List.map_eq_append_iff.1 hy
  obtain ⟨m, c', rfl, hm, hc⟩ := List.map_eq_cons_iff.1 hq
  have hu : u = t := (congrArg (·.1) hm).trans ht
  have hmsg : m = x.message := congrArg (·.2) hm
  subst hu
  have htime := (mem_leaving hx).2.1
  have hstep := (mem_leaving hx).2.2
  refine ⟨{ one := m, before := b', after := c', has := fun hev => ?_, keeps := @fun ctx e d typed h split hs hp => ?_ }⟩
  · have mem : (u, items) ∈ saidBy s (a.outcome v).events := by rw [hS]; simp
    obtain ⟨y, hy, hmem⟩ := List.mem_flatMap.1 mem
    obtain ⟨o, _, ho⟩ := List.mem_map.1 hmem
    have ho1 : o.topic = u := congrArg (·.1) ho
    have ho2 : (run o.messages (y, ())).items = items := congrArg (·.2) ho
    have hh : ∀ z, z ∈ items → Val.Has (ts.message u) z := fun z hz => by
      have := items_has (run_has o.messages (e := (y, ())) ⟨hev y hy, trivial⟩) z
      rw [← ho1]; exact this (by change z ∈ (run o.messages (y, ())).items; rw [ho2]; exact hz)
    rw [hi] at hh
    refine ⟨hh _ (by simp), ?_, ?_⟩ <;> rw [Val.Has] <;> exact fun z hz => hh z (by simp [hz])
  · have hsrc := (sources_said h).trans hS
    obtain ⟨F', Q, hd, hF, hQ⟩ := List.map_eq_append_iff.1 hsrc
    obtain ⟨y, R', rfl, hy', hR⟩ := List.map_eq_cons_iff.1 hQ
    have flat : ∀ (xs : List (Source ts ctx)) (S : List (ts.One × List Val)),
        xs.map (fun x => (x.topic, (run x.messages e).items)) = S →
        xs.flatMap (·.vals e) = S.flatMap fun y => y.2.map (y.1, ·) := fun xs S h => by
      rw [← h, List.flatMap_map]; rfl
    have hbefore : (x.before (Meaning.after v (.own a)).sent).map Entry.shown =
        stamped v.now (A ++ B) ++ v.sent.map Entry.shown := by
      unfold Entry.before
      change ((v.toShared.leaving _ ++ v.sent).filter _).map _ = _
      rw [List.filter_append, List.map_append, hshown, List.filter_eq_self.2 fun o ho => by
        have := fits o ho
        have ne : o.key ≠ x.key := fun h => by
          have : o.step = x.step := congrArg (·.2.1) h
          change x.step = v.step at hstep; omega
        simp only [bne_iff_ne.2 ne, Bool.and_true, decide_eq_true_eq]
        change x.step = v.step at hstep; omega]
    have hAF : A = F'.flatMap (·.vals e) ++ b'.map (u, ·) := by rw [hA, hb, flat _ _ hF]
    have hBR : B = c'.map (u, ·) ++ R'.flatMap (·.vals e) := by rw [hB, hc, flat _ _ hR]
    have mem : y ∈ d.sources := by rw [hd]; simp
    obtain ⟨uy, few, messages⟩ := y
    simp only [Prod.mk.injEq] at hy'
    obtain ⟨rfl, hitems⟩ := hy'
    rw [hi] at hitems
    have hall := is_all.1 hp
    rw [hd] at hall
    have key := fun p hp => hall p (go_mem (front := F') (pre := []) hp)
    rw [List.nil_append, Did.promise.go] at key
    simp only [↓reduceDIte] at key
    rw [htime, ← hmsg]
    have hnow := h.clock.now
    have hpast := State.run_past h.st
    cases few with
    | true =>
      have hfew := few_source typed mem rfl
      rw [hitems] at hfew
      simp only [List.length_append, List.length_cons] at hfew
      cases b' with
      | cons => simp at hfew; try omega
      | nil =>
      cases c' with
      | cons => simp at hfew; try omega
      | nil =>
      have one := key _ (List.mem_append_left _ (List.mem_singleton.2 rfl))
      have one := is_allOf.1 one m (by rw [hitems]; simp)
      have one := is_app.1 one
      have hw : run ((andNow (State.past d.st) d.clock.now (F' ++ R')).wk (u := ts.message uy)) (m, e) =
          asPast (x.before (Meaning.after v (.own a)).sent) := run_wk.trans (run_andNow hpast hnow (by
        rw [hbefore, hAF, hBR, List.flatMap_append]; simp))
      have hn : run (d.clock.now.wk (u := ts.message uy)) (m, e) = .n v.now := run_wk.trans hnow
      exact (congrArg (fun q => (run r.holds q).toBool = true)
        (congrArg (m, ·) (congr (congrArg _ hn) (congrArg (·, ()) hw)))).mp one
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at key
      cases split with
      | none => exact absurd (key _ (List.mem_append_left _ (List.mem_singleton.2 rfl))) (by simp [Term.Is, run, eval, Domain.bool, Val.toBool])
      | some z =>
      obtain ⟨z0, z1, z2⟩ := z
      obtain ⟨h0, h1, h2⟩ := hs _ rfl
      have one := is_imp.1 (key _ (List.mem_append_left _ (List.mem_singleton.2 rfl))) (is_same.2 (by
        have hv : Val.Has (.bag (ts.message uy)) (run messages e) := run_has messages typed
        have hrhs : run (Term.op (.bagAppend (ts.message uy)) (Term.args2 z1 (Term.op (.bagInsert (ts.message uy))
            (Term.args2 z2 z0)))) e = .bag (b' ++ m :: c') := by
          change Val.bag ((run z1 e).items ++ (run z0 e :: (run z2 e).items)) = _
          rw [h0, h1, h2]; rfl
        rw [hrhs, ← hitems, ← bag_of_has hv]
        exact eqvAt_refl hv))
      have one := is_app.1 one
      have hw : run (andNow (State.past d.st) d.clock.now
          (F' ++ [⟨uy, false, z1⟩, ⟨uy, false, z2⟩] ++ R')) e =
          asPast (x.before (Meaning.after v (.own a)).sent) := run_andNow hpast hnow (by
        rw [hbefore, hAF, hBR]
        simp [Source.vals, h1, h2, Val.items])
      exact (congrArg (fun q => (run r.holds q).toBool = true)
        (congr (congrArg _ h0) (congr (congrArg _ hnow) (congrArg (·, ()) hw)))).mp one

/-! ## Time goes on after a firing -/

private theorem get_mem {k w : Ty} {key val : Val} : ∀ {rows : List (Val × Val)}, k.simple = true →
    (∀ x, x ∈ rows → Val.Has k x.1) → Table.get (Val.eqvAt k) key rows = some val → (key, val) ∈ rows
  | [], _, _, h => by simp [Table.get] at h
  | x :: rows, hk, hr, h => by
      rw [Table.get] at h
      split at h
      · rename_i heq
        cases h
        rw [eq_of_eqvAt hk (hr x (by simp)) heq]; simp
      · exact List.mem_cons_of_mem _ (get_mem (w := w) hk (fun y hy => hr y (by simp [hy])) h)

theorem table_rows {data event : Ty} (t : Timer data event) {dv : Val} (h : Val.Has data dv) :
    Rows t.key t.value (run t.rows (dv, ())).rows := rows_has (run_has t.rows (e := (dv, ())) ⟨h, trivial⟩)

theorem dueRow_of {data event : Ty} {t : Timer data event} {dv key val : Val} {n : Int} (h : Val.Has data dv)
    (hm : (key, val) ∈ (run t.rows (dv, ())).rows) (hn : instantOf (run t.due (val, ())) = some n) :
    dueRow t dv key = some ⟨key, val, n⟩ := by
  have rows := table_rows t h
  have mem : (⟨key, val, n⟩ : Due) ∈ dueRows t dv := List.mem_filterMap.2 ⟨_, hm, by simp [hn]⟩
  have hk := rows.key _ hm
  unfold dueRow
  cases hf : (dueRows t dv).find? fun r => Val.eqvAt t.key key r.key with
  | none =>
    have := List.find?_eq_none.1 hf _ mem
    exact absurd (eqvAt_refl hk) this
  | some r =>
    have hr := List.mem_of_find?_eq_some hf
    have he : Val.eqvAt t.key key r.key = true := by simpa using List.find?_some hf
    obtain ⟨⟨k', x'⟩, hx, hg⟩ := List.mem_filterMap.1 hr
    obtain ⟨n', hn', rfl⟩ := Option.map_eq_some_iff.1 hg
    have : key = k' := eq_of_eqvAt rows.simple (rows.key _ hx) he
    subst this
    have : (key, val) = (key, x') := by
      obtain ⟨i, hi, h1⟩ := List.getElem_of_mem hm
      obtain ⟨j, hj, h2⟩ := List.getElem_of_mem hx
      have hij : i = j := (List.Nodup.getElem_inj rows.apart (hi := by simpa using hi) (hj := by simpa using hj)).1 (by
        rw [List.getElem_map, List.getElem_map, h1, h2])
      subst hij; exact h1.symm.trans h2
    cases this
    rw [hn] at hn'; cases hn'; rfl

theorem dueRow_mem {data event : Ty} {t : Timer data event} {dv key : Val} {r : Due} (h : Val.Has data dv)
    (hf : dueRow t dv key = some r) : key = r.key ∧ (r.key, r.value) ∈ (run t.rows (dv, ())).rows ∧
      instantOf (run t.due (r.value, ())) = some r.time := by
  have rows := table_rows t h
  have hr := List.mem_of_find?_eq_some hf
  have he : Val.eqvAt t.key key r.key = true := by simpa using List.find?_some hf
  obtain ⟨⟨k', x'⟩, hx, hg⟩ := List.mem_filterMap.1 hr
  obtain ⟨n', hn', rfl⟩ := Option.map_eq_some_iff.1 hg
  exact ⟨eq_of_eqvAt rows.simple (rows.key _ hx) he, hx, hn'⟩

private theorem is_was {t : Timer s.data s.event} {data : Term ctx s.data} {key : Term ctx t.key}
    {time : Term ctx .instant} {dv k : Val} {n : Int} (he : EnvHas e) (hd : run data e = dv)
    (hk : run key e = k) (ht : run time e = .n n) (h : (Done.goesOn.was t data key time).Is e) :
    (dueRow t dv k).any (·.time == n) = true := by
  have hdv : Val.Has s.data dv := hd ▸ run_has _ he
  have rows := table_rows t hdv
  unfold Done.goesOn.was at h
  rw [dite_eq_left rows.simple] at h
  have hr : run (t.rows.app (Term.args1 data)) e = run t.rows (dv, ()) :=
    run_app.trans (congrArg (fun x => run t.rows (x, ())) hd)
  have hg : run (Term.op (.tableGet t.key t.value rows.simple) (Term.args2 (t.rows.app (Term.args1 data)) key)) e =
      match Table.get (Val.eqvAt t.key) k (run t.rows (dv, ())).rows with
        | some v => .con 0 [v]
        | none => .con 1 [.con 0 []] := by
    change (match Table.get (Val.eqvAt t.key) (run key e) (run (t.rows.app (Term.args1 data)) e).rows with
      | some v => _ | none => _) = _
    rw [hr, hk]; rfl
  unfold Term.Is at h
  change (Domain.case (V := Run) (run (Term.op (.tableGet t.key t.value rows.simple) _) e) _).toBool = true at h
  rw [hg] at h
  cases hget : Table.get (Val.eqvAt t.key) k (run t.rows (dv, ())).rows with
  | none => rw [hget] at h; exact absurd (show false = true from h) (by decide)
  | some val =>
    rw [hget] at h
    have hmem := get_mem (w := t.value) rows.simple rows.key hget
    have h : (ifSome (t.due.app (Term.args1 Term.v0)) (Term.same Term.v0 time.wk2) (.bool false)).Is
      (ctx := t.value :: ctx) (val, e) := h
    have h := (is_ifSome (ctx := t.value :: ctx) (e := (val, e)) ⟨rows.value _ hmem, he⟩).1 h
    rw [show run (t.due.app (Term.args1 Term.v0)) (ctx := t.value :: ctx) (val, e) = run t.due (val, ()) from
      run_app] at h
    cases hn : instantOf (run t.due (val, ())) with
    | none => rw [hn] at h; exact absurd h (by intro h; cases h)
    | some m =>
      rw [hn] at h
      have h := (is_same_instant (ctx := .instant :: t.value :: ctx) (e := (.n m, val, e)) (m := m) (n := n) rfl
        ((run_wk.trans run_wk).trans ht)).1 h
      rw [dueRow_of hdv hmem hn]
      simp [h]

private theorem Done.Means.data_has {d : Done s ctx} (h : d.Means e v a) (he : EnvHas e) :
    Val.Has s.data (after v (.own a)).data := by
  have := run_has d.data he
  change Val.Has s.data (a.own v).data
  rw [← h.data]; exact this

theorem Done.Means.goesOn {d : Done s ctx} (h : d.Means e v a) (he : EnvHas e) {f : Fin s.timers.length}
    {key : Term ctx s.timers[f].key} {value : Term ctx s.timers[f].value} {k : Val} {r : Due}
    (hr : dueRow s.timers[f] v.data k = some r) (hd : Val.Has s.data v.data)
    (hk : run key e = r.key) (hv : run value e = r.value) (hg : (d.goesOn f key value).Is e) :
    Meaning.goesOn s v.data (after v (.own a)).data v.now f k = true := by
  obtain ⟨rfl, hmem, hdue⟩ := dueRow_mem hd hr
  unfold Meaning.goesOn
  rw [hr]
  simp only [Option.all_some, List.all_eq_true, List.mem_finRange, forall_const]
  unfold Done.goesOn at hg
  have hg := (is_ifSome he).1 hg
  rw [show run (s.timers[f].due.app (Term.args1 value)) e = run s.timers[f].due (r.value, ()) from
    run_app.trans (by change run s.timers[f].due (run value e, ()) = _; rw [hv]), hdue] at hg
  intro j
  cases hl : isLimited s.timers[j] with
  | false => rfl
  | true =>
  simp only [Bool.not_true, Bool.false_or, List.all_eq_true]
  intro q hq
  have one := is_all.1 hg _ (List.mem_filterMap.2 ⟨j, List.mem_finRange _, by simp only [hl, ↓reduceIte]; rfl⟩)
  have env : EnvHas (ts := .instant :: ctx) (.n r.time, e) := ⟨by simp [Val.Has], he⟩
  have one := (is_eachRow (ctx := .instant :: ctx) (e := (.n r.time, e)) env (run_wk.trans h.data)).1 one q hq
  obtain ⟨⟨k', x'⟩, hx, hy⟩ := List.mem_filterMap.1 hq
  obtain ⟨n', hn', rfl⟩ := Option.map_eq_some_iff.1 hy
  have rows := table_rows s.timers[j] (h.data_has he)
  have env' : EnvHas (ts := .instant :: s.timers[j].key :: s.timers[j].value :: .instant :: ctx)
      (.n n', k', x', .n r.time, e) := ⟨by simp [Val.Has], rows.key _ hx, rows.value _ hx, env⟩
  have hw : ∀ {t : Ty} (x : Term ctx t), run ((x.wk2 (u := s.timers[j].value) (w := .instant)).wk2
      (u := .instant) (w := s.timers[j].key)) (.n n', k', x', .n r.time, e) = run x e := fun x =>
    (run_wk.trans run_wk).trans (run_wk.trans run_wk)
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  rcases is_or.1 one with one | one
  · exact .inl (.inl ((is_before ((hw _).trans h.clock.now) rfl).1 one))
  rcases is_or.1 one with one | one
  · exact .inl (.inr ((is_before rfl rfl).1 one))
  obtain ⟨one, two⟩ := is_and.1 one
  refine .inr (Bool.and_eq_true_iff.2 ⟨?_, ?_⟩)
  · by_cases hj : j = f
    · subst hj
      have hne : ¬ Val.eqvAt s.timers[j].key r.key k' = true := by
        simp only [Done.goesOn.notFired, ↓reduceDIte] at one
        have := is_not.1 one
        have := fun h => this (is_same.2 h)
        have hk : run ((key.wk2 (u := s.timers[j].value) (w := .instant)).wk2 (u := .instant) (w := s.timers[j].key))
          (.n n', k', x', .n r.time, e) = r.key := (hw _).trans hk
        exact fun hc => this (by
          refine Eq.trans ?_ hc
          exact congrArg (fun q => Val.eqvAt s.timers[j].key q k') hk)
      simpa using hne
    · simp [hj]
  · exact is_was env' ((hw _).trans (State.run_data h.st)) rfl rfl two

end Tazuna.Questions
