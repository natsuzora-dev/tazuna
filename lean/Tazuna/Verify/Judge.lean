import Tazuna.Verify.Judged

/-! The judged rules, asked after each step of a long log. `Meaning.broken` asks an `always` rule of the
whole past after every step. Here it is asked of what the step can have changed (`Change.still`), and the
answer is the same, since the rule held before. The other rules are asked as `Meaning` asks them, of the
judged part of the service. -/

namespace Tazuna.Verify

open Tazuna.Core Tazuna.Change Tazuna.Meaning

variable {ts : Topics} {s : Service ts} {others : List (Party ts)} {v : View ts}

/-- What a turn adds to the past. -/
structure Added (ts : Topics) where
  sent : List (Entry ts)
  heard : List (Entry ts)
  events : List Timed

/-- A bag that got these, which for a bag that got none is one that is as before. -/
def grown (added : List Val) : Look := if added.isEmpty then .any .nobody else .bag .nobody added

def grownPast (added : List (Entry ts)) : Look :=
  .con 0 ((List.finRange ts.length).map fun t => grown ((added.filter (·.topic == t)).map (·.toTimed.val)))

def Added.look (a : Added ts) : Look :=
  .con 0 [grownPast a.sent, grownPast a.heard, grown (a.events.map (·.val))]

private theorem grown_is {x : Val} {added os ns : List Val} (h : ns.Perm (added ++ os)) (h0 : added = [] → ns = os) :
    Is x (grown added) (.bag os) (.bag ns) := by
  unfold grown
  split
  · intro _; rw [h0 (List.isEmpty_iff.1 (by assumption))]
  · exact fun _ => ⟨_, _, rfl, rfl, h⟩

/-- `ns` is `os` with these added. A bag has no order but its list has one, so it is said twice. -/
structure Got (added os ns : List (Entry ts)) : Prop where
  perm : ns.Perm (added ++ os)
  same : added = [] → ns = os

private theorem got_past {x : Val} {added os ns : List (Entry ts)}
    (h : ∀ t : ts.One, Got (added.filter (·.topic == t)) (os.filter (·.topic == t)) (ns.filter (·.topic == t))) :
    Is x (grownPast added) (asPast os) (asPast ns) :=
  ⟨_, _, rfl, rfl, allAre_map _ fun t _ => grown_is
    (by rw [← List.map_append]; exact (h t).perm.map _)
    fun h0 => by rw [(h t).same (List.map_eq_nil_iff.1 h0)]⟩

private theorem got_append {added os : List (Entry ts)} (t : ts.One) :
    Got (added.filter (·.topic == t)) (os.filter (·.topic == t)) ((added ++ os).filter (·.topic == t)) :=
  ⟨by rw [List.filter_append], fun h => by rw [List.filter_append, h, List.nil_append]⟩

/-! ## What each turn adds -/

/-- Those of `new ++ old` that have been heard now and had not before. -/
def newlyHeard (new : List (Entry ts)) (old : List (Entry ts)) (heard : Std.HashSet (Key ts)) :
    Option (Key ts) → List (Entry ts)
  | none => new.filter fun e => heard.contains e.key
  | some key => (new.filter fun e => (heard.insert key).contains e.key) ++
      old.filter fun e => e.key == key && !heard.contains e.key

def Act.heardKey : Act s → Option (Key ts)
  | .arrival _ key => some key
  | _ => none

/-- What an act does, worked out once for all that is asked of it. -/
structure Did (ts : Topics) where
  outcome : Outcome
  says : List (ts.One × Val)
  view : View ts

def Did.of (v : View ts) (a : Act s) : Did ts :=
  let outcome := a.outcome v
  let says := Act.told s outcome.events
  { outcome, says, view := ⟨v.toShared.say says, a.left v outcome.events⟩ }

/-- It is what `Meaning` says of the act. -/
theorem Did.of_eq (v : View ts) (a : Act s) : Did.of v a = ⟨a.outcome v, a.says v, after v (.own a)⟩ := rfl

def addedOwn (v : View ts) (a : Act s) (did : Did ts) : Added ts :=
  let new := v.leaving did.says
  { sent := new, heard := newlyHeard new v.sent v.heard (Act.heardKey a)
    events := did.outcome.events.map (⟨·, v.now⟩) }

def addedOther (v : View ts) (messages : List (ts.One × Val)) : Added ts :=
  let new := v.leaving messages
  { sent := new, heard := newlyHeard new v.sent v.heard none, events := [] }

private theorem filter_or {α : Type} (p q : α → Bool) : ∀ xs : List α,
    (xs.filter fun x => p x || q x).Perm ((xs.filter fun x => q x && !p x) ++ xs.filter p)
  | [] => .refl _
  | x :: xs => by
      have ih := filter_or p q xs
      cases hp : p x <;> cases hq : q x <;> simp only [List.filter_cons, hp, hq, Bool.or_false, Bool.or_true,
        Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, ite_true, Bool.false_eq_true, ite_false]
      · exact ih
      · exact ih.cons _
      · exact (ih.cons _).trans List.perm_middle.symm
      · exact (ih.cons _).trans List.perm_middle.symm

private theorem filter_or_nil {α : Type} {p q : α → Bool} {xs : List α} (h : (xs.filter fun x => q x && !p x) = []) :
    (xs.filter fun x => p x || q x) = xs.filter p := by
  apply List.filter_congr
  intro x hx
  have := List.filter_eq_nil_iff.1 h x hx
  cases hp : p x <;> cases hq : q x <;> simp_all

private theorem got_heard {new old : List (Entry ts)} {heard : Std.HashSet (Key ts)} {key : Option (Key ts)}
    (sel : Entry ts → Bool) : Got ((newlyHeard new old heard key).filter sel)
      ((old.filter fun e => heard.contains e.key).filter sel)
      (((new ++ old).filter fun e => (key.elim heard heard.insert).contains e.key).filter sel) := by
  cases key with
  | none =>
    simp only [newlyHeard, Option.elim, List.filter_append]
    exact ⟨.refl _, fun h => by rw [h, List.nil_append]⟩
  | some key =>
    have same : ∀ e : Entry ts, ((heard.insert key).contains e.key && sel e) =
        ((heard.contains e.key && sel e) || (e.key == key && sel e)) := fun e => by
      rw [Std.HashSet.contains_insert]
      have : (key == e.key) = (e.key == key) := by rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; exact eq_comm
      rw [this]
      cases e.key == key <;> cases heard.contains e.key <;> cases sel e <;> rfl
    have less : ∀ e : Entry ts, ((e.key == key && !heard.contains e.key) && sel e) =
        ((e.key == key && sel e) && !(heard.contains e.key && sel e)) := fun e => by
      cases e.key == key <;> cases heard.contains e.key <;> cases sel e <;> rfl
    simp only [newlyHeard, Option.elim, List.filter_append, List.filter_filter, Bool.and_comm (sel _)]
    simp only [same, less]
    exact ⟨by rw [List.append_assoc]; exact .append_left _ (filter_or ..), fun h => by
      rw [List.append_eq_nil_iff] at h
      rw [h.1, List.nil_append]; exact filter_or_nil h.2⟩

/-- What a turn leaves is what was there and what it added. -/
structure Grows (a : Added ts) (v v' : View ts) : Prop where
  sent : v'.sent = a.sent ++ v.sent
  heard : ∀ sel : Entry ts → Bool, Got (a.heard.filter sel)
    ((v.sent.filter fun e => v.heard.contains e.key).filter sel)
    ((v'.sent.filter fun e => v'.heard.contains e.key).filter sel)
  events : v'.events = a.events ++ v.events

theorem own_grows (a : Act s) : Grows (addedOwn v a (.of v a)) v (after v (.own a)) :=
  ⟨rfl, fun sel => by
    have h := got_heard (new := v.leaving (a.says v)) (old := v.sent) (heard := v.heard) (key := Act.heardKey a) sel
    cases a <;> exact h, rfl⟩

theorem other_grows (p : Party ts) (ms : List (ts.One × Val)) :
    Grows (addedOther v ms) v (after (s := s) v (.other p ms)) := ⟨rfl, got_heard (key := none), rfl⟩

private theorem grows_past {x : Val} {a : Added ts} {v' : View ts} (h : Grows a v v') :
    Is x a.look v.ownPast v'.ownPast := by
  refine ⟨_, _, rfl, rfl, got_past fun t => ?_, got_past fun t => h.heard _, ?_, trivial⟩
  · rw [h.sent]; exact got_append t
  · rw [h.events, List.map_append]
    exact grown_is (.refl _) fun h0 => by rw [h0]; rfl

/-! ## The past, kept from step to step -/

/-- The `OwnPast` of a state, built once and added to. -/
structure Pasts (v : View ts) where
  sent : Val
  heard : Val
  events : List Val
  sent_eq : sent = asPast v.sent
  heard_eq : heard = asPast (v.sent.filter fun e => v.heard.contains e.key)
  events_eq : events = v.events.map (·.val)

def Pasts.val (k : Pasts v) : Val := .con 0 [k.sent, k.heard, .bag k.events]

theorem Pasts.val_eq (k : Pasts v) : k.val = v.ownPast := by
  rw [Pasts.val, k.sent_eq, k.heard_eq, k.events_eq]; rfl

def Pasts.of (v : View ts) : Pasts v := ⟨_, _, _, rfl, rfl, rfl⟩

/-- Each bag with what it got. -/
def addPast (added : List (Entry ts)) : List ts.One → List Val → List Val
  | t :: topics, b :: bags =>
      .bag ((added.filter (·.topic == t)).map (·.toTimed.val) ++ b.items) :: addPast added topics bags
  | _, _ => []

private theorem addPast_eq {added old : List (Entry ts)} : ∀ topics : List ts.One,
    addPast added topics (topics.map fun t => .bag ((old.filter (·.topic == t)).map (·.toTimed.val))) =
      topics.map fun t => .bag (((added ++ old).filter (·.topic == t)).map (·.toTimed.val))
  | [] => rfl
  | t :: topics => by
      rw [List.map_cons, addPast, addPast_eq topics, List.map_cons, List.filter_append, List.map_append]; rfl

/-- The bags of a `Past`. -/
def bagsOf : Val → List Val
  | .con _ bags => bags
  | _ => []

def Pasts.next (k : Pasts v) {a : Added ts} {v' : View ts} (h : Grows a v v') : Pasts v' where
  sent := if a.sent.isEmpty then k.sent else .con 0 (addPast a.sent (List.finRange ts.length) (bagsOf k.sent))
  heard := if a.heard.isEmpty then k.heard else asPast (v'.sent.filter fun e => v'.heard.contains e.key)
  events := a.events.map (·.val) ++ k.events
  sent_eq := by
    rw [h.sent, k.sent_eq]
    split
    · rename_i h0; rw [List.isEmpty_iff.1 h0]; rfl
    · exact congrArg (Val.con 0) (addPast_eq _)
  heard_eq := by
    split
    · rename_i h0
      have := (h.heard fun _ => true).same (by rw [List.isEmpty_iff.1 h0]; rfl)
      rw [List.filter_eq_self.2 fun _ _ => rfl, List.filter_eq_self.2 fun _ _ => rfl] at this
      rw [k.heard_eq, this]
    · rfl
  events_eq := by rw [h.events, k.events_eq, List.map_append]

/-- The same state at another time. -/
def Pasts.wait (k : Pasts v) (n : Nat) : Pasts (v.wait n) := ⟨k.sent, k.heard, k.events, k.sent_eq, k.heard_eq, k.events_eq⟩

/-! ## The rules -/

/-- Each judged `always` rule holds. -/
def Holds (s : Service ts) (others : List (Party ts)) (v : View ts) : Prop :=
  ∀ r, r ∈ judgedAlways s others → holds r.holds (v.data, v.ownPast, ()) = true

/-- Those of the rules that no longer hold. The types they take are made once for all of them. -/
private def nowBroken {takes : List Ty} (rules : List (Rule takes)) (looks : Env Looks takes) (before after : Env Run takes) :
    List String := (rules.filter fun r => !still r.holds looks before after).map (·.name)

/-- The `always` rules that a step broke, all of them having held before. The pasts are made where there is a rule. -/
def alwaysBroken (rules : List (Rule [s.data, .ownPast ts s.event])) (data : Look) (a : Added ts)
    (d d' : Val) (past past' : Unit → Val) : List Target :=
  if rules.isEmpty then [] else
    let looks : Env Looks [s.data, .ownPast ts s.event] := (data, a.look, ())
    (nowBroken rules looks (d, past (), ()) (d', past' (), ())).map .always

theorem alwaysBroken_eq {a : Added ts} {v' : View ts} (g : Grows a v v') {data : Look}
    (hd : ∀ x, Is x data v.data v'.data) (h : Holds s others v) :
    alwaysBroken (s := s) (judgedAlways s others) data a v.data v'.data (fun _ => v.ownPast) (fun _ => v'.ownPast) =
      (fail (judgedAlways s others) (v'.data, v'.ownPast, ())).map .always := by
  unfold alwaysBroken
  split
  · rename_i h0; rw [List.isEmpty_iff.1 h0]; rfl
  unfold nowBroken fail
  refine congrArg (List.map _ <| List.map _ ·) (List.filter_congr fun r hr => ?_)
  have looks : Always (ctx := [s.data, .ownPast ts s.event]) (data, a.look, PUnit.unit)
      (v.data, v.ownPast, PUnit.unit) (v'.data, v'.ownPast, PUnit.unit) := fun x => ⟨hd x, grows_past g, trivial⟩
  exact congrArg (!·) (still_iff r.holds looks (h r hr))

/-- What a party breaks as it says this. The past is made only where a promise is about one of these messages. -/
def brokenWord (p : Party ts) (sh : Shared ts) (ms : List (ts.One × Val)) : List Target :=
  if p.sends.all fun x => x.promises.isEmpty || ms.all (·.1 != x.topic) then [] else brokenBySaying p sh ms

theorem brokenWord_eq (p : Party ts) (sh : Shared ts) (ms : List (ts.One × Val)) :
    brokenWord p sh ms = brokenBySaying p sh ms := by
  unfold brokenWord
  split
  · rename_i h
    refine (List.flatMap_eq_nil_iff.2 fun e he => List.flatMap_eq_nil_iff.2 fun x hx => ?_).symm
    obtain ⟨⟨m, i⟩, hm, rfl⟩ := List.mem_map.1 he
    have hm := List.fst_mem_of_mem_zipIdx hm
    obtain ⟨hx, ht⟩ := List.mem_filter.1 hx
    rcases Bool.or_eq_true_iff.1 (List.all_eq_true.1 h x hx) with h | h
    · simp [fail, List.isEmpty_iff.1 h]
    · have := List.all_eq_true.1 h m hm
      simp_all
  · rfl

/-- Rules of a service, chosen once for all that is asked of them. -/
structure Rules (s : Service ts) where
  party : Party ts
  always : List (Rule [s.data, .ownPast ts s.event])
  own : List (OwnDeadline ts s.event)

/-- Those that a log can judge. -/
def judgedRules (s : Service ts) (others : List (Party ts)) : Rules s :=
  ⟨judgedParty s others, judgedAlways s others, judgedOwn s others⟩

/-- The same once they are chosen. -/
abbrev Judged (s : Service ts) (others : List (Party ts)) := { rules : Rules s // rules = judgedRules s others }

/-- Those of the rules that an act breaks, where they held before it. -/
def brokenOwn (rules : Rules s) (a : Act s) (v : View ts) (did : Did ts) (past past' : Unit → Val) : List Target :=
  let v' := did.view
  (alwaysBroken rules.always (.between s.data v.data v'.data) (addedOwn v a did) v.data v'.data past past' ++ tooLate s v') ++
    (brokenWord rules.party v.toShared did.says ++ brokenEnsures s v v' a did.outcome ++ brokenTime s v v' a)

/-- The same where others say this. -/
def brokenOther (rules : Rules s) (ms : List (ts.One × Val)) (v v' : View ts) (past past' : Unit → Val) : List Target :=
  alwaysBroken rules.always (.val v.data) (addedOther v ms) v.data v'.data past past' ++ tooLate s v'

/-- The same where time goes by. No `always` rule is asked, since none can see that. -/
def brokenWait (rules : Rules s) (n : Nat) (v : View ts) (past : Unit → Val) : List Target :=
  tooLate s (v.wait n) ++ (missed rules.party v.toShared n ++ missedAmong rules.own v (past ()) n)

/-! ## It is what the meaning says of the judged rules -/

/-- The first list has what the second has, but for rules that are not judged. -/
structure Judges (s : Service ts) (others : List (Party ts)) (told broken : List Target) : Prop where
  true_ : ∀ x, x ∈ told → x ∈ broken
  all : ∀ x, x ∈ broken → x ∈ told ∨ x ∈ notJudged s others

private theorem Judges.append {a b a' b' : List Target} (h : Judges s others a b) (h' : Judges s others a' b') :
    Judges s others (a ++ a') (b ++ b') where
  true_ x hx := by
    rw [List.mem_append] at hx ⊢; exact hx.imp (h.true_ x) (h'.true_ x)
  all x hx := by
    rw [List.mem_append] at hx ⊢
    rcases hx with hx | hx
    · exact (h.all x hx).imp_left .inl
    · exact (h'.all x hx).imp_left .inr

private theorem Judges.refl (a : List Target) : Judges s others a a := ⟨fun _ => id, fun _ => .inl⟩

private theorem mem_notJudged {x : Target} : x ∈ notJudged s others ↔
    (∃ o, o ∈ s.outputs ∧ ∃ r, r ∈ o.promises ∧ promiseLogged s others r = false ∧
      Target.promise (ts.get o.topic).name r.name = x) ∨
    (∃ r, r ∈ s.always ∧ alwaysLogged s others r = false ∧ Target.always r.name = x) ∨
    (∃ d, d ∈ s.deadlines ∧ doneLogged s others d.done = false ∧ Target.deadline d.name = x) ∨
    (∃ d, d ∈ s.ownDeadlines ∧ ownDoneLogged s others d.done = false ∧ Target.deadline d.name = x) := by
  simp only [notJudged, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.not_eq_true',
    and_assoc, or_assoc]

private theorem always_judges {e : Env Run [s.data, .ownPast ts s.event]} :
    Judges s others ((fail (judgedAlways s others) e).map .always) ((fail s.always e).map .always) := by
  constructor <;> intro x hx <;>
    simp only [fail, judgedAlways, List.map_map, List.mem_map, List.mem_filter, Function.comp] at hx ⊢
  · obtain ⟨r, ⟨⟨h, _⟩, hf⟩, rfl⟩ := hx; exact ⟨r, ⟨h, hf⟩, rfl⟩
  · obtain ⟨r, ⟨h, hf⟩, rfl⟩ := hx
    cases hj : alwaysLogged s others r with
    | true => exact .inl ⟨r, ⟨⟨h, hj⟩, hf⟩, rfl⟩
    | false => exact .inr (mem_notJudged.2 (.inr (.inl ⟨r, h, hj, rfl⟩)))

private theorem saying_judges {sh : Shared ts} {ms : List (ts.One × Val)} :
    Judges s others (brokenBySaying (judgedParty s others) sh ms) (brokenBySaying s.party sh ms) := by
  constructor <;> intro x hx <;>
    simp only [brokenBySaying, brokenPromises, judgedParty, fail, List.mem_flatMap, List.mem_map, List.mem_filter,
      Service.party] at hx ⊢
  · obtain ⟨e, he, y, ⟨⟨z, hz, rfl⟩, ht⟩, n, ⟨r, ⟨hr, hf⟩, rfl⟩, rfl⟩ := hx
    replace hr := (List.mem_filter.1 hr).1
    exact ⟨e, he, z, ⟨hz, ht⟩, _, ⟨r, ⟨hr, hf⟩, rfl⟩, rfl⟩
  · obtain ⟨e, he, z, ⟨⟨o, ho, rfl⟩, ht⟩, n, ⟨r, ⟨hr, hf⟩, rfl⟩, rfl⟩ := hx
    cases hj : promiseLogged s others r with
    | true => exact .inl ⟨e, he, _, ⟨⟨_, ⟨o, ho, rfl⟩, rfl⟩, ht⟩, _, ⟨r, ⟨List.mem_filter.2 ⟨hr, hj⟩, hf⟩, rfl⟩, rfl⟩
    | false => exact .inr (mem_notJudged.2 (.inl ⟨o, ho, r, hr, hj, rfl⟩))

private theorem missed_judges {sh : Shared ts} {n : Nat} :
    Judges s others (missed (judgedParty s others) sh n) (missed s.party sh n) := by
  constructor <;> intro x hx <;>
    simp only [missed, judgedParty, Service.party, List.mem_map, List.mem_filter] at hx ⊢
  · obtain ⟨d, ⟨⟨h, _⟩, hf⟩, rfl⟩ := hx; exact ⟨d, ⟨h, hf⟩, rfl⟩
  · obtain ⟨d, ⟨h, hf⟩, rfl⟩ := hx
    cases hj : doneLogged s others d.done with
    | true => exact .inl ⟨d, ⟨⟨h, hj⟩, hf⟩, rfl⟩
    | false => exact .inr (mem_notJudged.2 (.inr (.inr (.inl ⟨d, h, hj, rfl⟩))))

private theorem missedOwn_judges {n : Nat} :
    Judges s others (missedAmong (judgedOwn s others) v v.ownPast n) (missedOwn s v n) := by
  constructor <;> intro x hx <;>
    simp only [missedAmong, missedOwn, judgedOwn, List.mem_map, List.mem_filter] at hx ⊢
  · obtain ⟨d, ⟨⟨h, _⟩, hf⟩, rfl⟩ := hx; exact ⟨d, ⟨h, hf⟩, rfl⟩
  · obtain ⟨d, ⟨h, hf⟩, rfl⟩ := hx
    cases hj : ownDoneLogged s others d.done with
    | true => exact .inl ⟨d, ⟨⟨h, hj⟩, hf⟩, rfl⟩
    | false => exact .inr (mem_notJudged.2 (.inr (.inr (.inr ⟨d, h, hj, rfl⟩))))

private theorem own_always (h : Holds s others v) (a : Act s) :
    alwaysBroken (judgedAlways s others) (.between s.data v.data (after v (.own a)).data)
      (addedOwn v a ⟨a.outcome v, a.says v, after v (.own a)⟩) v.data (after v (.own a)).data (fun _ => v.ownPast)
      (fun _ => (after v (.own a)).ownPast) =
    (fail (judgedAlways s others) ((after v (.own a)).data, (after v (.own a)).ownPast, ())).map .always :=
  alwaysBroken_eq (own_grows a) (fun _ => between_sound ..) h

theorem own_judges (h : Holds s others v) (a : Act s) :
    Judges s others (brokenOwn (judgedRules s others) a v (.of v a) (fun _ => v.ownPast) fun _ => (after v (.own a)).ownPast)
      (broken s v (.own a)) := by
  unfold brokenOwn broken brokenNow judgedRules
  dsimp only [Did.of_eq]
  rw [own_always h, brokenWord_eq]
  exact (always_judges.append (.refl _)).append ((saying_judges.append (.refl _)).append (.refl _))

theorem other_judges (h : Holds s others v) (p : Party ts) (ms : List (ts.One × Val)) :
    Judges s others (brokenOther (judgedRules s others) ms v (after (s := s) v (.other p ms)) (fun _ => v.ownPast)
      fun _ => (after (s := s) v (.other p ms)).ownPast) (broken s v (.other p ms)) := by
  unfold brokenOther broken brokenNow judgedRules
  dsimp only
  rw [alwaysBroken_eq (other_grows p ms) (data := .val v.data) (fun _ => by rw [Is]; exact ⟨rfl, rfl⟩) h]
  exact always_judges.append (.refl _)

theorem wait_judges (h : Holds s others v) (n : Nat) :
    Judges s others (brokenWait (judgedRules s others) n v fun _ => v.ownPast) (brokenByWaiting s v n) := by
  unfold brokenWait brokenByWaiting brokenNow judgedRules
  refine .append ?_ (missed_judges.append missedOwn_judges)
  have := (always_judges (s := s) (others := others) (e := (v.data, v.ownPast, ()))).append (.refl (tooLate s (v.wait n)))
  have none : (fail (judgedAlways s others) (v.data, v.ownPast, ())).map Target.always = [] := by
    simp only [fail, List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro r hr; rw [h r hr]; exact nofun
  rw [none, List.nil_append] at this
  exact this

/-! ## What held still holds where nothing was broken -/

private theorem holds_of_nil {e : View ts}
    (h : (fail (judgedAlways s others) (e.data, e.ownPast, ())).map Target.always = []) : Holds s others e := by
  intro r hr
  simp only [fail, List.map_eq_nil_iff, List.filter_eq_nil_iff, Bool.not_eq_true', Bool.not_eq_false] at h
  exact h r hr

theorem own_holds (h : Holds s others v) (a : Act s)
    (hb : brokenOwn (judgedRules s others) a v (.of v a) (fun _ => v.ownPast) (fun _ => (after v (.own a)).ownPast) = []) :
    Holds s others (after v (.own a)) := by
  unfold brokenOwn judgedRules at hb
  dsimp only [Did.of_eq] at hb
  rw [own_always h] at hb
  exact holds_of_nil (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 hb).1).1

theorem other_holds (h : Holds s others v) (p : Party ts) (ms : List (ts.One × Val))
    (hb : brokenOther (judgedRules s others) ms v (after (s := s) v (.other p ms)) (fun _ => v.ownPast)
      (fun _ => (after (s := s) v (.other p ms)).ownPast) = []) : Holds s others (after (s := s) v (.other p ms)) := by
  unfold brokenOther judgedRules at hb
  dsimp only at hb
  rw [alwaysBroken_eq (other_grows p ms) (data := .val v.data) (fun _ => by rw [Is]; exact ⟨rfl, rfl⟩) h] at hb
  exact holds_of_nil (List.append_eq_nil_iff.1 hb).1

/-- At the start each rule is asked in whole. -/
def brokenStart (rules : Rules s) (v : View ts) (past : Val) : List Target :=
  (fail rules.always (v.data, past, ())).map .always ++ tooLate s v

theorem start_judges : Judges s others (brokenStart (judgedRules s others) v v.ownPast) (brokenNow s v) :=
  always_judges.append (.refl _)

theorem start_holds (hb : brokenStart (judgedRules s others) v v.ownPast = []) : Holds s others v :=
  holds_of_nil (List.append_eq_nil_iff.1 hb).1

end Tazuna.Verify
