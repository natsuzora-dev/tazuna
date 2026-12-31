import Next.Meaning.Run
import Next.Meaning.Fit

/-! Small services that go wrong in one way each: circles between parties, circles in time, and
instants that are over. Each says what the meaning answers there. -/

namespace Tazuna.Meaning.Odd

open Tazuna.Core

/-! Every message is an instant, so a message can name a time. -/

@[reducible] def topics : Topics := [⟨"go", .instant⟩, ⟨"left", .instant⟩, ⟨"right", .instant⟩]
@[reducible] def go : topics.One := ⟨0, by decide⟩
@[reducible] def left : topics.One := ⟨1, by decide⟩
@[reducible] def right : topics.One := ⟨2, by decide⟩

variable {ctx : List Ty}

private def ms (n : Int) : Term ctx .duration := Term.op .durationMilliseconds (Term.args1 (.int n))
private def isEmpty {a : Ty} (b : Term ctx (.bag a)) : Term ctx .bool :=
  Term.same (Term.op (.bagSize a) (Term.args1 b)) (.int 0)
private def someSent (past : Term ctx (.past topics)) (t : topics.One) : Term ctx .bool :=
  Term.not (isEmpty (Term.history past t))

private def asker : Party topics := { name := "asker", sends := [{ topic := go, promises := [] }], deadlines := [] }

/-! ## Two that wait for each other

After `go` each owes its word, and each says it only when it has heard the other's. -/

@[reducible] def Said : Ty := .record "Said" (.cons none .instant .nil)

private def waiter (mine theirs : topics.One) (hm : topics.message mine = .instant) (within : Int) :
    Service topics where
  name := "waiter"
  data := .nil
  event := Said
  start := Term.nilV
  apply := Term.v0
  hears := [{ name := "hear", topic := theirs, lateBy := .atMost 1,
              events := .leaf [Term.rcd (Term.args1 (Term.field 0 Term.v2))] }]
  outputs := [{ topic := mine, promises := [], messages := hm ▸ Term.bagOf [Term.field 0 Term.v0] }]
  deadlines := [{ name := "in_time", after := go, due := Term.some_ (Term.later Term.v1 (ms within))
                  done := someSent Term.v1 mine }]

private def l (within : Int) : Service topics := waiter left right rfl within
private def r (within : Int) : Service topics := waiter right left rfl within

private def goes {s p : _} : Turn s [asker, p] := .other ⟨0, by simp⟩ [(go, .n 0)]

-- Both owe it at the same instant. Neither may rest on the other in it, so both are to blame.
#guard brokenAfter (l 10) [asker, (r 10).party] 0 [goes, .wait 10] none == [.deadline "in_time"]
#guard brokenAfter (r 10) [asker, (l 10).party] 0 [goes, .wait 10] none == [.deadline "in_time"]
-- Where one owes it a millisecond earlier, that one is to blame, and the other has an excuse.
#guard brokenAfter (l 9) [asker, (r 10).party] 0 [goes, .wait 9] none == [.deadline "in_time"]
#guard (brokenAfter (r 10) [asker, (l 9).party] 0 [goes, .wait 10] none).isEmpty
#guard (runFrom (r 10) [asker, (l 9).party] 0 [goes, .wait 10]).any (·.theirs == [.deadline "in_time"])

/-! ## Two messages that vouch for each other -/

private def hasOther (name : String) (t : topics.One) : Rule [.instant, .instant, .past topics] :=
  ⟨name, someSent Term.v2 t⟩

private def voucher : Party topics where
  name := "voucher"
  sends := [{ topic := left, promises := [hasOther "with_right" right] },
    { topic := right, promises := [hasOther "with_left" left] }]
  deadlines := []

private def nothing : Shared topics := { now := 0, step := 0, sent := [] }

-- Together each has the other beside it. One alone breaks its word, and so do two one after the other.
#guard brokenBySaying voucher nothing [(left, .n 1), (right, .n 1)] == []
#guard brokenBySaying voucher nothing [(left, .n 1)] == [.promise "left" "with_right"]
-- A message is not its own witness.
#guard brokenBySaying { voucher with sends := [{ topic := left, promises := [hasOther "with_left" left] }] }
  nothing [(left, .n 1)] == [.promise "left" "with_left"]

/-! ## An instant that is over at the sending -/

/-- The message says itself when it wants its answer. -/
private def onTime : Party topics where
  name := "on_time"
  sends := [{ topic := right, promises := [] }]
  deadlines := [{ name := "answered", after := left, due := Term.some_ Term.v0, done := someSent Term.v1 right }]

private def late : Shared topics := { nothing with now := 100 }

-- Asked at 100 for an answer by 7: it is owed in the instant of the asking, and judged once, at its end.
#guard missed onTime (late.say [(left, .n 7)]) 1 == [.deadline "answered"]
#guard missed onTime ((late.say [(left, .n 7)]).say [(right, .n 0)]) 1 == []
#guard missed onTime ((late.say [(left, .n 7)]).wait 1) 1000 == []

/-! ## Rows of timers -/

/-- Rows on two sides, each with its time. A row that fires goes to the other side, `later`
milliseconds on. -/
@[reducible] def Side : Ty := .table .id .instant
@[reducible] def Sides : Ty := .record "Sides" (.cons (some "a") Side (.cons (some "b") Side .nil))
@[reducible] def Moved : Ty := .data "Moved"
  (.cons "ToA" (.cons none .id (.cons none .instant .nil)) (.cons "ToB" (.cons none .id (.cons none .instant .nil)) .nil))
@[reducible] def Anyone : Ty := .data "Anyone" (.cons "Anyone" .nil .nil)

private def putIn (t : Term ctx Side) (k : Term ctx .id) (v : Term ctx .instant) : Term ctx Side :=
  Term.op (.tableInsert .id .instant rfl) (Term.args3 t k v)
private def out (t : Term ctx Side) (k : Term ctx .id) : Term ctx Side :=
  Term.op (.tableDelete .id .instant rfl) (Term.args2 t k)

private def side (name : String) (rows : Term [Sides] Side) (lateBy : Delay)
    (event : Term [Sides, .row .id .instant, .step] Moved) : Timer Sides Moved :=
  { name, key := .id, value := .instant, rows, due := Term.some_ Term.v0, lateBy, events := .leaf [event] }

private def rowKey : Term [Sides, .row .id .instant, .step] .id := Term.field 0 Term.v1
private def rowTime (later : Int) : Term [Sides, .row .id .instant, .step] .instant :=
  Term.later (Term.field 1 Term.v1) (ms later)

private def swing (later : Int) (lateBy : Delay := .atMost 0) : Service topics where
  name := "swing"
  start := Term.rcd (Term.args2 (Term.op (.tableNew .id .instant rfl) .nil) (Term.op (.tableNew .id .instant rfl) .nil))
  apply := .case (Term.v1 : Term [Sides, Moved] Moved)
    (.cons (Term.rcd (Term.args2 (putIn (Term.field 0 (Term.v2 : Term _ Sides)) Term.v0 Term.v1)
        (out (Term.field 1 (Term.v2 : Term _ Sides)) Term.v0)))
    (.cons (Term.rcd (Term.args2 (out (Term.field 0 (Term.v2 : Term _ Sides)) Term.v0)
        (putIn (Term.field 1 (Term.v2 : Term _ Sides)) Term.v0 Term.v1))) .nil))
  commands := [{
    name := "put", caller := Anyone, payload := .instant, refusal := .nil
    allows := .bool true, requires := [], ensures := []
    events := .leaf (.ok [Term.inj 0 rfl (Term.args2
      (Term.op (.newId str!"row") (Term.args1 (Term.field 1 Term.v2))) (Term.field 1 Term.v1))]) }]
  timers := [side "a_to_b" (Term.field 0 Term.v0) lateBy (Term.inj 1 rfl (Term.args2 rowKey (rowTime later))),
    side "b_to_a" (Term.field 1 Term.v0) lateBy (Term.inj 0 rfl (Term.args2 rowKey (rowTime later)))]

private def puts {n : Int} {d : Delay} (at_ : Int) : Act (swing n d) :=
  .command ⟨0, by simp [swing]⟩ (.con 0 [.con 0 [], .n at_])
private def fires {n : Int} {d : Delay} : Act (swing n d) := .fire ⟨0, by simp [swing]⟩ (.id (.made 0 str!"row"))

private def day : Int := 86400000

-- A row made today that was due yesterday: its timer did not do what its `late_by` says.
#guard brokenAfter (swing 1) [] day [] (some (puts 0)) == [.rowTooLate "a_to_b"]
#guard brokenAfter (swing 1) [] day [] (some (puts day)) == []
#guard brokenAfter (swing 1 (.atMost 86400000)) [] day [] (some (puts 0)) == []
-- A timer without a limit owes nothing, so no row is too late for it.
#guard brokenAfter (swing 1 .noLimit) [] day [] (some (puts 0)) == []

-- Two timers that feed each other in one instant: the first firing is already to blame, and no run of
-- them has to be followed to its end. A millisecond later is fine.
#guard brokenAfter (swing 0) [] 0 [.own (puts 5), .wait 5] (some fires) == [.timeStands]
#guard brokenAfter (swing 1) [] 0 [.own (puts 5), .wait 5] (some fires) == []
#guard brokenAfter (swing 0 .noLimit) [] 0 [.own (puts 5), .wait 5] (some fires) == []

/-! ## A company whose promises forbid what it owes -/

private def mute : Party topics where
  name := "mute"
  sends := [{ topic := right, promises := [⟨"never", .bool false⟩] }]
  deadlines := [{ name := "answers", after := left, due := Term.some_ Term.v1, done := someSent Term.v1 right }]

/-- What it may say with its promises kept is nothing at all. -/
private theorem mute_silent {sh : Shared topics} : ∀ {messages}, canSay mute sh messages = true →
    brokenBySaying mute sh messages = [] → messages = []
  | [], _, _ => rfl
  | (t, m) :: rest, hc, hb => by
    have ht : right = t := by
      have := (List.all_eq_true.1 hc) (t, m) (by simp)
      simpa [mute] using (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 this).1).1
    subst ht
    have := List.flatMap_eq_nil_iff.1 hb _ (List.mem_map.2 ⟨((right, m), 0), by simp, rfl⟩)
    have := List.flatMap_eq_nil_iff.1 this ⟨right, [⟨"never", .bool false⟩]⟩ (by simp [mute])
    simp [fail, holds, run, eval, Domain.bool, Val.toBool] at this

/-- So once an answer is owed it cannot be given, and the question of the spec is not true. Without that
question the clock would stand still there, and all that is due later would hold for nothing. -/
theorem mute_cannot {sh : Shared topics} (d : Deadline topics) (hd : d ∈ mute.deadlines)
    (owed : unmetOf d sh 1 ≠ []) : ¬ CanMeet mute [mute] sh := by
  intro can
  obtain ⟨e, es, he⟩ := List.exists_cons_of_ne_nil owed
  obtain ⟨messages, hs, hp, hno, _⟩ := can d hd e (by rw [he]; simp)
  rw [mute_silent hs hp] at hno
  exact hno (show e ∈ unmetOf d sh 1 by rw [he]; simp)

#guard mute.deadlines.any fun d => (unmetOf d (nothing.say [(left, .n 0)]) 1).length == 1

/-! ## What `Check` refuses -/

private def hasty : Service topics :=
  { l 10 with hears := [{ name := "hear", topic := right, lateBy := .atMost 0, events := .leaf [] },
                        { name := "again", topic := right, lateBy := .noLimit, events := .leaf [] }] }
private def keeper : Service topics :=
  { name := "keeper", data := .bool, event := .step, start := .bool false, apply := Term.v0
    always := [⟨"is_true", Term.v0⟩, ⟨"is_true", .bool true⟩] }

#guard unfitService hasty == [.heardTwice "waiter" "right", .noDelay "waiter" "hear"]
#guard unfitService keeper == [.keepsStep (.event "keeper"), .startBreaks "keeper" (.always "is_true"),
  .sameName (.always "keeper") "is_true"]

end Tazuna.Meaning.Odd
