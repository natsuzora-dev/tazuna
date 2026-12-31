import Next.Questions.Samples.Write

/-! Patients book a time with a doctor, the insurer is asked whether it pays, and who missed an
appointment is texted, unless the doctor is closed. -/

namespace Tazuna.Questions.Clinic

open Tazuna.Core Tazuna.Meaning

@[reducible] def Sign : Ty := .data "Sign" (.cons "Open" .nil (.cons "Closed" .nil .nil))
@[reducible] def Three : Fields :=
  .cons (some "appointment") .id (.cons (some "patient") .id (.cons (some "doctor") .id .nil))
@[reducible] def News : Ty := .data "News"
  (.cons "Booked" (.cons (some "appointment") .id (.cons (some "patient") .id (.cons (some "doctor") .id
    (.cons (some "at") .instant .nil))))
  (.cons "Cancelled" (.cons (some "appointment") .id .nil)
  (.cons "Missed" Three (.cons "Attended" (.cons (some "appointment") .id .nil) .nil))))
@[reducible] def SignTurned : Ty := .record "SignTurned"
  (.cons (some "doctor") .id (.cons (some "to") Sign (.cons (some "number") .int .nil)))
@[reducible] def Question : Ty := .record "Question" (.cons (some "appointment") .id (.cons (some "patient") .id .nil))
@[reducible] def Reply : Ty := .data "Reply" (.cons "Pays" (.cons (some "asked") Question .nil)
  (.cons "DoesNotPay" (.cons (some "asked") Question .nil) .nil))
@[reducible] def Text : Ty := .record "Text" Three
@[reducible] def topics : Topics :=
  [⟨"news", News⟩, ⟨"signs", SignTurned⟩, ⟨"questions", Question⟩, ⟨"replies", Reply⟩, ⟨"texts", Text⟩]
@[reducible] def news : topics.One := ⟨0, by decide⟩
@[reducible] def signs : topics.One := ⟨1, by decide⟩
@[reducible] def questions : topics.One := ⟨2, by decide⟩
@[reducible] def replies : topics.One := ⟨3, by decide⟩
@[reducible] def texts : topics.One := ⟨4, by decide⟩

variable {ctx : List Ty}

def missed (appointment patient doctor : Term ctx .id) : Term ctx News :=
  Term.inj 2 rfl (Term.args3 appointment patient doctor)
def appointmentOf (n : Term ctx News) : Term ctx .id :=
  .case n (on4 (fun a _ _ _ => a) (on1 (fun a => a) (on3 (fun a _ _ => a) (on1 (fun a => a) .nil))))
def isBooking (n : Term ctx News) : Term ctx .bool := .case n (on4 (fun _ _ _ _ => yes) (rest no))
def wasBooked (past : Term ctx (.past topics)) (a : Term ctx .id) : Term ctx .bool :=
  said past news fun m => Term.and (isBooking m) (Term.same (appointmentOf m) a.wk)
def hasEnded (past : Term ctx (.past topics)) (a : Term ctx .id) : Term ctx .bool :=
  said past news fun m => Term.and (Term.not (isBooking m)) (Term.same (appointmentOf m) a.wk)

def numbersGoUp : Rule [SignTurned, .instant, .past topics] :=
  ⟨"numbers_go_up", fn3 fun turn _ past => allIn (Term.history past signs) fun x =>
    Term.or (Term.ne (Term.field 0 (Term.message x)) (Term.field 0 turn : Term _ .id))
      (Term.lt (Term.field 2 (Term.message x)) (Term.field 2 turn))⟩

/-! ## Appointments -/

namespace Appointments

@[reducible] def Standing : Ty := .data "Standing"
  (.cons "Awaited" .nil (.cons "WasCancelled" .nil (.cons "WasMissed" .nil (.cons "WasAttended" .nil .nil))))
@[reducible] def Appointment : Ty := .record "Appointment"
  (.cons (some "patient") .id (.cons (some "doctor") .id (.cons (some "at") .instant (.cons (some "booked_at") .instant
    (.cons (some "paid") .bool (.cons (some "standing") Standing (.cons (some "remark") .str .nil)))))))
@[reducible] def Data : Ty := .record "Data"
  (.cons (some "appointments") (.table .id Appointment) (.cons (some "turns") (.table .id .int) .nil))
@[reducible] def Event : Ty := .data "Event"
  (.cons "WasBooked" (.cons (some "appointment") .id (.cons (some "patient") .id (.cons (some "doctor") .id
    (.cons (some "at") .instant (.cons (some "booked_at") .instant .nil)))))
  (.cons "Cancelled" (.cons (some "appointment") .id .nil)
  (.cons "InsurerAgreed" (.cons (some "appointment") .id .nil)
  (.cons "MarkedAttended" (.cons (some "appointment") .id .nil)
  (.cons "BecameMissed" Three
  (.cons "RemarkWritten" (.cons (some "appointment") .id (.cons (some "remark") .str .nil))
  (.cons "SignSet" (.cons (some "doctor") .id (.cons (some "sign") Sign (.cons (some "number") .int .nil))) .nil)))))))
@[reducible] def Caller : Ty := .data "Caller"
  (.cons "Patient" (.cons (some "id") .id .nil) (.cons "Desk" .nil (.cons "Anyone" .nil .nil)))
@[reducible] def Refusal : Ty := .data "Refusal" (.cons "DoctorTaken" .nil (.cons "TimeHasPassed" .nil
  (.cons "NoSuchAppointment" .nil (.cons "NoLongerAwaited" .nil (.cons "NotYours" .nil .nil)))))
@[reducible] def Booking : Ty := .record "Booking"
  (.cons (some "patient") .id (.cons (some "doctor") .id (.cons (some "at") .instant .nil)))
@[reducible] def Remark : Ty := .record "Remark" (.cons (some "appointment") .id (.cons (some "text") .str .nil))
@[reducible] def SignWish : Ty := .record "SignWish" (.cons (some "doctor") .id (.cons (some "sign") Sign .nil))

/-- The spec as it was first written has none of the three rules that say how the table stands to what
was told. -/
structure Mistakes where
  standsAsTold : Bool := true
  bookingsAreKnown : Bool := true
  countsAreTold : Bool := true
  booksThePast : Bool := false
  cancelsAny : Bool := false
  looksAtPatient : Bool := false
  missedLate : Nat := 1
  forgetsToPay : Bool := false

variable (m : Mistakes)

def table (d : Term ctx Data) : Term ctx (.table .id Appointment) := Term.field 0 d
def turns (d : Term ctx Data) : Term ctx (.table .id .int) := Term.field 1 d
def make (patient doctor : Term ctx .id) (at_ bookedAt : Term ctx .instant) (paid : Term ctx .bool)
    (standing : Term ctx Standing) (remark : Term ctx .str) : Term ctx Appointment :=
  Term.rcd (.cons patient (.cons doctor (.cons at_ (.cons bookedAt (Term.args3 paid standing remark)))))
def patientOf (a : Term ctx Appointment) : Term ctx .id := Term.field 0 a
def doctorOf (a : Term ctx Appointment) : Term ctx .id := Term.field 1 a
def atOf (a : Term ctx Appointment) : Term ctx .instant := Term.field 2 a
def bookedAt (a : Term ctx Appointment) : Term ctx .instant := Term.field 3 a
def paidOf (a : Term ctx Appointment) : Term ctx .bool := Term.field 4 a
def standingOf (a : Term ctx Appointment) : Term ctx Standing := Term.field 5 a
def remarkOf (a : Term ctx Appointment) : Term ctx .str := Term.field 6 a
def awaited : Term ctx Standing := Term.inj 0 rfl .nil
def cancelled : Term ctx Standing := Term.inj 1 rfl .nil
def standing (a : Term ctx Appointment) (s : Term ctx Standing) : Term ctx Appointment :=
  make (patientOf a) (doctorOf a) (atOf a) (bookedAt a) (paidOf a) s (remarkOf a)
def withTable (d : Term ctx Data) (t : Term ctx (.table .id Appointment)) : Term ctx Data :=
  Term.rcd (Term.args2 t (turns d))
def change (d : Term ctx Data) (id : Term ctx .id)
    (f : V (Appointment :: ctx) Appointment → Term (Appointment :: ctx) Appointment) : Term ctx Data :=
  .case (rowOf (table d) id) (.cons (withTable d.wk (rowPut (table d.wk) id.wk (f (bound .here)))) (.cons d.wk .nil))

def apply : Term [Data, Event] Data := fn2 fun d e => .case e
  (on5 (fun id patient doctor t booked => withTable d (rowPut (table d) id
    (make patient doctor t booked (.bool false) awaited (.str str!""))))
  (on1 (fun id => change d id fun a => standing a cancelled)
  (on1 (fun id => change d id fun a => make (patientOf a) (doctorOf a) (atOf a) (bookedAt a) (.bool true)
    (standingOf a) (remarkOf a))
  (on1 (fun id => change d id fun a => standing a (Term.inj 3 rfl .nil))
  (on3 (fun id _ _ => change d id fun a => standing a (Term.inj 2 rfl .nil))
  (on2 (fun id remark => change d id fun a => make (patientOf a) (doctorOf a) (atOf a) (bookedAt a) (paidOf a)
    (standingOf a) remark)
  (on3 (fun doctor _ number => Term.rcd (Term.args2 (table d) (rowPut (turns d) doctor number))) .nil)))))))

def isDesk {a : Ty} : Term [.ask Caller a] .bool := fn1 fun x => Term.same (who x) (Term.inj 1 rfl .nil)

abbrev Leaf := Tree (Answer Refusal Event)

def refuse {k : Nat} {cs : List Ty} (h : Ctors.at? (.cons "DoctorTaken" .nil (.cons "TimeHasPassed" .nil
    (.cons "NoSuchAppointment" .nil (.cons "NoLongerAwaited" .nil (.cons "NotYours" .nil .nil))))) k = some .nil) :
    Leaf cs := .leaf (.error (.con k h .nil))

/-- `use a <- result.try(awaited(data, id))`. -/
def whenAwaited (d : Term ctx Data) (id : Term ctx .id) (go : V (Appointment :: ctx) Appointment → Leaf (Appointment :: ctx)) :
    Leaf ctx :=
  .case (rowOf (table d) id)
    (arm1 (fun a => .ite (Term.same (standingOf a) awaited) (go a) (refuse (k := 3) rfl))
    (arm1 (fun _ => refuse (k := 2) rfl) .nil))

def book : Command Data Event where
  name := "book"
  caller := Caller
  payload := Booking
  refusal := Refusal
  allows := fn1 fun x => Term.same (who x) (Term.inj 0 rfl (Term.args1 (Term.field 0 (what x))))
  requires := []
  events := tree fun d ask step =>
    .ite (if m.booksThePast then yes else after (Term.field 2 (what ask)) (Term.field 0 step))
      (.ite (Term.not (rowsAny (table d) fun _ a => Term.and (Term.ne (standingOf a) cancelled)
          (Term.and (Term.same (doctorOf a) (Term.field 1 (what ask))) (Term.same (atOf a) (Term.field 2 (what ask))))))
        (.leaf (.ok [Term.inj 0 rfl (.cons (newId str!"appointment" step) (.cons (Term.field 0 (what ask))
          (Term.args3 (Term.field 1 (what ask)) (Term.field 2 (what ask)) (Term.field 0 step))))]))
        (refuse (k := 0) rfl))
      (refuse (k := 1) rfl)
  ensures := [⟨"one_more_appointment", fn3 fun ch _ _ => Term.same (rowsSize (table (Term.field 1 ch)))
    (Term.add (rowsSize (table (Term.field 0 ch))) (.int 1))⟩]

def cancel : Command Data Event where
  name := "cancel"
  caller := Caller
  payload := .id
  refusal := Refusal
  allows := fn1 fun x => Term.ne (who x) (Term.inj 2 rfl .nil)
  requires := []
  events := tree fun d ask _ =>
    if m.cancelsAny then .leaf (.ok [Term.inj 1 rfl (Term.args1 (what ask))]) else
    whenAwaited d (what ask) fun a =>
      .ite (Term.or (Term.same (who ask) (Term.inj 1 rfl .nil))
          (Term.same (who ask) (Term.inj 0 rfl (Term.args1 (patientOf a)))))
        (.leaf (.ok [Term.inj 1 rfl (Term.args1 (what ask))])) (refuse (k := 4) rfl)
  ensures := []

def attend : Command Data Event where
  name := "attend"
  caller := Caller
  payload := .id
  refusal := Refusal
  allows := isDesk
  requires := []
  events := tree fun d ask _ => whenAwaited d (what ask) fun _ => .leaf (.ok [Term.inj 3 rfl (Term.args1 (what ask))])
  ensures := []

def writeRemark : Command Data Event where
  name := "write_remark"
  caller := Caller
  payload := Remark
  refusal := Refusal
  allows := isDesk
  requires := []
  events := tree fun d ask _ => .case (rowOf (table d) (Term.field 0 (what ask)))
    (arm1 (fun _ => .leaf (.ok [Term.inj 5 rfl (Term.args2 (Term.field 0 (what ask)) (Term.field 1 (what ask)))]))
    (arm1 (fun _ => refuse (k := 2) rfl) .nil))
  ensures := []

def setSign : Command Data Event where
  name := "set_sign"
  caller := Caller
  payload := SignWish
  refusal := Refusal
  allows := isDesk
  requires := []
  events := tree fun d ask _ => .let_
    (.case (rowOf (turns d) (Term.field 0 (what ask)))
      (on1 (fun last => Term.add last (.int 1)) (on1 (fun _ => .int 1) .nil)))
    (.leaf (.ok [Term.inj 6 rfl (Term.args3 (Term.field 0 (what ask)) (Term.field 1 (what ask)) Term.v0)]))
  ensures := []

def hearInsurer : Hear topics Data Event where
  name := "hear_insurer"
  topic := replies
  lateBy := .noLimit
  events := tree fun d (reply : V _ Reply) _ =>
    .let_ (.case reply (on1 (fun q => Term.field 0 q) (on1 (fun q => Term.field 0 q) .nil)))
      (.case (rowOf (table d) (Term.v0 : Term _ .id))
        (arm1 (fun a => .ite (Term.same (standingOf a) awaited)
            (.case reply (arm1 (fun _ => .leaf [Term.inj 2 rfl (Term.args1 Term.v2)])
              (arm1 (fun _ => .leaf [Term.inj 1 rfl (Term.args1 Term.v2)]) .nil)))
            (.leaf []))
        (arm1 (fun _ => .leaf []) .nil)))

def insurerWasSilent : Timer Data Event where
  name := "insurer_was_silent"
  rows := fn1 fun d => table d
  due := fn1 fun a => .ite (Term.and (Term.same (standingOf a) awaited) (Term.not (paidOf a)))
    (Term.some_ (Term.later (bookedAt a) (Term.hours 2))) Term.none_
  lateBy := .atMost 600000
  events := tree fun _ row _ => .leaf (if m.forgetsToPay then [] else [Term.inj 1 rfl (Term.args1 (Term.field 0 row))])

def timeWentBy : Timer Data Event where
  name := "time_went_by"
  rows := fn1 fun d => table d
  due := fn1 fun a => .case (standingOf a) (on0 (Term.some_ (Term.later (atOf a) (Term.hours m.missedLate))) (rest Term.none_))
  lateBy := .atMost 3600000
  events := tree fun _ row _ => .leaf [Term.inj 4 rfl (Term.args3 (Term.field 0 row)
    (patientOf (Term.field 1 row)) (doctorOf (Term.field 1 row)))]

def service : Service topics where
  name := "appointments"
  data := Data
  event := Event
  start := Term.rcd (Term.args2 rows0 rows0)
  apply := apply
  commands := [book m, cancel m, attend, writeRemark, setSign]
  hears := [hearInsurer]
  timers := [insurerWasSilent m, timeWentBy m]
  outputs := [
    { topic := news
      messages := fn1 fun e => .case e
        (on5 (fun id patient doctor t _ => Term.bagOf [Term.inj 0 rfl (.cons id (Term.args3 patient doctor t))])
        (on1 (fun id => Term.bagOf [Term.inj 1 rfl (Term.args1 id)])
        (on1 (fun _ => Term.bagOf [])
        (on1 (fun id => Term.bagOf [Term.inj 3 rfl (Term.args1 id)])
        (on3 (fun id patient doctor => Term.bagOf [missed id patient doctor]) (rest (Term.bagOf [])))))))
      promises := [
        ⟨"ended_only_after_booked", fn3 fun x _ past => Term.or (isBooking x) (wasBooked past (appointmentOf x))⟩,
        ⟨"ends_at_most_once", fn3 fun x _ past => .ite (isBooking x) (Term.not (wasBooked past (appointmentOf x)))
          (Term.not (hasEnded past (appointmentOf x)))⟩] },
    { topic := questions
      messages := fn1 fun e => .case e
        (on5 (fun id patient _ _ _ => Term.bagOf [Term.rcd (Term.args2 id patient)]) (rest (Term.bagOf [])))
      promises := [] },
    { topic := signs
      messages := fn1 fun e => .case e (.cons (Term.bagOf []) (.cons (Term.bagOf []) (.cons (Term.bagOf [])
        (.cons (Term.bagOf []) (.cons (Term.bagOf []) (.cons (Term.bagOf [])
        (on3 (fun doctor sign number => Term.bagOf [Term.rcd (Term.args3 doctor sign number)]) .nil)))))))
      promises := [numbersGoUp] }]
  always := [⟨"one_patient_at_a_time", fn2 fun d _ => rowsAll (table d) fun _ one =>
      Term.or (Term.same (standingOf one) cancelled) (Term.same (rowsCount (table d) fun _ other =>
        Term.and (Term.ne (standingOf other) cancelled) (Term.and
          (Term.same (if m.looksAtPatient then patientOf other else doctorOf other)
            (if m.looksAtPatient then patientOf one else doctorOf one))
          (Term.same (atOf other) (atOf one)))) (.int 1))⟩] ++
    (if m.standsAsTold then [⟨"each_appointment_stands_as_was_told", fn2 fun d own => rowsAll (table d) fun id a =>
      Term.and (wasBooked (sentOf own) id)
        (Term.same (Term.same (standingOf a) awaited) (Term.not (hasEnded (sentOf own) id)))⟩] else []) ++
    (if m.bookingsAreKnown then [⟨"each_booking_told_is_known", fn2 fun d own =>
      allIn (Term.history (sentOf own) news) fun x => .case (Term.message x)
        (on4 (fun id _ _ t => .case (rowOf (table d) id)
          (on1 (fun a => Term.same (atOf a) t) (on1 (fun _ => no) .nil))) (rest yes))⟩] else []) ++
    (if m.countsAreTold then [⟨"no_number_told_is_above_the_count", fn2 fun d own =>
      allIn (Term.history (sentOf own) signs) fun x => .case (rowOf (turns d) (Term.field 0 (Term.message x)))
        (on1 (fun last => Term.le (Term.field 2 (Term.message x)) last) (on1 (fun _ => no) .nil))⟩] else [])
  deadlines := [{
    name := "settled_within_a_day_after_its_time"
    after := news
    due := fn2 fun x _ => .case x (on4 (fun _ _ _ t => Term.some_ (Term.later t (days 1))) (rest Term.none_))
    done := fn2 fun x past => hasEnded past (appointmentOf x) }]

end Appointments

/-! ## Reminders -/

namespace Reminders

@[reducible] def Data : Ty := .record "Data"
  (.cons (some "signs") (.table .id SignTurned) (.cons (some "seen") (.table .id .nil) .nil))
@[reducible] def Event : Ty := .data "Event"
  (.cons "SignHeard" (.cons (some "turn") SignTurned .nil)
  (.cons "TextNeeded" Three (.cons "TextSkipped" (.cons (some "appointment") .id .nil) .nil)))

/-- As it was first written it has neither of the two rules about its own events. -/
structure Mistakes where
  heardIsSettled : Bool := true
  seenIsSettled : Bool := true
  minutes : Int := 10
  forgets : Bool := false

variable (m : Mistakes)

def signsOf (d : Term ctx Data) : Term ctx (.table .id SignTurned) := Term.field 0 d
def seen (d : Term ctx Data) : Term ctx (.table .id .nil) := Term.field 1 d
def isSettled (own : Term ctx (.ownPast topics Event)) (a : Term ctx .id) : Term ctx .bool :=
  anyIn (eventsOf own) fun e => .case (Term.message (m := Event) e)
    (on1 (fun _ => no) (on3 (fun x _ _ => Term.same x (a.wk.ren (Ren.skip [.id, .id, .id])))
      (on1 (fun x => Term.same x a.wk2) .nil)))

def needed (a p d : Term ctx .id) : Term ctx Event := Term.inj 1 rfl (Term.args3 a p d)

def service : Service topics where
  name := "reminders"
  data := Data
  event := Event
  start := Term.rcd (Term.args2 rows0 rows0)
  apply := fn2 fun d e =>
    let see {c : List Ty} [In [Data, Event] c] (a : Term c .id) : Term c Data :=
      if m.forgets then d else Term.rcd (Term.args2 (signsOf d) (rowPut (seen d) a Term.nilV))
    .case e
    (on1 (fun turn => Term.rcd (Term.args2 (rowPut (signsOf d) (Term.field 0 turn) turn) (seen d)))
    (on3 (fun a _ _ => see a) (on1 (fun a => see a) .nil)))
  hears := [
    { name := "hear_news", topic := news, lateBy := .atMost 300000
      events := tree fun d (x : V _ News) _ => .case x
        (.cons (.leaf []) (.cons (.leaf []) (arm3 (fun a p doctor => .case (rowOf (seen d) a)
          (arm1 (fun _ => .leaf [])
          (arm1 (fun _ => .ite (.case (rowOf (signsOf d) doctor)
              (on1 (fun turn => Term.same (Term.field 1 turn) (Term.inj 1 rfl .nil : Term _ Sign)) (on1 (fun _ => no) .nil)))
            (.leaf [Term.inj 2 rfl (Term.args1 a)]) (.leaf [needed a p doctor])) .nil)))
        (arm1 (fun _ => .leaf []) .nil)))) },
    { name := "hear_signs", topic := signs, lateBy := .noLimit
      events := tree fun d turn _ => .case (rowOf (signsOf d) (Term.field 0 turn))
        (arm1 (fun known => .ite (Term.le (Term.field 2 turn) (Term.field 2 known)) (.leaf [])
          (.leaf [Term.inj 0 rfl (Term.args1 turn)]))
        (arm1 (fun _ => .leaf [Term.inj 0 rfl (Term.args1 turn)]) .nil)) }]
  outputs := [{
    topic := texts
    messages := fn1 fun e => .case e (on1 (fun _ => Term.bagOf [])
      (on3 (fun a p d => Term.bagOf [Term.rcd (Term.args3 a p d)]) (on1 (fun _ => Term.bagOf []) .nil)))
    promises := [
      ⟨"only_for_a_missed_appointment", fn3 fun x _ past => wasSaid past news
        (missed (Term.field 0 x) (Term.field 1 x) (Term.field 2 x))⟩,
      ⟨"one_text_for_an_appointment", fn3 fun x _ past => Term.not
        (said past texts fun y => Term.same (Term.field 0 y : Term _ .id) (Term.field 0 x))⟩] }]
  always := [⟨"an_appointment_with_a_text_was_seen", fn2 fun d own => allIn (Term.history (sentOf own) texts) fun x =>
      Term.same (rowOf (seen d) (Term.field 0 (Term.message x))) (Term.ok_ Term.nilV)⟩] ++
    (if m.heardIsSettled then [⟨"a_missed_one_heard_is_settled", fn2 fun _ own =>
      allIn (Term.history (heardOf own) news) fun x => .case (Term.message x)
        (.cons yes (.cons yes (on3 (fun a _ _ => isSettled own a) (.cons yes .nil))))⟩] else []) ++
    (if m.seenIsSettled then [⟨"an_appointment_seen_is_settled", fn2 fun d own =>
      rowsAll (seen d) fun a _ => isSettled own a⟩] else [])
  ownDeadlines := [{
    name := "a_missed_patient_is_texted_or_skipped_in_time"
    after := some news
    due := fn2 fun x t => .case (x : Term _ News) (.cons Term.none_ (.cons Term.none_
      (on3 (fun _ _ _ => Term.some_ (Term.later t (Term.minutes m.minutes))) (.cons Term.none_ .nil))))
    done := fn2 fun x own => isSettled own (appointmentOf x) }]

end Reminders

def insurer : External topics where
  name := "insurer"
  receives := [questions]
  deadlines := []
  sends := [{ topic := replies, promises := [⟨"only_what_was_asked", fn3 fun r _ past =>
    said past questions fun q => Term.same q (.case r (on1 (fun q => q) (on1 (fun q => q) .nil)))⟩] }]

def textCompany : External topics := { name := "text_company", receives := [texts], sends := [], deadlines := [] }

def spec (a : Appointments.Mistakes := {}) (r : Reminders.Mistakes := {}) : Spec where
  topics := topics
  services := [Appointments.service a, Reminders.service r]
  externals := [insurer, textCompany]

#guard (unfit (spec {} {})).isEmpty

end Tazuna.Questions.Clinic
