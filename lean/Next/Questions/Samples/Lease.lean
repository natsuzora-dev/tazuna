import Next.Questions.Samples.Write

/-! A device renews its lease each minute, and a lease ends when no renewal was heard for five. -/

namespace Tazuna.Questions.Lease

open Tazuna.Core Tazuna.Meaning

@[reducible] def Renewal : Ty := .record "Renewal" (.cons (some "lease") .id (.cons (some "number") .int .nil))
@[reducible] def Ending : Ty := .data "Ending" (.cons "LeaseEnded" (.cons (some "lease") .id .nil) .nil)
@[reducible] def topics : Topics := [⟨"renewals", Renewal⟩, ⟨"endings", Ending⟩]
@[reducible] def renewals : topics.One := ⟨0, by decide⟩
@[reducible] def endings : topics.One := ⟨1, by decide⟩

@[reducible] def Data : Ty := .record "Data"
  (.cons (some "ends") (.table .id .instant) (.cons (some "newest") (.table .id .int) .nil))
@[reducible] def Event : Ty := .data "Event"
  (.cons "Extended" (.cons (some "lease") .id (.cons (some "number") .int (.cons (some "ends") .instant .nil)))
  (.cons "Ended" (.cons (some "lease") .id .nil) .nil))

variable {ctx : List Ty}

def ends (d : Term ctx Data) : Term ctx (.table .id .instant) := Term.field 0 d
def newest (d : Term ctx Data) : Term ctx (.table .id .int) := Term.field 1 d
def leaseOf (r : Term ctx Renewal) : Term ctx .id := Term.field 0 r
def numberOf (r : Term ctx Renewal) : Term ctx .int := Term.field 1 r

/-- The lease has ended, or a newer renewal was sent. -/
def isOver (r : Term ctx Renewal) (past : Term ctx (.past topics)) : Term ctx .bool :=
  Term.or (said past endings fun e => Term.same e (Term.inj 0 rfl (Term.args1 (leaseOf r.wk))))
    (said past renewals fun x => Term.and (Term.same (leaseOf x) (leaseOf r.wk)) (Term.lt (numberOf r.wk) (numberOf x)))

structure Mistakes where
  endsAfter : Int := 5
  deadline : Int := 7
  keepsRow : Bool := false
  takesOld : Bool := false
  /-- as the spec was first written: at five minutes to the millisecond a lease does not end -/
  notAtFive : Bool := false

variable (m : Mistakes)

def hearRenewals : Hear topics Data Event where
  name := "hear_renewals"
  topic := renewals
  lateBy := .atMost 60000
  events := tree fun d r step =>
    let extend {c : List Ty} [In [Data, topics.message renewals, .step] c] : Tree (Events Event) c := .leaf
      [Term.inj 0 rfl (Term.args3 (leaseOf r) (numberOf r)
        (Term.later (Term.field 0 step) (Term.minutes m.endsAfter)))]
    .case (rowOf (newest d) (leaseOf r))
      (arm1 (fun known => if m.takesOld then extend else .ite (Term.le (numberOf r) known) (.leaf []) extend)
      (arm1 (fun _ => extend) .nil))

def service : Service topics where
  name := "leases"
  data := Data
  event := Event
  start := Term.rcd (Term.args2 rows0 rows0)
  apply := fn2 fun d e => .case e
    (on3 (fun lease number t => Term.rcd (Term.args2 (rowPut (ends d) lease t) (rowPut (newest d) lease number)))
    (on1 (fun lease => if m.keepsRow then d else Term.rcd (Term.args2 (rowGone (ends d) lease) (newest d))) .nil))
  hears := [hearRenewals m]
  timers := [{
    name := "lease_ran_out"
    rows := fn1 fun d => ends d
    due := fn1 fun t => Term.some_ t
    lateBy := .atMost 60000
    events := tree fun _ row _ => .leaf [Term.inj 1 rfl (Term.args1 (Term.field 0 row))] }]
  outputs := [{
    topic := endings
    messages := fn1 fun e => .case e
      (.cons (Term.bagOf []) (on1 (fun lease => Term.bagOf [Term.inj 0 rfl (Term.args1 lease)]) .nil))
    promises := [⟨"no_renewed_lease_ends", fn3 fun e now past => Term.not
      (anyIn (Term.history past renewals) fun sent => Term.and
        (Term.same (leaseOf (Term.message sent)) (.case e (on1 (fun l => l) .nil))) (Term.and
        (let five := Term.later (Term.sentAt sent) (Term.minutes 5)
          if m.notAtFive then Term.not (after now five) else earlier now five)
        (after now (Term.later (Term.sentAt sent) (Term.minutes 1)))))⟩] }]
  always := [
    ⟨"what_was_heard_is_known", fn2 fun d own => allIn (Term.history (heardOf own) renewals) fun h =>
      .case (rowOf (newest d) (leaseOf (Term.message h)))
        (on1 (fun n => Term.le (numberOf (Term.message h)) n) (on1 (fun _ => no) .nil))⟩,
    ⟨"what_is_known_was_heard", fn2 fun d own => rowsAll (newest d) fun lease number =>
      wasSaid (heardOf own) renewals (Term.rcd (Term.args2 lease number))⟩,
    ⟨"a_renewal_heard_is_over_or_ends_in_time", fn2 fun d own => allIn (Term.history (heardOf own) renewals) fun h =>
      .case (rowOf (ends d) (leaseOf (Term.message h)))
        (on1 (fun t => Term.and (Term.not (earlier t (Term.later (Term.sentAt h) (Term.minutes 5))))
          (Term.or (Term.not (after t (Term.later (Term.sentAt h) (Term.minutes 6))))
            (isOver (Term.message h) (sentOf own))))
        (on1 (fun _ => isOver (Term.message h) (sentOf own)) .nil))⟩]
  deadlines := [{
    name := "a_silent_lease_ends_in_seven_minutes"
    after := renewals
    due := fn2 fun _ t => Term.some_ (Term.later t (Term.minutes m.deadline))
    done := fn2 fun r past => isOver r past }]

def devices : External topics where
  name := "devices"
  receives := []
  deadlines := []
  sends := [{ topic := renewals, promises := [⟨"numbers_go_up", fn3 fun r _ past =>
    allIn (Term.history past renewals) fun x =>
      Term.or (Term.ne (leaseOf (Term.message x)) (leaseOf r))
        (Term.lt (numberOf (Term.message x)) (numberOf r))⟩] }]

def spec (m : Mistakes := {}) : Spec := { topics := topics, services := [service m], externals := [devices] }

#guard (unfit spec).isEmpty

end Tazuna.Questions.Lease
