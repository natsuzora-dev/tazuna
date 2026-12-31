import Next.Meaning.Run
import Next.Meaning.Fit

/-! Orders asks payments to charge a customer, and payments asks the card company first: a deadline that
rests on one of somebody else. The rules of the language's own example, in its order. -/

namespace Tazuna.Meaning.Charge

open Tazuna.Core

/-! ## Topics -/

@[reducible] def Amount : Fields := .cons (some "order") .id (.cons (some "amount") .int .nil)
@[reducible] def Asked : Ty := .record "Charge" Amount
@[reducible] def ChargeReply : Ty := .data "ChargeReply"
  (.cons "Charged" (.cons (some "charge") Asked .nil)
  (.cons "Declined" (.cons (some "charge") Asked .nil) .nil))
@[reducible] def TakeMoney : Ty := .record "TakeMoney" Amount
@[reducible] def CardReply : Ty := .data "CardReply"
  (.cons "Taken" (.cons (some "asked") TakeMoney (.cons (some "receipt") .str .nil))
  (.cons "Refused" (.cons (some "asked") TakeMoney .nil) .nil))

@[reducible] def topics : Topics :=
  [⟨"charges", Asked⟩, ⟨"charge_replies", ChargeReply⟩, ⟨"card_orders", TakeMoney⟩, ⟨"card_replies", CardReply⟩]
@[reducible] def charges : topics.One := ⟨0, by decide⟩
@[reducible] def chargeReplies : topics.One := ⟨1, by decide⟩
@[reducible] def cardOrders : topics.One := ⟨2, by decide⟩
@[reducible] def cardReplies : topics.One := ⟨3, by decide⟩

variable {ctx : List Ty}

@[reducible] def Past : Ty := .past topics

def charge (order : Term ctx .id) (amount : Term ctx .int) : Term ctx Asked :=
  Term.rcd (Term.args2 order amount)
def takeMoney (order : Term ctx .id) (amount : Term ctx .int) : Term ctx TakeMoney :=
  Term.rcd (Term.args2 order amount)
def orderOf {name : String} (c : Term ctx (.record name Amount)) : Term ctx .id := Term.field 0 c
def amountOf {name : String} (c : Term ctx (.record name Amount)) : Term ctx .int := Term.field 1 c
/-- `reply.charge` and `reply.asked`: a field that both constructors have. -/
def chargeOf (r : Term ctx ChargeReply) : Term ctx Asked :=
  .case r (.cons Term.v0 (.cons Term.v0 .nil))
def askedOf (r : Term ctx CardReply) : Term ctx TakeMoney :=
  .case r (.cons Term.v0 (.cons Term.v0 .nil))

/-- Something was sent on the topic whose message is so. -/
def wasSent (t : topics.One) (past : Term ctx Past)
    (so : Term (Ty.timed (topics.message t) :: ctx) (topics.message t) →
      Term (Ty.timed (topics.message t) :: ctx) .bool) : Term ctx .bool :=
  Term.anyOf (Term.history past t) (so (Term.message Term.v0))

/-! ## Orders -/

namespace Orders

@[reducible] def State : Ty :=
  .data "State" (.cons "WaitsForPayment" .nil (.cons "Paid" .nil (.cons "Cancelled" .nil .nil)))
@[reducible] def Rows : Ty := .table .id State
@[reducible] def Data : Ty := .record "Data" (.cons (some "orders") Rows .nil)
@[reducible] def Event : Ty := .data "Event"
  (.cons "Placed" Amount (.cons "WasPaid" (.cons (some "order") .id .nil)
  (.cons "WasCancelled" (.cons (some "order") .id .nil) .nil)))
@[reducible] def Caller : Ty := .data "Caller" (.cons "Customer" .nil .nil)

def set (d : Term ctx Data) (order : Term ctx .id) (s : Term ctx State) : Term ctx Data :=
  Term.rcd (Term.args1 (Term.op (.tableInsert .id State rfl) (Term.args3 (Term.field 0 d) order s)))

def place : Command Data Event where
  name := "place"
  caller := Caller
  payload := .int
  refusal := .nil
  allows := Term.same (Term.field 0 Term.v0) (Term.inj 0 rfl .nil)
  requires := [⟨"amount_is_positive", Term.lt (.int 0) Term.v0⟩]
  events := .leaf (.ok [Term.inj 0 rfl
    (Term.args2 (Term.op (.newId str!"order") (Term.args1 (Term.field 1 Term.v2))) (Term.field 1 Term.v1))])
  ensures := []

def hearAnswer : Hear topics Data Event where
  name := "hear_charge_answer"
  topic := chargeReplies
  lateBy := .atMost 60000
  events := .case (Term.v1 : Term [Data, ChargeReply, .step] ChargeReply)
    (.cons (.leaf [Term.inj 1 rfl (Term.args1 (orderOf Term.v0))])
    (.cons (.leaf [Term.inj 2 rfl (Term.args1 (orderOf Term.v0))]) .nil))

def askCharge : Output topics Event where
  topic := charges
  promises := [⟨"one_charge_for_an_order", Term.not
    (wasSent charges Term.v2 fun m => Term.same (orderOf m) (orderOf Term.v1))⟩]
  messages := .case Term.v0 (.cons (Term.bagOf [charge Term.v0 Term.v1])
    (.cons (Term.bagOf []) (.cons (Term.bagOf []) .nil)))

def service : Service topics where
  name := "orders"
  start := Term.rcd (Term.args1 (Term.op (.tableNew .id State rfl) .nil))
  apply := .case (Term.v1 : Term [Data, Event] Event)
    (.cons (set Term.v2 Term.v0 (Term.inj 0 rfl .nil))
    (.cons (set Term.v1 Term.v0 (Term.inj 1 rfl .nil))
    (.cons (set Term.v1 Term.v0 (Term.inj 2 rfl .nil)) .nil)))
  commands := [place]
  hears := [hearAnswer]
  outputs := [askCharge]

end Orders

/-! ## Payments -/

namespace Payments

@[reducible] def Standing : Ty :=
  .data "Standing" (.cons "WaitsForCard" (.cons (some "amount") .int .nil) (.cons "Settled" .nil .nil))
@[reducible] def Rows : Ty := .table .id Standing
@[reducible] def Data : Ty := .record "Data" (.cons (some "orders") Rows .nil)
@[reducible] def Event : Ty := .data "Event"
  (.cons "ChargeAsked" Amount
  (.cons "ChargeSettled" (.cons (some "order") .id (.cons (some "amount") .int
    (.cons (some "with") CardReply .nil))) .nil))
@[reducible] def Own : Ty := .ownPast topics Event

def waits (amount : Term ctx .int) : Term ctx Standing := Term.inj 0 rfl (Term.args1 amount)
def settled : Term ctx Standing := Term.inj 1 rfl .nil
def set (d : Term ctx Data) (order : Term ctx .id) (s : Term ctx Standing) : Term ctx Data :=
  Term.rcd (Term.args1 (Term.op (.tableInsert .id Standing rfl) (Term.args3 (Term.field 0 d) order s)))
def get (d : Term ctx Data) (order : Term ctx .id) : Term ctx (.res Standing .nil) :=
  Term.op (.tableGet .id Standing rfl) (Term.args2 (Term.field 0 d) order)

def hearCharge : Hear topics Data Event where
  name := "hear_charge"
  topic := charges
  lateBy := .atMost 60000
  events := .case (get Term.v0 (orderOf Term.v1))
    (.cons (.leaf [])
    (.cons (.leaf [Term.inj 0 rfl (Term.args2 (orderOf Term.v2) (amountOf Term.v2))]) .nil))

def hearCard : Hear topics Data Event where
  name := "hear_card"
  topic := cardReplies
  lateBy := .atMost 60000
  events := .case (get Term.v0 (orderOf (askedOf Term.v1)))
    (.cons (.case (Term.v0 : Term [Standing, Data, CardReply, .step] Standing)
      (.cons (.leaf [Term.inj 1 rfl
        (Term.args3 (orderOf (askedOf Term.v3)) Term.v0 Term.v3)])
      (.cons (.leaf []) .nil)))
    (.cons (.leaf []) .nil))

def askCard : Output topics Event where
  topic := cardOrders
  promises := [
    ⟨"only_what_orders_asked_for", wasSent charges Term.v2 fun m =>
      Term.same m (charge (orderOf Term.v1) (amountOf Term.v1))⟩,
    ⟨"one_card_order_for_an_order", Term.not (wasSent cardOrders Term.v2 fun m =>
      Term.same (orderOf m) (orderOf Term.v1))⟩]
  messages := .case Term.v0 (.cons (Term.bagOf [takeMoney Term.v0 Term.v1]) (.cons (Term.bagOf []) .nil))

def answerCharge : Output topics Event where
  topic := chargeReplies
  promises := [
    ⟨"only_what_was_asked", wasSent charges Term.v2 fun m => Term.same m (chargeOf Term.v1)⟩,
    ⟨"one_reply_for_a_charge", Term.not (wasSent chargeReplies Term.v2 fun m =>
      Term.same (chargeOf m) (chargeOf Term.v1))⟩]
  messages := .case Term.v0
    (.cons (Term.bagOf [])
    (.cons (.case Term.v2
      (.cons (Term.bagOf [Term.inj 0 rfl (Term.args1 (charge Term.v2 Term.v3))])
      (.cons (Term.bagOf [Term.inj 1 rfl (Term.args1 (charge Term.v1 Term.v2))]) .nil))) .nil))

/-- `was_answered`. -/
def wasAnswered (past : Term ctx Past) (order : Term (Ty.timed ChargeReply :: ctx) .id) : Term ctx .bool :=
  wasSent chargeReplies past fun m => Term.same (orderOf (chargeOf m)) order

def shared (own : Term ctx Own) : Term ctx Past := Term.field 0 own
def heard (own : Term ctx Own) : Term ctx Past := Term.field 1 own

def standsAsWasTold : Rule [Data, Own] :=
  ⟨"each_order_stands_as_was_told", Term.op1 (.tableAll .id Standing rfl)
    (Term.args1 (Term.field 0 (Term.v0 : Term _ Data)))
    (.case Term.v1
      (.cons (Term.and
        (wasSent cardOrders (shared Term.v4) fun m => Term.same m (takeMoney Term.v2 Term.v1))
        (Term.not (wasAnswered (shared Term.v4) Term.v2)))
      (.cons (wasAnswered (shared Term.v3) Term.v1) .nil)))⟩

def toldIsKnown : Rule [Data, Own] :=
  ⟨"each_order_told_of_is_known", Term.and
    (Term.allOf (Term.history (shared Term.v1) cardOrders)
      (Term.ne (get Term.v1 (orderOf (Term.message Term.v0))) (Term.err_ Term.nilV)))
    (Term.allOf (Term.history (shared Term.v1) chargeReplies)
      (Term.ne (get Term.v1 (orderOf (chargeOf (Term.message Term.v0))))
        (Term.err_ Term.nilV)))⟩

def heardWaitsInTime : Rule [Data, Own] :=
  ⟨"a_charge_heard_is_answered_or_waits_in_time", Term.allOf (Term.history (heard Term.v1) charges)
    (Term.or (wasAnswered (shared Term.v2) (orderOf (Term.message Term.v1)))
      (Term.and
        (Term.same (get Term.v1 (orderOf (Term.message Term.v0)))
          (Term.ok_ (waits (amountOf (Term.message Term.v0)))))
        (Term.anyOf (Term.history (shared Term.v2) cardOrders)
          (Term.and
            (Term.same (Term.message Term.v0) (takeMoney (orderOf (Term.message Term.v1))
              (amountOf (Term.message Term.v1))))
            (Term.not (Term.op .instantIsAfter (Term.args2 (Term.sentAt Term.v0)
              (Term.later (Term.sentAt Term.v1) (Term.minutes 1)))))))))⟩

def replyHeardSettled : Rule [Data, Own] :=
  ⟨"a_card_reply_heard_settled_its_order", Term.allOf (Term.history (heard Term.v1) cardReplies)
    (Term.same (get Term.v1 (orderOf (askedOf (Term.message Term.v0))))
      (Term.ok_ settled))⟩

def answeredInTime (minutes : Int) : Deadline topics where
  name := "each_charge_is_answered_in_time"
  after := charges
  due := Term.some_ (Term.later Term.v1 (Term.minutes minutes))
  done := wasSent chargeReplies Term.v1 fun m => Term.same (chargeOf m) Term.v1

/-- It says ten minutes: one to hear the charge, five for the card company, one to hear that. -/
def service (minutes : Int := 10) : Service topics where
  name := "payments"
  start := Term.rcd (Term.args1 (Term.op (.tableNew .id Standing rfl) .nil))
  apply := .case (Term.v1 : Term [Data, Event] Event)
    (.cons (set Term.v2 Term.v0 (waits Term.v1)) (.cons (set Term.v3 Term.v0 settled) .nil))
  hears := [hearCharge, hearCard]
  outputs := [askCard, answerCharge]
  always := [standsAsWasTold, toldIsKnown, heardWaitsInTime, replyHeardSettled]
  deadlines := [answeredInTime minutes]

end Payments

/-! ## The card company -/

def cardCompany : External topics where
  name := "card_company"
  receives := [cardOrders]
  sends := [{ topic := cardReplies, promises := [
    ⟨"only_what_was_asked", wasSent cardOrders Term.v2 fun m => Term.same m (askedOf Term.v1)⟩,
    ⟨"one_reply_for_an_order", Term.not (wasSent cardReplies Term.v2 fun m =>
      Term.same (askedOf m) (askedOf Term.v1))⟩] }]
  deadlines := [{
    name := "answers_in_five_minutes"
    after := cardOrders
    due := Term.some_ (Term.later Term.v1 (Term.minutes 5))
    done := wasSent cardReplies Term.v1 fun m => Term.same (askedOf m) Term.v1 }]

def spec : Spec :=
  { topics := topics, services := [Orders.service, Payments.service], externals := [cardCompany] }

#guard (unfit spec).isEmpty
#guard unfit { spec with services := [Payments.service, Payments.service] } |>.contains (.twoSenders "card_orders")

/-! ## Runs of payments -/

private def orders : Fin 2 := 0
private def card : Fin 2 := 1

private abbrev PaymentsTurn (m : Int) := Turn (Payments.service m) [Orders.service.party, cardCompany.toParty]

private def play (minutes : Int) (turns : List (PaymentsTurn minutes)) : Option (After topics) :=
  runFrom (Payments.service minutes) _ 0 turns

private def order (n : Int) : Val := .id (.outside n)
private def money (n : Int) : Val := .con 0 [order n, .n 500]
private def asksCharge {m : Int} (n : Int) : PaymentsTurn m := .other orders [(charges, money n)]
private def cardTakes {m : Int} (n : Int) : PaymentsTurn m :=
  .other card [(cardReplies, .con 0 [money n, .s str!"r"])]
private def hearsCharge {m : Int} (step : Int) : PaymentsTurn m :=
  .own (.hear ⟨0, by simp [Payments.service]⟩ (charges, step, 0))
private def hearsCard {m : Int} (step : Int) : PaymentsTurn m :=
  .own (.hear ⟨1, by simp [Payments.service]⟩ (cardReplies, step, 0))

private def minute : Nat := 60000

private def shows (r : Option (After topics)) (mine theirs : List Target) : Bool :=
  r.any fun a => a.mine == mine && a.theirs == theirs

private def sentOn (r : Option (After topics)) (t : topics.One) : Nat := r.elim 0 fun a => (a.view.on t).length

/-- Each as late as it may be: a minute, five, a minute. The answer leaves at minute seven. -/
private def slowest (m : Int) : List (PaymentsTurn m) :=
  [asksCharge 1, .wait minute, hearsCharge 0, .wait (5 * minute), cardTakes 1, .wait minute, hearsCard 2]

#guard shows (play 10 (slowest 10 ++ [.wait (60 * minute)])) [] []
#guard shows (play 7 (slowest 7 ++ [.wait (60 * minute)])) [] []
-- With six minutes the same run is late, and nobody else is to blame.
#guard shows (play 6 (slowest 6)) [.deadline "each_charge_is_answered_in_time"] []

-- A message may be a minute late and no more: the clock waits for it.
#guard (play 10 [asksCharge 1, .wait (minute + 1)]).isNone
#guard (play 10 [asksCharge 1, .wait minute, hearsCharge 0, .wait 1]).isSome

-- A copy arrives, before the answer and after the deadline too. It changes nothing.
#guard sentOn (play 10 [asksCharge 1, hearsCharge 0, hearsCharge 0]) cardOrders == 1
#guard shows (play 10 (slowest 10 ++ [.wait (60 * minute), hearsCharge 0, hearsCard 2, .wait minute])) [] []

-- A card company that does not answer breaks its own word at minute five. Then the clock is past it, and
-- what payments misses at minute ten is excused: no state of `RightAlone` has it.
#guard shows (play 10 [asksCharge 1, hearsCharge 0, .wait (5 * minute + 1)]) [] [.deadline "answers_in_five_minutes"]

-- An order that asks twice breaks the promise of orders and not one of payments.
#guard shows (play 10 [asksCharge 1, asksCharge 1]) [] [.promise "charges" "one_charge_for_an_order"]
-- An answer to nothing breaks one of the card company.
#guard shows (play 10 [cardTakes 1]) [] [.promise "card_replies" "only_what_was_asked"]

end Tazuna.Meaning.Charge
