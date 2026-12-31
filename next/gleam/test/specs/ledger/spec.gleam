//// Written as another author would: pipes, use, constants, helpers kept far away.

import gleam/bool
import gleam/int
import gleam/list
import gleam/option
import gleam/result
import specs/ledger/helpers.{has_role, require}
import tazuna.{type Id, AtMost, NoLimit}
import tazuna/bag
import tazuna/calendar
import tazuna/date.{type Date}
import tazuna/duration
import tazuna/instant
import tazuna/table

pub const service_name = "ledger"

const max_lines = 20

pub type State {
  State(
    accounts: table.Table(Id, Account),
    transfers: table.Table(Id, Transfer),
    owners: table.Table(Id, #(Id, Role)),
  )
}

pub type Role {
  Owner
  Viewer
  Admin(level: Int)
}

pub type Account {
  Open(balance: Int, owner: Id, opened_on: Date)
  Frozen(balance: Int, owner: Id, reason: String)
  Closed
}

pub type Transfer {
  Transfer(from: Id, to: Id, amount: Int, state: TransferState)
}

pub type TransferState {
  Requested(at: instant.Instant)
  Confirmed(receipt: option.Option(String))
  Failed(why: FailureReason)
}

pub type FailureReason {
  NoAnswer
  Refused(code: Int)
}

pub type Event {
  Opened(account: Id, owner: Id, on: Date)
  Deposited(account: Id, amount: Int)
  Moved(transfer: Id, from: Id, to: Id, amount: Int, at: instant.Instant)
  Finished(transfer: Id, result: Result(option.Option(String), FailureReason))
  AccountFrozen(account: Id, reason: String)
}

pub type Who {
  Customer(id: Id, role: Role)
  System
}

pub type Denied {
  NotFound
  Insufficient(missing: Int)
  Blocked(String)
  Invalid
}

pub type Order {
  Order(from: Id, to: Id, lines: List(Line), note: option.Option(String))
}

pub type Line {
  Line(amount: Int, label: String)
}

pub fn bank_orders() -> tazuna.Topic(BankOrder) {
  tazuna.topic()
}

pub fn bank_answers() -> tazuna.Topic(BankAnswer) {
  tazuna.topic()
}

pub type BankOrder {
  BankOrder(transfer: Id, amount: Int)
}

pub type BankAnswer {
  BankAnswer(transfer: Id, result: Result(String, Int))
}

pub fn spec() -> tazuna.Spec {
  let services = [ledger()]
  tazuna.spec(services:, externals: [
    tazuna.external(
      "bank",
      inputs: [bank_orders() |> tazuna.receives],
      outputs: [tazuna.sends(to: bank_answers(), promises: [])],
      deadlines: [],
    ),
  ])
}

pub fn small() -> tazuna.Model {
  tazuna.model(at_most: 3, except: [], values: [])
}

fn ledger() {
  let empty = State(table.new(), table.new(), owners: table.new())
  tazuna.service(
    service_name,
    start: empty,
    apply: evolve,
    inputs: list.append(commands(), [bank_answered(), give_up(), balance()]),
    outputs: [
      tazuna.send(
        bank_orders(),
        fn(e: Event) { orders_of(e) |> bag.from_list },
        [
          amounts_are_positive(),
        ],
      ),
    ],
    always: [
      no_balance_is_negative(),
      each_transfer_moves_something(),
      helpers.sizes_fit(fn(s: State) { table.size(s.accounts) >= 0 }),
    ],
    deadlines: [],
    own_deadlines: [],
  )
}

fn commands() {
  [open(), deposit(), transfer(), freeze()]
}

fn update(state: State, id: Id, change: fn(Account) -> Account) -> State {
  state.accounts
  |> table.get(id)
  |> result.map(change)
  |> result.map(table.insert(state.accounts, id, _))
  |> result.map(fn(accounts) { State(..state, accounts:) })
  |> result.unwrap(state)
}

fn add(account: Account, amount: Int) -> Account {
  case account {
    Open(balance:, ..) as open -> Open(..open, balance: balance + amount)
    Frozen(balance: b, ..) as frozen -> Frozen(..frozen, balance: b + amount)
    Closed -> Closed
  }
}

fn evolve(state: State, event: Event) {
  case event {
    Opened(account:, owner:, on: opened_on) -> {
      let accounts =
        state.accounts |> table.insert(account, Open(0, owner:, opened_on:))
      State(..state, accounts: accounts)
    }
    Deposited(account, amount) -> update(state, account, add(_, amount))
    Moved(transfer:, from:, to:, amount:, at:) -> {
      let moved = update(state, from, add(_, -amount))
      let entry = Transfer(from:, to:, amount:, state: Requested(at:))
      State(..moved, transfers: table.insert(moved.transfers, transfer, entry))
    }
    Finished(transfer: id, result:) ->
      case table.get(state.transfers, id), result {
        Ok(Transfer(to:, amount:, ..) as t), Ok(receipt) -> {
          let state = update(state, to, add(_, amount))
          let t = Transfer(..t, state: Confirmed(receipt))
          State(..state, transfers: table.insert(state.transfers, id, t))
        }
        Ok(Transfer(from:, amount:, ..) as t), Error(why) ->
          update(state, from, add(_, amount))
          |> fn(s: State) {
            State(
              ..s,
              transfers: table.insert(
                s.transfers,
                id,
                Transfer(..t, state: Failed(why:)),
              ),
            )
          }
        Error(_), _ -> state
      }
    AccountFrozen(account:, reason:) ->
      update(state, account, fn(a) {
        case a {
          Open(balance:, owner:, ..) -> Frozen(balance:, owner:, reason:)
          Frozen(..) | Closed -> a
        }
      })
  }
}

fn is_allowed(who: Who, wanted: Role) -> Bool {
  case who {
    System -> True
    Customer(role: Admin(level:), ..) if level >= 3 -> True
    Customer(role:, ..) -> role == wanted
  }
}

fn open() {
  tazuna.on_command(
    allows: fn(ask: tazuna.Ask(Who, Id)) { is_allowed(ask.who, Owner) },
    requires: [],
    events: fn(state: State, ask, step) {
      let today = date.from_epoch_day(20_000)
      let late = calendar.weekday(today) == calendar.Sunday
      use <- bool.guard(when: late, return: Error(Invalid))
      let id = tazuna.new_id(step, "account")
      use _ <- require(
        !has_role(state.owners, ask.what, Viewer),
        or: Blocked("viewer"),
      )
      Ok([Opened(id, ask.what, today)])
    },
    ensures: [],
  )
}

fn open_balance(state: State, id: Id) -> Result(Int, Denied) {
  use account <- result.try(
    table.get(state.accounts, id) |> result.replace_error(NotFound),
  )
  case account {
    Open(balance:, ..) -> Ok(balance)
    Frozen(reason:, ..) -> Error(Blocked(reason))
    Closed -> Error(NotFound)
  }
}

fn deposit() {
  tazuna.on_command(
    allows: fn(ask: tazuna.Ask(Who, #(Id, Int))) { ask.who == System },
    requires: [something_is_paid_in()],
    events: fn(state: State, ask, _) {
      let #(account, amount) = ask.what
      use _balance <- result.map(open_balance(state, account))
      [Deposited(account:, amount:)]
    },
    ensures: [],
  )
}

fn something_is_paid_in() {
  use paid: #(Id, Int) <- tazuna.rule
  paid.1 > 0
}

fn total(order: Order) -> Int {
  order.lines |> list.map(fn(line) { line.amount }) |> int.sum
}

fn transfer() {
  tazuna.on_command(
    allows: fn(ask: tazuna.Ask(Who, Order)) { ask.who != System },
    requires: [lines_are_positive(), the_note_is_short()],
    events: fn(state, ask: tazuna.Ask(_, Order), step: tazuna.Step) {
      let order = ask.what
      use balance <- result.try(open_balance(state, order.from))
      use _ <- result.try(open_balance(state, order.to))
      let sum = total(order)
      let missing = sum - balance
      case missing > 0, order.from == order.to {
        _, True -> Error(Invalid)
        True, _ -> Error(Insufficient(missing:))
        False, False ->
          Ok([
            Moved(
              transfer: tazuna.new_id(step, "transfer"),
              from: order.from,
              to: order.to,
              amount: sum,
              at: step.now,
            ),
          ])
      }
    },
    ensures: [],
  )
}

fn lines_are_positive() -> tazuna.Rule(fn(Order) -> Bool) {
  use order: Order <- tazuna.rule
  order.lines != []
  && list.length(order.lines) <= max_lines
  && list.all(order.lines, fn(l) { l.amount > 0 })
}

fn the_note_is_short() {
  tazuna.rule(fn(order: Order) {
    case order.note {
      option.Some("") -> False
      option.Some(_) | option.None -> True
    }
  })
}

fn freeze() {
  tazuna.on_command(
    allows: fn(ask: tazuna.Ask(Who, #(Id, String))) { ask.who == System },
    requires: [],
    events: fn(state: State, ask, _) {
      let #(id, reason) = ask.what
      case table.get(state.accounts, id) {
        Ok(Open(balance: b, ..)) if b > 1000 -> Error(Blocked("too much"))
        Ok(Open(..)) -> Ok([AccountFrozen(id, reason)])
        Ok(_) -> Ok([])
        Error(Nil) -> Error(NotFound)
      }
    },
    ensures: [],
  )
}

fn bank_answered() {
  tazuna.on_message(
    from: bank_answers(),
    late_by: NoLimit,
    events: fn(state: State, answer: BankAnswer, _step) {
      case table.get(state.transfers, answer.transfer) {
        Ok(Transfer(state: Requested(_), ..)) -> {
          let outcome =
            answer.result
            |> result.map(option.Some)
            |> result.map_error(Refused)
          [Finished(answer.transfer, outcome)]
        }
        _ -> []
      }
    },
  )
}

fn give_up() {
  let wait = duration.add(duration.days(1), duration.hours(1))
  tazuna.on_timer(
    rows: fn(s: State) { table.filter(s.transfers, fn(_, t) { t.amount > 0 }) },
    due: fn(t: Transfer) {
      case t.state {
        Requested(at:) -> option.Some(instant.add(at, wait))
        _ -> option.None
      }
    },
    late_by: AtMost(duration.minutes(5)),
    events: fn(_, row, _) { [Finished(row.key, Error(NoAnswer))] },
  )
}

fn balance() {
  tazuna.on_query(
    allows: fn(_: tazuna.Ask(Who, Id)) { True },
    requires: [],
    result: fn(s: State, ask, _now) {
      case table.get(s.accounts, ask.what) {
        Ok(Closed) | Error(Nil) -> option.None
        Ok(Open(balance:, ..)) | Ok(Frozen(balance:, ..)) ->
          option.Some(balance)
      }
    },
  )
}

fn orders_of(event: Event) -> List(BankOrder) {
  case event {
    Moved(transfer:, amount:, ..) -> [BankOrder(transfer:, amount:)]
    _ -> []
  }
}

fn amounts_are_positive() {
  tazuna.rule(fn(order: BankOrder, _, _) { order.amount > 0 })
}

fn no_balance_is_negative() {
  use state: State, _ <- tazuna.rule
  use _, account <- table.all(state.accounts)
  case account {
    Open(balance:, ..) | Frozen(balance:, ..) -> balance >= 0
    Closed -> True
  }
}

fn each_transfer_moves_something() {
  tazuna.rule(fn(state: State, _) {
    bag.all(state.transfers |> table.values, fn(t: Transfer) { t.amount > 0 })
  })
}
