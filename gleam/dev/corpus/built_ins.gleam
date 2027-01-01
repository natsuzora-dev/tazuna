//// Every function that has a meaning of its own (lean/Tazuna/Check/Library.lean),
//// and those of the library that are read as they are written. One that takes a
//// step runs at several moments, and one that takes nothing once.

import gleam/bool
import gleam/int
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/order
import gleam/pair
import gleam/result
import tazuna.{type Id, type Step}
import tazuna/bag.{type Bag, Empty, Tie}
import tazuna/calendar
import tazuna/date
import tazuna/duration
import tazuna/instant
import tazuna/string
import tazuna/table.{type Table}

fn numbers() -> List(Int) {
  [3, -1, 4, 1, -5, 9, 2, 6, -5, 3]
}

fn lists() -> List(List(Int)) {
  [[], [1], [2, 1], [1, 2], [3, 3, 3], numbers()]
}

pub fn list_lengths() {
  list.map(lists(), list.length)
}

pub fn list_contains() {
  list.map(lists(), list.contains(_, 3))
}

pub fn list_any() {
  list.map(lists(), list.any(_, fn(n) { n < 0 }))
}

pub fn list_all() {
  list.map(lists(), list.all(_, fn(n) { n > 0 }))
}

pub fn list_sum() {
  list.map(lists(), int.sum)
}

pub fn list_count() {
  list.map(lists(), list.count(_, where: fn(n) { n % 2 == 1 }))
}

pub fn list_filtered() {
  list.map(lists(), fn(l) {
    let small = list.filter(l, fn(n) { n < 3 })
    #(
      list.length(small),
      int.sum(small),
      small == [],
      small != [],
      list.any(small, fn(n) { n == 2 }),
      list.all(small, fn(n) { n > 0 }),
      list.contains(small, 1),
      list.contains(small, 9),
      bag.from_list(small),
      list.count(small, fn(n) { n == -5 }),
    )
  })
}

pub fn list_joined() {
  list.map(lists(), fn(l) {
    let more = list.append(l, list.reverse(list.filter(l, fn(n) { n == 1 })))
    #(list.length(more), int.sum(more), bag.from_list(more), more == [])
  })
}

pub fn list_flat() {
  let all = list.flatten(lists())
  let each =
    list.flat_map(lists(), fn(l) {
      [list.length(l), ..list.map(l, fn(n) { -n })]
    })
  #(list.length(all), list.length(each), list.contains(each, 9), int.sum(each))
}

fn half(n: Int) -> Result(Int, String) {
  case n % 2 {
    0 -> Ok(n / 2)
    _ -> Error("odd")
  }
}

pub fn list_kept() {
  let halves = list.filter_map(numbers(), half)
  let values = result.values(list.map(numbers(), half))
  let some =
    option.values(
      list.map(numbers(), fn(n) {
        case n > 2 {
          True -> Some(n)
          False -> None
        }
      }),
    )
  #(
    int.sum(halves),
    list.contains(halves, 3),
    int.sum(values),
    list.length(some),
    list.all(some, fn(n) { n < 9 }),
  )
}

pub fn emptiness() {
  list.map(lists(), fn(l) {
    #(list.is_empty(l), l == [], [] != l, list.is_empty(list.append(l, l)))
  })
}

fn ages() -> Table(String, Int) {
  table.from_list([#("ada", 36), #("bob", 7), #("cy", 36), #("bob", 8)])
}

pub fn table_built() {
  let empty: Table(Int, String) = table.new()
  #(
    ages(),
    empty,
    table.insert(ages(), "ada", 1),
    table.insert(ages(), "dee", 2),
    table.delete(ages(), "ada"),
    table.delete(ages(), "eve"),
  )
}

pub fn table_got() {
  list.map(["ada", "bob", "eve", ""], table.get(ages(), _))
}

pub fn table_merged() {
  let over = table.from_list([#("bob", 1), #("eve", 2)])
  #(table.merge(ages(), over), table.merge(over, ages()))
}

pub fn table_read() {
  let t = ages()
  #(table.size(t), table.keys(t), table.values(t))
}

pub fn table_asked() {
  let old = fn(name, age) { age > 7 && name != "cy" }
  let t = ages()
  #(
    table.filter(t, keeping: old),
    table.map_values(t, with: fn(name, age) { #(age, name) }),
    table.count(t, where: old),
    table.any(t, satisfying: old),
    table.all(t, satisfying: old),
    table.all(t, fn(_, age) { age > 7 }),
    table.any(t, fn(_, age) { age < 7 }),
  )
}

pub fn table_looked_up() {
  let next = fn(name) {
    use age <- table.lookup(ages(), name, or: "nobody")
    case age > 10 {
      True -> Ok(age)
      False -> Error("young")
    }
  }
  #(next("ada"), next("bob"), next("eve"))
}

pub fn table_equality() {
  let a = table.from_list([#(1, "a"), #(2, "b")])
  let b = table.from_list([#(2, "b"), #(1, "x"), #(1, "a")])
  #(a == b, table.delete(a, 1) == b, a == table.insert(a, 1, "x"))
}

pub fn table_of_tables() {
  let t = table.from_list([#(#(1, "a"), ages()), #(#(1, "b"), table.new())])
  #(
    table.map_values(t, fn(key, inner) { #(key.1, table.size(inner)) }),
    table.get(table.insert(t, #(1, "a"), table.new()), #(1, "a")),
  )
}

fn throws() -> Bag(Int) {
  bag.from_list(numbers())
}

pub fn bag_built() {
  #(
    throws(),
    bag.insert(throws(), 3),
    bag.size(throws()),
    bag.from_list([1, 2, 2]) == bag.from_list([2, 1, 2]),
    bag.from_list([1, 2]) == bag.from_list([2, 1, 2]),
    bag.from_list([1, 2, 2]) == bag.from_list([2, 1, 1]),
  )
}

pub fn bag_asked() {
  let odd = fn(n) { n % 2 != 0 }
  #(
    bag.filter(throws(), keeping: odd),
    bag.map(throws(), with: fn(n) { n / 2 }),
    bag.count(throws(), where: odd),
    bag.sum(throws(), of: fn(n) { n * 10 + 1 }),
    bag.any(throws(), satisfying: fn(n) { n > 8 }),
    bag.all(throws(), satisfying: fn(n) { n > -5 }),
    bag.contains(throws(), 9),
    bag.contains(throws(), 10),
  )
}

pub fn bag_of_nothing() {
  let empty: Bag(Int) = bag.from_list([])
  #(
    empty == bag.filter(throws(), keeping: fn(n) { n > 9 }),
    bag.any(empty, satisfying: fn(_) { True }),
    bag.all(empty, satisfying: fn(_) { False }),
  )
}

pub fn bag_picked() {
  let empty: Bag(Int) = bag.from_list([])
  #(
    bag.min_by(throws(), by: fn(n) { n * -1 }),
    bag.min_by(throws(), by: fn(n) { n }),
    bag.max_by(throws(), by: fn(n) { n }),
    bag.max_by(throws(), by: fn(n) { n * n % 7 }),
    bag.max_by(empty, by: fn(n) { n }) == Error(Empty),
    bag.min_by(bag.from_list([1, 1]), by: fn(n) { n }) == Error(Tie),
    bag.min_by(bag.from_list([4]), by: fn(_) { 0 }),
  )
}

pub fn moments(step: Step) {
  let later = instant.add(step.now, duration.hours(2))
  let before = instant.add(step.now, duration.seconds(-1))
  #(
    step.now,
    later,
    before,
    instant.diff(from: step.now, to: later),
    instant.diff(from: later, to: step.now),
    instant.is_before(step.now, later),
    instant.is_before(later, step.now),
    instant.is_before(later, later),
    instant.is_after(step.now, before),
    instant.is_after(before, step.now),
    instant.is_after(before, before),
    step.now == later,
  )
}

pub fn durations() {
  list.map([-3, 0, 1, 90], fn(n) {
    #(
      duration.milliseconds(n),
      duration.seconds(n),
      duration.minutes(n),
      duration.hours(n),
      duration.days(n),
      duration.add(duration.minutes(n), duration.seconds(5)),
      duration.minutes(60 * n) == duration.hours(n),
    )
  })
}

pub fn durations_divided() {
  let minute = duration.minutes(1)
  list.map([-60_001, -60_000, -59_999, 0, 59_999, 60_000, 60_001], fn(n) {
    let length = duration.milliseconds(n)
    #(
      duration.divide(length, by: minute),
      duration.divide(length, by: duration.minutes(-1)),
      duration.divide(length, by: duration.milliseconds(0)),
      duration.divide(minute, by: length),
      duration.divide(
        duration.add(length, duration.milliseconds(59_999)),
        by: minute,
      ),
    )
  })
}

pub fn ids(step: Step) {
  let task: Id = tazuna.new_id(step, "task")
  let again = tazuna.new_id(step, "task")
  let mail = tazuna.new_id(step, "mail")
  #(
    task,
    task == again,
    task == mail,
    table.from_list([#(task, 1), #(mail, 2)]),
  )
}

fn days() -> List(date.Date) {
  [
    -800_000,
    -719_468,
    -1,
    0,
    1,
    58,
    59,
    60,
    364,
    789,
    19_782,
    20_000,
    3_000_000,
  ]
  |> list.map(date.from_epoch_day)
}

pub fn dates() {
  list.map(days(), fn(d) {
    let later = date.add_days(d, 31)
    #(
      d,
      later,
      date.days_between(from: d, to: later),
      date.days_between(later, d),
    )
  })
}

pub fn dates_equal() {
  let d = date.from_epoch_day(2)
  #(
    date.add_days(d, 3) == date.from_epoch_day(5),
    date.add_days(d, 2) == date.from_epoch_day(5),
  )
}

pub fn dates_by_name() {
  list.map(days(), fn(d) {
    #(
      calendar.weekday(d),
      calendar.year_month_day(d),
      calendar.add_months_clamped(d, 1),
      calendar.add_months_clamped(d, -14),
      calendar.add_months_exact(d, 13),
    )
  })
}

pub fn dates_made() {
  #(
    calendar.date(2024, calendar.February, 29),
    calendar.date(2023, calendar.February, 29),
    calendar.date(1900, calendar.January, 0),
    calendar.days_in_month(2100, calendar.February),
    calendar.is_leap_year(2000),
  )
}

pub fn text_lengths() {
  list.map(
    ["", "abc", "é", "e\u{301}", "\u{1F600}", "日本", "\r\n"],
    string.length,
  )
}

pub fn of_result() {
  let all = [Ok(3), Ok(-4), Error("no")]
  list.map(all, fn(r) {
    #(
      result.is_ok(r),
      result.is_error(r),
      result.map(r, fn(n) { n * 2 }),
      result.map_error(r, fn(e) { e <> "!" }),
      result.try(r, half),
      result.unwrap(r, 7),
      result.lazy_unwrap(r, fn() { 8 }),
      result.or(r, Ok(1)),
      result.replace(r, "x"),
      result.replace_error(r, Nil),
      option.from_result(r),
    )
  })
}

pub fn result_flat() {
  let all: List(Result(Result(Int, Int), Int)) = [
    Ok(Ok(1)),
    Ok(Error(2)),
    Error(3),
  ]
  list.map(all, result.flatten)
}

pub fn of_option() {
  list.map([Some(3), Some(-4), None], fn(o: Option(Int)) {
    #(
      option.is_some(o),
      option.is_none(o),
      option.map(o, fn(n) { n * 2 }),
      option.then(o, fn(n) {
        case n > 0 {
          True -> Some("up")
          False -> None
        }
      }),
      option.unwrap(o, 9),
      option.lazy_unwrap(o, fn() { 8 }),
      option.or(o, Some(1)),
      option.to_result(o, "none"),
    )
  })
}

pub fn of_bool() {
  let guarded = fn(n) {
    use <- bool.guard(when: n < 0, return: "below")
    use <- bool.lazy_guard(when: n == 0, return: fn() { "zero" })
    "above"
  }
  #(
    list.map([-1, 0, 1], guarded),
    bool.negate(True),
    bool.and(True, False),
    bool.or(True, False),
    bool.exclusive_or(True, True),
  )
}

pub fn of_int() {
  list.map([-7, -2, 0, 3, 8], fn(n) {
    #(
      int.absolute_value(n),
      int.max(n, 1),
      int.min(n, 1),
      int.clamp(n, min: -3, max: 4),
      int.is_even(n),
      int.is_odd(n),
      int.negate(n),
      int.add(n, 1),
      int.subtract(n, 1),
      int.multiply(n, 3),
      int.compare(n, 0) == order.Lt,
      int.divide(n, 2),
      int.divide(n, 0),
      int.remainder(n, by: -3),
      int.modulo(n, by: 3),
      int.floor_divide(n, by: 3),
    )
  })
}

pub fn of_pair() {
  let p = #(1, "a")
  #(
    pair.first(p),
    pair.second(p),
    pair.swap(p),
    pair.map_first(p, fn(n) { n + 1 }),
    pair.new(True, p),
  )
}
