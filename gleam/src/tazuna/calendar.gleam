//// Civil-calendar rules on dates, in the proleptic Gregorian calendar.
////
//// They give the weekday, the year, month and day, month lengths and leap years, and they add months.
//// The formulas are Howard Hinnant's `days_from_civil` and `civil_from_days`.

import gleam/option
import tazuna/date

/// A day of the week, Monday first, as ISO 8601 orders them.
pub type Weekday {
  Monday
  Tuesday
  Wednesday
  Thursday
  Friday
  Saturday
  Sunday
}

pub type Month {
  January
  February
  March
  April
  May
  June
  July
  August
  September
  October
  November
  December
}

/// A date written as its year, month and day of the month.
pub type YearMonthDay {
  YearMonthDay(year: Int, month: Month, day: Int)
}

/// 1970-01-01, the day dates count from, was a Thursday: index 3 from Monday.
const epoch_weekday: Int = 3

/// The day of the week of the date.
pub fn weekday(date: date.Date) -> Weekday {
  case floor_mod(epoch_day(date) + epoch_weekday, 7) {
    0 -> Monday
    1 -> Tuesday
    2 -> Wednesday
    3 -> Thursday
    4 -> Friday
    5 -> Saturday
    _ -> Sunday
  }
}

/// The year, month and day of the month of the date.
pub fn year_month_day(date: date.Date) -> YearMonthDay {
  let z = epoch_day(date) + 719_468
  let era = floor_div(z, 146_097)
  let day_of_era = z - era * 146_097
  let leap_days = day_of_era / 1460 - day_of_era / 36_524 + day_of_era / 146_096
  let year_of_era = { day_of_era - leap_days } / 365
  let day_of_year =
    day_of_era - { 365 * year_of_era + year_of_era / 4 - year_of_era / 100 }
  let from_march = { 5 * day_of_year + 2 } / 153
  let day = day_of_year - { 153 * from_march + 2 } / 5 + 1
  let year = year_of_era + era * 400
  case from_march < 10 {
    True -> YearMonthDay(year:, month: month_of(from_march + 3), day:)
    False -> YearMonthDay(year: year + 1, month: month_of(from_march - 9), day:)
  }
}

/// The date with this year, month and day, or `None` when the month has no such day.
pub fn date(year: Int, month: Month, day: Int) -> option.Option(date.Date) {
  case day >= 1 && day <= days_in_month(year, month) {
    True -> option.Some(from_valid(year, month, day))
    False -> option.None
  }
}

/// The number of days of the month in that year.
pub fn days_in_month(year: Int, month: Month) -> Int {
  case month {
    February ->
      case is_leap_year(year) {
        True -> 29
        False -> 28
      }
    April | June | September | November -> 30
    _ -> 31
  }
}

/// Whether the year is a leap year.
pub fn is_leap_year(year: Int) -> Bool {
  year % 4 == 0 && { year % 100 != 0 || year % 400 == 0 }
}

/// The date that many months later (earlier when negative), kept within its month.
///
/// When that month is shorter than the date's day, the result is its last day.
/// So January 31 plus a month is the last day of February.
pub fn add_months_clamped(date: date.Date, months: Int) -> date.Date {
  let ymd = year_month_day(date)
  let #(year, month) = shift_month(ymd, months)
  let last = days_in_month(year, month)
  case ymd.day <= last {
    True -> from_valid(year, month, ymd.day)
    False -> from_valid(year, month, last)
  }
}

/// The date that many months later (earlier when negative) on the same day of the month.
///
/// It is `None` when that month has no such day.
/// So January 31 plus a month is `None`.
pub fn add_months_exact(
  start: date.Date,
  months: Int,
) -> option.Option(date.Date) {
  let ymd = year_month_day(start)
  let #(year, month) = shift_month(ymd, months)
  date(year, month, ymd.day)
}

fn shift_month(ymd: YearMonthDay, months: Int) -> #(Int, Month) {
  let index = ymd.year * 12 + number_of(ymd.month) - 1 + months
  #(floor_div(index, 12), month_of(floor_mod(index, 12) + 1))
}

fn from_valid(year: Int, month: Month, day: Int) -> date.Date {
  let m = number_of(month)
  let #(y, from_march) = case m > 2 {
    True -> #(year, m - 3)
    False -> #(year - 1, m + 9)
  }
  let era = floor_div(y, 400)
  let year_of_era = y - era * 400
  let day_of_year = { 153 * from_march + 2 } / 5 + day - 1
  let day_of_era =
    year_of_era * 365 + year_of_era / 4 - year_of_era / 100 + day_of_year
  date.from_epoch_day(era * 146_097 + day_of_era - 719_468)
}

fn epoch_day(of: date.Date) -> Int {
  date.days_between(from: date.from_epoch_day(0), to: of)
}

fn number_of(month: Month) -> Int {
  case month {
    January -> 1
    February -> 2
    March -> 3
    April -> 4
    May -> 5
    June -> 6
    July -> 7
    August -> 8
    September -> 9
    October -> 10
    November -> 11
    December -> 12
  }
}

fn month_of(number: Int) -> Month {
  case number {
    1 -> January
    2 -> February
    3 -> March
    4 -> April
    5 -> May
    6 -> June
    7 -> July
    8 -> August
    9 -> September
    10 -> October
    11 -> November
    _ -> December
  }
}

fn floor_div(a: Int, b: Int) -> Int {
  case a >= 0 {
    True -> a / b
    False -> { a - b + 1 } / b
  }
}

fn floor_mod(a: Int, b: Int) -> Int {
  a - b * floor_div(a, b)
}
