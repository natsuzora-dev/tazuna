//// A field that only one variant has, read wherever Gleam knows which variant
//// the value is.

import gleam/int
import gleam/list

import tazuna.{type Id}
import tazuna/string as text

pub type Event {
  Counted(id: Id, count: Int)
  Forgotten(id: Id)
}

pub type Seen {
  Shown(id: Int, count: Int)
  Hidden(id: Int)
}

pub type Box {
  Box(inner: Event, other: Int)
}

pub fn made_here(step: tazuna.Step) {
  let id = tazuna.new_id(step, "a")
  let c = Counted(id, 1)
  let d = Counted(..c, count: c.count + 1)
  let f = fn() { d.count + c.count }
  let n = case c.count {
    1 -> 5
    _ -> 2
  }
  let e = {
    Counted(id, n)
  }
  #(f(), list.map([1, 2], fn(k) { c.count + k }), e.count)
}

pub fn known_by_a_clause(step: tazuna.Step) {
  let id = tazuna.new_id(step, "a")
  let b = Box(Counted(id, 7), 1)
  let x = b.inner
  case x, b {
    Counted(..), _ if x.count > 3 -> x.count
    Counted(count: 1, ..) as y, _ | Counted(count: 2, ..) as y, _ -> y.count
    Counted(..) as y, _ -> y.count
    Forgotten(..), Box(inner: Counted(..) as z, ..) -> z.count
    Forgotten(..), _ -> 0
  }
}

pub fn copied(step: tazuna.Step) {
  let id = tazuna.new_id(step, "a")
  let es = [Counted(id, 7), Forgotten(id), Counted(id, 9)]
  list.map(es, fn(e) {
    case e {
      Counted(..) -> {
        let get = fn() { e.count }
        let copy = e
        let again = Counted(..copy, count: get() + copy.count)
        again.count
      }
      Forgotten(..) -> 0
    }
  })
}

pub fn read_inside_and_out(step: tazuna.Step) {
  let t = #(tazuna.new_id(step, "a"), #("two", True), [3])
  let #(_, #(b, _), c) = t
  #(b, t.1.0, c)
}

pub fn of_alternatives(step: tazuna.Step) {
  let id = tazuna.new_id(step, "a")
  let pairs = [
    #(Counted(id, 1), Forgotten(id)),
    #(Forgotten(id), Counted(id, 2)),
    #(Forgotten(id), Forgotten(id)),
  ]
  list.map(pairs, fn(pair) {
    case pair {
      #(Counted(..) as y, _) | #(_, Counted(..) as y) -> y.count
      _ -> 0
    }
  })
}

fn same(x: a) -> a {
  x
}

pub fn without_a_clause() {
  let made = Shown(..Shown(1, 2), count: 5).count
  let #(taken, _) = #(Shown(1, 6), 3)
  let of_a_block = {
    let inner = Shown(1, 7)
    inner
  }
  let ends = Shown(_, 8)
  let #(#(deep, _), _) = #(#(Shown(1, same(9)), 0), 0)
  [made, taken.count, of_a_block.count, ends(1).count, deep.count]
}

pub fn within_a_clause() {
  list.map([Shown(1, 2), Shown(2, 1), Hidden(7)], fn(e) {
    let twice = case e, e.id {
      Shown(..), 1 | Shown(..), 2 -> e.count * 2
      _, _ -> 0
    }
    case e {
      Shown(..) as x if x.count > 1 -> #(e.count + x.count, twice, e)
      Shown(..) as x -> {
        let y = x
        let z = y
        #(
          list.map([1], fn(k) { z.count + k }) |> int.sum,
          twice,
          Shown(..e, id: 9),
        )
      }
      _ -> #(e.id, twice, e)
    }
  })
}

/// Each was once read as something else, or not at all.
pub fn once_wrong() {
  let of_what_is_made = case same(#(0, same(Hidden(2)))) {
    #(_, Shown(..)) -> 2
    #(n, _) -> n
  }
  let of_another = case same(Hidden(2)) {
    Shown(1, 3) -> 1
    Shown(3, 3) as p -> p.count
    Hidden(3) | Shown(..) -> 4
    p -> p.id
  }
  let past_a_name =
    list.map([Shown(7, 1), Hidden(0), Hidden(5)], fn(e) {
      let given = {
        let _ = 7
        e
      }
      case given, "b" <> "" {
        Hidden(0), "a" -> e
        Shown(..), p -> Shown(e.id, text.length(p))
        _, _ -> Shown(e.id, 0)
      }
    })
  let in_the_last =
    list.map([Shown(3, 2), Hidden(4)], fn(e) {
      case e {
        Shown(..) -> #(5, e)
        _ -> #(6, e)
      }
    })
  #(of_what_is_made, of_another, past_a_name, in_the_last)
}
