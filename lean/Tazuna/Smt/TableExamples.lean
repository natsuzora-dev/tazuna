import Tazuna.Smt.Call

namespace Tazuna.Smt

private def sample : TermTable × List Nat :=
  let b : Build TermTable.empty fun _ => List Nat :=
    (G.var .int 0).bind fun _ x =>
    (G.int 1).bind fun h2 one =>
    (G.add (x.lift h2) one).bind fun h3 a =>
    (G.add (x.lift (h2.trans h3)) (one.lift h3)).bind fun h4 b =>
    (G.param .int 0).bind fun h5 p =>
    (G.add p (one.lift (h3.trans (h4.trans h5)))).bind fun h6 body =>
    let x' := x.lift (h2.trans (h3.trans (h4.trans (h5.trans h6))))
    (G.call body (.cons x' .nil)).bind fun _ c =>
    .pure [x.id, one.id, a.id, b.id, p.id, body.id, c.id]
  (b.tab, b.val)

private def model : SolverModel :=
  { vars := fun _ => .int 41, divZero := id, modZero := id, selOther := fun _ _ _ => .int 0, defs := fun _ => .bool false,
    funs := fun _ _ => 0, params := fun _ => .bool false, calls := fun _ _ => .bool false, lets := fun _ => .bool false }

#guard match sample with
  | (t, [_, _, a, b, _, _, _]) => a == b && t.size == 6
  | _ => false

#guard match sample with
  | (t, [_, _, a, _, _, _, c]) => t.denOf model a == .int 42 && t.denOf model c == .int 42
  | _ => false

#guard
  let b := (G.param .bool 0 (t := .empty)).bind fun _ p => (G.int 1).bind fun h1 one => (G.int 2).bind fun h2 two =>
    (G.ite (p.lift (h1.trans h2)) (one.lift h2) two).bind fun _ body => (G.lit true).bind fun h4 yes =>
    (G.call (body.lift h4) (.cons yes .nil)).bind fun _ r => .pure (one.id, r.id)
  b.val.1 == b.val.2

#guard match sample with
  | (t, [_, _, a, _, _, _, _]) =>
    let k₁ := G.int 2 (t := t.fork)
    let k₂ := G.int 2 (t := t.fork)
    let a' := (G.var .int 0).bind (t := t.fork) fun _ x => (G.int 1).bind fun h one => G.add (x.lift h) one
    k₁.val.id == k₂.val.id && k₁.val.id == t.size && k₁.tab.size == t.size + 1 && t.size == 6 && a'.val.id == a &&
      (t.lookup (.lit (.int 2))).isNone && k₁.tab.lookup (.lit (.int 2)) == some k₁.val.id
  | _ => false

end Tazuna.Smt
