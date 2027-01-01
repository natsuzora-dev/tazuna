import base.{type Always, type Data}
import tazuna

pub type Tree {
  Leaf
  Node(left: Tree, right: Tree)
}

pub fn spec() -> tazuna.Spec {
  base.ruled(holds())
}

fn holds() -> Always {
  tazuna.rule(fn(_data: Data, _own) { Node(Leaf, Leaf) != Leaf })
}
