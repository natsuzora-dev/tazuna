//// The IR the converter hands to Lean: Gleam's syntax with names resolved and
//// every node typed. Its JSON contract is the doc comment of
//// lean/Tazuna/Ir/Surface.lean; `to_json` writes exactly that shape.

import gleam/list
import gleam/option.{type Option, None, Some}
import tazuna/internal/json.{type Json, Array, Object, Str}
import tazuna/internal/names.{type Global}
import tazuna/internal/protocol

pub type At {
  At(line: Int, col: Int)
}

pub type Ty {
  Con(name: Global, args: List(Ty))
  Fun(params: List(Ty), ret: Ty)
  Tuple(items: List(Ty))
  Var(name: String)
}

pub type Annotation {
  ACon(name: Global, args: List(Annotation))
  AFun(params: List(Annotation), ret: Annotation)
  ATuple(items: List(Annotation))
  AVar(name: String)
  AHole(text: String)
}

pub type Expr(t) {
  Expr(at: At, ty: t, node: Node(t))
}

pub type Node(t) {
  IntLit(text: String)
  StrLit(text: String)
  Local(name: String)
  Ref(name: Global, targs: List(#(String, t)))
  Ctor(type_: Global, variant: String, args: List(Arg(t)))
  Field(record: Expr(t), label: String)
  Index(tuple: Expr(t), index: Int)
  Update(type_: Global, variant: String, record: Expr(t), fields: List(Arg(t)))
  Call(function: Expr(t), args: List(Arg(t)))
  Capture(
    label: Option(String),
    function: Expr(t),
    before: List(Arg(t)),
    after: List(Arg(t)),
  )
  Pipe(left: Expr(t), right: Expr(t))
  Lam(params: List(Param(t)), ret: Option(Annotation), body: Expr(t))
  Block(stmts: List(Stmt(t)))
  Case(subjects: List(Expr(t)), clauses: List(Clause(t)))
  ListOf(items: List(Expr(t)))
  TupleOf(items: List(Expr(t)))
  Bin(operator: BinOp, left: Expr(t), right: Expr(t))
  Un(operator: UnOp, arg: Expr(t))
}

pub type BinOp {
  And
  Or
  Lt
  LtEq
  Gt
  GtEq
  Add
  Sub
  Mul
  Div
  Rem
  Concat
  Eq
  NotEq
}

pub type UnOp {
  Negate
  Not
}

pub fn bin_symbol(op: BinOp) -> String {
  case op {
    And -> "&&"
    Or -> "||"
    Lt -> "<"
    LtEq -> "<="
    Gt -> ">"
    GtEq -> ">="
    Add -> "+"
    Sub -> "-"
    Mul -> "*"
    Div -> "/"
    Rem -> "%"
    Concat -> "<>"
    Eq -> "=="
    NotEq -> "!="
  }
}

pub fn un_symbol(op: UnOp) -> String {
  case op {
    Negate -> "-"
    Not -> "!"
  }
}

pub type Arg(t) {
  Positional(value: Expr(t))
  Labelled(label: String, value: Expr(t))
  Shorthand(at: At, label: String)
}

pub type Param(t) {
  Param(name: String, ty: t, annotation: Option(Annotation))
}

pub type Stmt(t) {
  Let(at: At, pattern: Pat(t), annotation: Option(Annotation), value: Expr(t))
  Use(at: At, patterns: List(#(Pat(t), Option(Annotation))), call: Expr(t))
  Do(value: Expr(t))
}

pub type Clause(t) {
  Clause(
    alternatives: List(List(Pat(t))),
    guard: Option(Expr(t)),
    body: Expr(t),
  )
}

pub type Pat(t) {
  Pat(at: At, ty: t, node: PatNode(t))
}

pub type PatNode(t) {
  PDiscard(name: String)
  PVar(name: String)
  PInt(text: String)
  PStr(text: String)
  PTuple(items: List(Pat(t)))
  PCtor(type_: Global, variant: String, args: List(PatArg(t)), spread: Bool)
  PAs(pattern: Pat(t), name: String)
}

pub type PatArg(t) {
  PPositional(pattern: Pat(t))
  PLabelled(label: String, pattern: Pat(t))
  PShorthand(at: At, label: String)
}

pub type TypeDef(t) {
  TypeDef(
    name: Global,
    params: List(String),
    variants: List(Variant(t)),
    at: At,
  )
}

pub type Variant(t) {
  Variant(name: String, fields: List(#(Option(String), t)))
}

pub type Alias(t) {
  Alias(name: Global, params: List(String), ty: t, at: At)
}

pub type Function(t) {
  Function(
    name: Global,
    params: List(FnParam(t)),
    ret: t,
    body: Expr(t),
    at: At,
  )
}

pub type FnParam(t) {
  FnParam(label: Option(String), name: String, ty: t)
}

pub type Constant(t) {
  Constant(name: Global, annotation: Option(t), value: Expr(t), at: At)
}

pub type Program(t) {
  Program(
    root: Global,
    sources: List(#(String, String)),
    types: List(TypeDef(t)),
    aliases: List(Alias(t)),
    functions: List(Function(t)),
    constants: List(Constant(t)),
  )
}

pub fn map_types(p: Program(a), f: fn(a) -> b) -> Program(b) {
  Program(
    root: p.root,
    sources: p.sources,
    types: list.map(p.types, fn(t) {
      TypeDef(
        t.name,
        t.params,
        list.map(t.variants, fn(v) {
          Variant(v.name, list.map(v.fields, fn(x) { #(x.0, f(x.1)) }))
        }),
        t.at,
      )
    }),
    aliases: list.map(p.aliases, fn(a) {
      Alias(a.name, a.params, f(a.ty), a.at)
    }),
    functions: list.map(p.functions, fn(x) {
      Function(
        x.name,
        list.map(x.params, fn(q) { FnParam(q.label, q.name, f(q.ty)) }),
        f(x.ret),
        map_expr(x.body, f),
        x.at,
      )
    }),
    constants: list.map(p.constants, fn(c) {
      Constant(c.name, option.map(c.annotation, f), map_expr(c.value, f), c.at)
    }),
  )
}

fn map_expr(e: Expr(a), f: fn(a) -> b) -> Expr(b) {
  let sub = map_expr(_, f)
  let args = fn(xs) { list.map(xs, map_arg(_, f)) }
  let node = case e.node {
    IntLit(text) -> IntLit(text)
    StrLit(text) -> StrLit(text)
    Local(name) -> Local(name)
    Ref(name, targs) -> Ref(name, list.map(targs, fn(t) { #(t.0, f(t.1)) }))
    Ctor(type_, variant, xs) -> Ctor(type_, variant, args(xs))
    Field(record, l) -> Field(sub(record), l)
    Index(tuple, k) -> Index(sub(tuple), k)
    Update(type_, variant, record, xs) ->
      Update(type_, variant, sub(record), args(xs))
    Call(g, xs) -> Call(sub(g), args(xs))
    Capture(label, g, before, after) ->
      Capture(label, sub(g), args(before), args(after))
    Pipe(l, r) -> Pipe(sub(l), sub(r))
    Lam(params, ret, body) ->
      Lam(
        list.map(params, fn(q) { Param(q.name, f(q.ty), q.annotation) }),
        ret,
        sub(body),
      )
    Block(stmts) -> Block(list.map(stmts, map_stmt(_, f)))
    Case(subjects, clauses) ->
      Case(
        list.map(subjects, sub),
        list.map(clauses, fn(c) {
          Clause(
            list.map(c.alternatives, list.map(_, map_pat(_, f))),
            option.map(c.guard, sub),
            sub(c.body),
          )
        }),
      )
    ListOf(items) -> ListOf(list.map(items, sub))
    TupleOf(items) -> TupleOf(list.map(items, sub))
    Bin(op, l, r) -> Bin(op, sub(l), sub(r))
    Un(op, x) -> Un(op, sub(x))
  }
  Expr(e.at, f(e.ty), node)
}

fn map_arg(a: Arg(a), f: fn(a) -> b) -> Arg(b) {
  case a {
    Positional(v) -> Positional(map_expr(v, f))
    Labelled(l, v) -> Labelled(l, map_expr(v, f))
    Shorthand(at, l) -> Shorthand(at, l)
  }
}

fn map_stmt(s: Stmt(a), f: fn(a) -> b) -> Stmt(b) {
  case s {
    Let(at, p, ann, v) -> Let(at, map_pat(p, f), ann, map_expr(v, f))
    Use(at, ps, call) ->
      Use(
        at,
        list.map(ps, fn(p) { #(map_pat(p.0, f), p.1) }),
        map_expr(call, f),
      )
    Do(v) -> Do(map_expr(v, f))
  }
}

fn map_pat(p: Pat(a), f: fn(a) -> b) -> Pat(b) {
  let sub = map_pat(_, f)
  let node = case p.node {
    PDiscard(n) -> PDiscard(n)
    PVar(n) -> PVar(n)
    PInt(text) -> PInt(text)
    PStr(text) -> PStr(text)
    PTuple(items) -> PTuple(list.map(items, sub))
    PCtor(type_, variant, args, spread) ->
      PCtor(
        type_,
        variant,
        list.map(args, fn(a) {
          case a {
            PPositional(q) -> PPositional(sub(q))
            PLabelled(l, q) -> PLabelled(l, sub(q))
            PShorthand(at, l) -> PShorthand(at, l)
          }
        }),
        spread,
      )
    PAs(q, n) -> PAs(sub(q), n)
  }
  Pat(p.at, f(p.ty), node)
}

/// Each reference to a function or constant in `e`, with its place, in the
/// order it is written.
pub fn references(e: Expr(t)) -> List(#(Global, At)) {
  let subs = list.flat_map(_, references)
  let args = list.flat_map(_, fn(a) {
    case a {
      Positional(v) | Labelled(_, v) -> references(v)
      Shorthand(..) -> []
    }
  })
  case e.node {
    IntLit(_) | StrLit(_) | Local(_) -> []
    Ref(name, _) -> [#(name, e.at)]
    Ctor(_, _, xs) -> args(xs)
    Field(x, _) | Index(x, _) | Un(_, x) | Lam(_, _, x) -> references(x)
    Update(_, _, record, xs) -> list.append(references(record), args(xs))
    Call(f, xs) -> list.append(references(f), args(xs))
    Capture(_, f, before, after) ->
      list.flatten([references(f), args(before), args(after)])
    Pipe(l, r) | Bin(_, l, r) -> list.append(references(l), references(r))
    Block(stmts) ->
      list.flat_map(stmts, fn(s) {
        case s {
          Let(value: v, ..) | Use(call: v, ..) | Do(v) -> references(v)
        }
      })
    Case(subjects, clauses) ->
      list.append(
        subs(subjects),
        list.flat_map(clauses, fn(c) {
          list.append(
            option.map(c.guard, references) |> option.unwrap([]),
            references(c.body),
          )
        }),
      )
    ListOf(items) | TupleOf(items) -> subs(items)
  }
}

pub fn to_json(p: Program(Ty)) -> Json {
  Object([
    #("tazuna_ir", json.Int(protocol.ir_version)),
    #("root", name_json(p.root)),
    #(
      "sources",
      Array(
        list.map(p.sources, fn(s) {
          Object([#("module", Str(s.0)), #("path", Str(s.1))])
        }),
      ),
    ),
    #(
      "types",
      Array(
        list.map(p.types, fn(t) {
          Object([
            #("name", name_json(t.name)),
            #("params", Array(list.map(t.params, Str))),
            #(
              "variants",
              Array(
                list.map(t.variants, fn(v) {
                  Object([
                    #("name", Str(v.name)),
                    #(
                      "fields",
                      Array(
                        list.map(v.fields, fn(f) {
                          Object(label(f.0, [#("ty", ty_json(f.1))]))
                        }),
                      ),
                    ),
                  ])
                }),
              ),
            ),
            #("at", at_json(t.at)),
          ])
        }),
      ),
    ),
    #(
      "aliases",
      Array(
        list.map(p.aliases, fn(a) {
          Object([
            #("name", name_json(a.name)),
            #("params", Array(list.map(a.params, Str))),
            #("ty", ty_json(a.ty)),
            #("at", at_json(a.at)),
          ])
        }),
      ),
    ),
    #(
      "functions",
      Array(
        list.map(p.functions, fn(f) {
          Object([
            #("name", name_json(f.name)),
            #(
              "params",
              Array(
                list.map(f.params, fn(q) {
                  Object(
                    label(q.label, [
                      #("name", Str(q.name)),
                      #("ty", ty_json(q.ty)),
                    ]),
                  )
                }),
              ),
            ),
            #("ret", ty_json(f.ret)),
            #("body", expr_json(f.body)),
            #("at", at_json(f.at)),
          ])
        }),
      ),
    ),
    #(
      "constants",
      Array(
        list.map(p.constants, fn(c) {
          Object([
            #("name", name_json(c.name)),
            #("ty", ty_json(option.unwrap(c.annotation, c.value.ty))),
            #("value", expr_json(c.value)),
            #("at", at_json(c.at)),
          ])
        }),
      ),
    ),
  ])
}

fn label(
  l: Option(String),
  rest: List(#(String, Json)),
) -> List(#(String, Json)) {
  case l {
    Some(l) -> [#("label", Str(l)), ..rest]
    None -> rest
  }
}

fn name_json(name: Global) -> Json {
  Str(names.text(name))
}

fn at_json(at: At) -> Json {
  Array([json.Int(at.line), json.Int(at.col)])
}

fn ty_json(t: Ty) -> Json {
  case t {
    Con(n, args) ->
      Object([#("con", name_json(n)), #("args", Array(list.map(args, ty_json)))])
    Fun(ps, r) ->
      Object([#("fn", Array(list.map(ps, ty_json))), #("ret", ty_json(r))])
    Tuple(items) -> Object([#("tuple", Array(list.map(items, ty_json)))])
    Var(n) -> Object([#("var", Str(n))])
  }
}

fn annotation_json(a: Annotation) -> Json {
  case a {
    ACon(n, args) ->
      Object([
        #("con", name_json(n)),
        #("args", Array(list.map(args, annotation_json))),
      ])
    AFun(ps, r) ->
      Object([
        #("fn", Array(list.map(ps, annotation_json))),
        #("ret", annotation_json(r)),
      ])
    ATuple(items) ->
      Object([#("tuple", Array(list.map(items, annotation_json)))])
    AVar(n) -> Object([#("var", Str(n))])
    AHole(text) -> Object([#("hole", Str(text))])
  }
}

fn optional(
  key: String,
  value: Option(a),
  f: fn(a) -> Json,
) -> List(#(String, Json)) {
  case value {
    Some(v) -> [#(key, f(v))]
    None -> []
  }
}

fn expr_json(e: Expr(Ty)) -> Json {
  let sub = expr_json
  let subs = fn(xs) { Array(list.map(xs, sub)) }
  let args = fn(xs) { Array(list.map(xs, arg_json)) }
  let fields = case e.node {
    IntLit(text) -> [#("op", Str("int")), #("text", Str(text))]
    StrLit(text) -> [#("op", Str("str")), #("text", Str(text))]
    Local(name) -> [#("op", Str("var")), #("name", Str(name))]
    Ref(name, targs) -> [
      #("op", Str("ref")),
      #("name", name_json(name)),
      #("targs", Object(list.map(targs, fn(t) { #(t.0, ty_json(t.1)) }))),
    ]
    Ctor(type_, variant, xs) -> [
      #("op", Str("ctor")),
      #("type", name_json(type_)),
      #("variant", Str(variant)),
      #("args", args(xs)),
    ]
    Field(record, l) -> [
      #("op", Str("field")),
      #("record", sub(record)),
      #("label", Str(l)),
    ]
    Index(tuple, k) -> [
      #("op", Str("index")),
      #("tuple", sub(tuple)),
      #("index", json.Int(k)),
    ]
    Update(type_, variant, record, xs) -> [
      #("op", Str("update")),
      #("type", name_json(type_)),
      #("variant", Str(variant)),
      #("record", sub(record)),
      #("fields", args(xs)),
    ]
    Call(f, xs) -> [#("op", Str("call")), #("fn", sub(f)), #("args", args(xs))]
    Capture(label, f, before, after) -> [
      #("op", Str("capture")),
      #("fn", sub(f)),
      #("before", args(before)),
      #("after", args(after)),
      ..optional("label", label, Str)
    ]
    Pipe(l, r) -> [#("op", Str("pipe")), #("left", sub(l)), #("right", sub(r))]
    Lam(params, ret, body) -> [
      #("op", Str("lam")),
      #(
        "params",
        Array(
          list.map(params, fn(p) {
            Object([
              #("name", Str(p.name)),
              #("ty", ty_json(p.ty)),
              ..optional("annotation", p.annotation, annotation_json)
            ])
          }),
        ),
      ),
      #("body", sub(body)),
      ..optional("return_annotation", ret, annotation_json)
    ]
    Block(stmts) -> [
      #("op", Str("block")),
      #("stmts", Array(list.map(stmts, stmt_json))),
    ]
    Case(subjects, clauses) -> [
      #("op", Str("case")),
      #("subjects", subs(subjects)),
      #(
        "clauses",
        Array(
          list.map(clauses, fn(c) {
            Object([
              #(
                "alternatives",
                Array(
                  list.map(c.alternatives, fn(alt) {
                    Array(list.map(alt, pat_json))
                  }),
                ),
              ),
              #("body", sub(c.body)),
              ..optional("guard", c.guard, sub)
            ])
          }),
        ),
      ),
    ]
    ListOf(items) -> [#("op", Str("list")), #("items", subs(items))]
    TupleOf(items) -> [#("op", Str("tuple")), #("items", subs(items))]
    Bin(op, l, r) -> [
      #("op", Str("bin")),
      #("operator", Str(bin_symbol(op))),
      #("left", sub(l)),
      #("right", sub(r)),
    ]
    Un(op, x) -> [
      #("op", Str("un")),
      #("operator", Str(un_symbol(op))),
      #("arg", sub(x)),
    ]
  }
  Object([#("ty", ty_json(e.ty)), #("at", at_json(e.at)), ..fields])
}

fn arg_json(a: Arg(Ty)) -> Json {
  case a {
    Positional(v) -> Object([#("value", expr_json(v))])
    Labelled(l, v) -> Object([#("label", Str(l)), #("value", expr_json(v))])
    Shorthand(at, l) -> Object([#("label", Str(l)), #("at", at_json(at))])
  }
}

fn stmt_json(s: Stmt(Ty)) -> Json {
  case s {
    Let(at, p, ann, v) ->
      Object([
        #("stmt", Str("let")),
        #("at", at_json(at)),
        #("pattern", pat_json(p)),
        #("value", expr_json(v)),
        ..optional("annotation", ann, annotation_json)
      ])
    Use(at, ps, call) ->
      Object([
        #("stmt", Str("use")),
        #("at", at_json(at)),
        #(
          "patterns",
          Array(
            list.map(ps, fn(p) {
              Object([
                #("pattern", pat_json(p.0)),
                ..optional("annotation", p.1, annotation_json)
              ])
            }),
          ),
        ),
        #("call", expr_json(call)),
      ])
    Do(v) -> Object([#("stmt", Str("expr")), #("value", expr_json(v))])
  }
}

fn pat_json(p: Pat(Ty)) -> Json {
  let sub = pat_json
  let fields = case p.node {
    PDiscard(n) -> [#("p", Str("discard")), #("name", Str(n))]
    PVar(n) -> [#("p", Str("var")), #("name", Str(n))]
    PInt(text) -> [#("p", Str("int")), #("text", Str(text))]
    PStr(text) -> [#("p", Str("str")), #("text", Str(text))]
    PTuple(items) -> [
      #("p", Str("tuple")),
      #("items", Array(list.map(items, sub))),
    ]
    PCtor(type_, variant, args, spread) -> [
      #("p", Str("ctor")),
      #("type", name_json(type_)),
      #("variant", Str(variant)),
      #(
        "args",
        Array(
          list.map(args, fn(a) {
            case a {
              PPositional(q) -> Object([#("pattern", sub(q))])
              PLabelled(l, q) ->
                Object([#("label", Str(l)), #("pattern", sub(q))])
              PShorthand(at, l) ->
                Object([#("label", Str(l)), #("at", at_json(at))])
            }
          }),
        ),
      ),
      #("spread", json.Bool(spread)),
    ]
    PAs(q, n) -> [#("p", Str("as")), #("pattern", sub(q)), #("name", Str(n))]
  }
  Object([#("ty", ty_json(p.ty)), #("at", at_json(p.at)), ..fields])
}
