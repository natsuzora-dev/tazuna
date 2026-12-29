//// The IR the converter hands to Lean: Gleam's syntax with names resolved and
//// the types the source writes. Lean infers every other type. `to_json` writes the shape
//// lean/Tazuna/Ir/Surface.lean reads.

import gleam/list
import gleam/option.{type Option, None, Some}
import tazuna/internal/json.{type Json, Array, Object, Str}
import tazuna/internal/names.{type Global}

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

pub type Expr {
  Expr(at: At, node: Node)
}

pub type Node {
  IntLit(text: String)
  StrLit(text: String)
  Local(name: String)
  Ref(name: Global)
  Ctor(type_: Global, variant: String, args: List(Arg))
  Field(record: Expr, label: String)
  Index(tuple: Expr, index: Int)
  Update(
    type_: Global,
    variant: String,
    record: Expr,
    fields: List(FieldUpdate),
  )
  Call(function: Expr, args: List(Arg))
  Capture(
    label: Option(String),
    function: Expr,
    before: List(Arg),
    after: List(Arg),
  )
  Pipe(left: Expr, right: Expr)
  Lam(params: List(Param), ret: Option(Annotation), body: Expr)
  Block(stmts: List(Stmt))
  Case(subjects: List(Expr), clauses: List(Clause))
  ListOf(items: List(Expr))
  TupleOf(items: List(Expr))
  Bin(operator: BinOp, left: Expr, right: Expr)
  Un(operator: UnOp, arg: Expr)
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

/// `Shorthand` is `label:`, whose value is what the label's name stands for
/// there: a variable, or a constant or function of the module. The engine
/// gets it as `Labelled`, and only printing it back tells the two apart.
pub type Arg {
  Positional(value: Expr)
  Labelled(label: String, value: Expr)
  Shorthand(label: String, value: Expr)
}

pub type FieldUpdate {
  FieldUpdate(label: String, value: Expr, shorthand: Bool)
}

pub type Param {
  Param(name: String, annotation: Option(Annotation))
}

pub type Stmt {
  Let(at: At, pattern: Pat, annotation: Option(Annotation), value: Expr)
  Use(at: At, patterns: List(#(Pat, Option(Annotation))), call: Expr)
  Do(value: Expr)
}

pub type Clause {
  Clause(alternatives: List(List(Pat)), guard: Option(Expr), body: Expr)
}

pub type Pat {
  Pat(at: At, node: PatNode)
}

pub type PatNode {
  PDiscard(name: String)
  PVar(name: String)
  PInt(text: String)
  PStr(text: String)
  PTuple(items: List(Pat))
  PCtor(type_: Global, variant: String, args: List(PatArg), spread: Bool)
  PAs(pattern: Pat, name: String)
}

pub type PatArg {
  PPositional(pattern: Pat)
  PLabelled(label: String, pattern: Pat)
  /// `label:`, which binds the field to a variable of the label's name. The
  /// engine gets it as `PLabelled`.
  PShorthand(at: At, label: String)
}

pub type TypeDef {
  TypeDef(name: Global, params: List(String), variants: List(Variant), at: At)
}

pub type Variant {
  Variant(name: String, fields: List(#(Option(String), Ty)))
}

pub type Function {
  Function(name: Global, params: List(FnParam), ret: Ty, body: Expr, at: At)
}

pub type FnParam {
  FnParam(label: Option(String), name: String, ty: Ty)
}

pub type Constant {
  Constant(name: Global, annotation: Ty, value: Expr, at: At)
}

pub type Module {
  Module(
    name: String,
    path: String,
    types: List(TypeDef),
    functions: List(Function),
    constants: List(Constant),
  )
}

pub type Program {
  Program(modules: List(Module))
}

/// Each reference to a function or constant in `e`, with its place, in the
/// order it is written.
pub fn references(e: Expr) -> List(#(Global, At)) {
  let subs = list.flat_map(_, references)
  let args = list.flat_map(_, fn(a) {
    case a {
      Positional(v) | Labelled(_, v) | Shorthand(_, v) -> references(v)
    }
  })
  case e.node {
    IntLit(_) | StrLit(_) | Local(_) -> []
    Ref(name) -> [#(name, e.at)]
    Ctor(_, _, xs) -> args(xs)
    Field(x, _) | Index(x, _) | Un(_, x) | Lam(_, _, x) -> references(x)
    Update(_, _, record, xs) ->
      list.append(references(record), subs(list.map(xs, fn(x) { x.value })))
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

pub fn to_json(p: Program) -> Json {
  Object([#("modules", Array(list.map(p.modules, module_json)))])
}

fn module_json(p: Module) -> Json {
  Object([
    #("name", Str(p.name)),
    #("path", Str(p.path)),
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
            #("value", expr_json(c.value)),
            #("at", at_json(c.at)),
            #("annotation", ty_json(c.annotation)),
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

fn expr_json(e: Expr) -> Json {
  let sub = expr_json
  let subs = fn(xs) { Array(list.map(xs, sub)) }
  let args = fn(xs) { Array(list.map(xs, arg_json)) }
  let fields = case e.node {
    IntLit(text) -> [#("op", Str("int")), #("text", Str(text))]
    StrLit(text) -> [#("op", Str("str")), #("text", Str(text))]
    Local(name) -> [#("op", Str("var")), #("name", Str(name))]
    Ref(name) -> [#("op", Str("ref")), #("name", name_json(name))]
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
      #("fields", Array(list.map(xs, field_update_json))),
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
  Object([#("at", at_json(e.at)), ..fields])
}

fn arg_json(a: Arg) -> Json {
  case a {
    Positional(v) -> Object([#("value", expr_json(v))])
    Labelled(l, v) | Shorthand(l, v) ->
      Object([#("label", Str(l)), #("value", expr_json(v))])
  }
}

fn field_update_json(f: FieldUpdate) -> Json {
  Object([#("label", Str(f.label)), #("value", expr_json(f.value))])
}

fn stmt_json(s: Stmt) -> Json {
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

fn pat_json(p: Pat) -> Json {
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
                Object([#("label", Str(l)), #("pattern", sub(Pat(at, PVar(l))))])
            }
          }),
        ),
      ),
      #("spread", json.Bool(spread)),
    ]
    PAs(q, n) -> [#("p", Str("as")), #("pattern", sub(q)), #("name", Str(n))]
  }
  Object([#("at", at_json(p.at)), ..fields])
}
