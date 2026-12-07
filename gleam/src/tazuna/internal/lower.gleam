//// The spec's Gleam as IR: each declaration with its names resolved and the
//// types the source writes, and the subset's restrictions that the syntax and
//// the declarations show. Lean infers every other type, and refuses what
//// needs one, such as a field not every variant has.

import glance as g
import gleam/dict.{type Dict}
import gleam/list
import gleam/option.{type Option, None, Some}
import gleam/result
import gleam/set.{type Set}
import tazuna/internal/dsl_source
import tazuna/internal/ir.{
  type Annotation, type Ty, Con, Expr, Fun, Pat, Tuple, Var,
}
import tazuna/internal/kind.{
  AnnotationNeeded, Assert, BitArray, ConstructorValue, Echo, Float,
  ForeignFunction, ForeignType, LetAssert, ListPattern, ListSpread,
  MixedReference, MultiVariantUpdate, Panic, StringPrefixPattern, Todo,
}
import tazuna/internal/names.{type Global, InModule, Prelude}
import tazuna/internal/spec_source.{
  type Finding, type ModuleInfo, bail, disagrees, finding, partition,
}

/// Every type and alias the DSL and the spec declare.
pub opaque type Declarations {
  Declarations(
    env: Environment,
    all: List(ModuleInfo),
    spec: List(ModuleInfo),
    typedefs: List(ir.TypeDef),
    aliases: List(ir.Alias),
  )
}

pub fn declare(
  dsls: List(ModuleInfo),
  spec: List(ModuleInfo),
) -> Result(Declarations, List(Finding)) {
  let all = list.append(dsls, spec)
  let type_names =
    set.from_list(
      list.flatten([
        list.map(["Int", "String", "List"], Prelude),
        list.map(prelude_types(), fn(t) { t.0 }),
        list.flat_map(all, fn(m) {
          list.append(
            list.map(m.ast.custom_types, fn(d) {
              InModule(m.name, d.definition.name)
            }),
            list.map(m.ast.type_aliases, fn(a) {
              InModule(m.name, a.definition.name)
            }),
          )
        }),
      ]),
    )
  let #(typedefs, type_findings) =
    list.flat_map(all, fn(m) {
      list.map(list.reverse(m.ast.custom_types), fn(d) {
        type_def(type_names, m, d.definition)
      })
    })
    |> partition
  use <- bail(type_findings)
  let #(aliases, alias_findings) =
    list.flat_map(all, fn(m) {
      list.map(list.reverse(m.ast.type_aliases), fn(d) {
        let a = d.definition
        declared(type_names, m, a.aliased)
        |> result.map(ir.Alias(
          InModule(m.name, a.name),
          a.parameters,
          _,
          spec_source.at(m, a.location),
        ))
      })
    })
    |> partition
  use <- bail(alias_findings)
  let alias_defs =
    dict.from_list(
      list.map(aliases, fn(a) { #(a.name, AliasDef(a.params, a.ty)) }),
    )
  let types =
    dict.merge(
      dict.from_list(prelude_types()),
      dict.from_list(
        list.map(typedefs, fn(t) {
          #(
            t.name,
            list.map(t.variants, fn(v) {
              ir.Variant(
                v.name,
                list.map(v.fields, fn(f) { #(f.0, expand(alias_defs, f.1)) }),
              )
            }),
          )
        }),
      ),
    )
  let env =
    Environment(
      dsl_modules: list.map(dsls, fn(m) { m.name }),
      mods: dict.from_list(list.map(all, fn(m) { #(m.name, m) })),
      type_names:,
      types:,
      aliases: alias_defs,
      globals: dict.new(),
    )
  Ok(Declarations(env, all, spec, typedefs, aliases))
}

/// Each declared type, with the declared types its fields name.
pub fn type_graph(d: Declarations) -> Dict(Global, List(Global)) {
  dict.map_values(d.env.types, fn(_, variants) {
    list.flat_map(variants, fn(v) {
      list.flat_map(v.fields, fn(f) { named_types(f.1) })
    })
    |> list.filter(dict.has_key(d.env.types, _))
  })
}

/// `t` with every alias in it unfolded.
pub fn unalias(d: Declarations, t: Ty) -> Ty {
  expand(d.env.aliases, t)
}

/// The spec's program: its own types, aliases, functions and constants.
pub fn program(
  d: Declarations,
  root: Global,
) -> Result(ir.Program, List(Finding)) {
  let #(sigs, sig_findings) =
    list.flat_map(d.all, fn(m) {
      list.append(
        list.map(m.ast.functions, fn(f) { function_sig(d.env, m, f.definition) }),
        list.map(m.ast.constants, fn(c) { constant_sig(d.env, m, c.definition) }),
      )
    })
    |> partition
  use <- bail(sig_findings)
  let env =
    Environment(
      ..d.env,
      globals: dict.from_list(
        list.flatten([
          list.flat_map(dict.to_list(d.env.types), fn(t) {
            list.map(t.1, fn(v) {
              #(names.constructor(t.0, v.name), GCtor(t.0, v.name))
            })
          }),
          sigs,
        ]),
      ),
    )
  let #(functions, constants, findings) =
    list.fold(d.spec, #([], [], []), fn(acc, m) {
      let acc =
        list.fold(list.reverse(m.ast.functions), acc, fn(acc, f) {
          let #(fns, cs, fs) = acc
          case function(env, m, f.definition) {
            Ok(f) -> #([f, ..fns], cs, fs)
            Error(e) -> #(fns, cs, [e, ..fs])
          }
        })
      list.fold(list.reverse(m.ast.constants), acc, fn(acc, c) {
        let #(fns, cs, fs) = acc
        case constant(env, m, c.definition) {
          Ok(c) -> #(fns, [c, ..cs], fs)
          Error(e) -> #(fns, cs, [e, ..fs])
        }
      })
    })
  use <- bail(list.reverse(findings))
  let user = fn(name) { !list.any(env.dsl_modules, names.in_module(name, _)) }
  Ok(ir.Program(
    root:,
    sources: list.map(d.spec, fn(m) { #(m.name, m.path) }),
    types: list.filter(d.typedefs, fn(t) { user(t.name) }),
    aliases: list.filter(d.aliases, fn(a) { user(a.name) }),
    functions: list.reverse(functions),
    constants: list.reverse(constants),
  ))
}

/// What a value name means: a function or constant with the types its
/// declaration writes, or a constructor.
type GlobalDef {
  GFn(params: List(Ty), ret: Ty)
  GConst(annotation: Option(Ty))
  GCtor(type_: Global, variant: String)
}

type AliasDef {
  AliasDef(params: List(String), body: Ty)
}

type Environment {
  Environment(
    dsl_modules: List(String),
    mods: Dict(String, ModuleInfo),
    /// Every type and alias, by global name, which a declaration may write
    /// before its definition is read.
    type_names: Set(Global),
    /// Each type's variants, their field types with aliases unfolded.
    types: Dict(Global, List(ir.Variant)),
    aliases: Dict(Global, AliasDef),
    globals: Dict(Global, GlobalDef),
  )
}

fn prelude_types() -> List(#(Global, List(ir.Variant))) {
  let v = fn(name, fields) {
    ir.Variant(name, list.map(fields, fn(t) { #(None, t) }))
  }
  [
    #(Prelude("Bool"), [v("True", []), v("False", [])]),
    #(Prelude("Nil"), [v("Nil", [])]),
    #(Prelude("Result"), [v("Ok", [Var("a")]), v("Error", [Var("e")])]),
    #(InModule("gleam/option", "Option"), [v("Some", [Var("a")]), v("None", [])]),
  ]
}

const float_message = "Float: SMT reals are not IEEE floats; use Int"

const bit_array_message =
  "BitArray is outside the spec subset: hold the data as an Int, a String or a custom type"

fn named_types(t: Ty) -> List(Global) {
  case t {
    Con(n, args) -> [n, ..list.flat_map(args, named_types)]
    Tuple(items) -> list.flat_map(items, named_types)
    Fun(ps, r) -> list.flat_map([r, ..ps], named_types)
    Var(_) -> []
  }
}

fn alias_module(m: ModuleInfo, alias: String) -> Result(String, Nil) {
  list.key_find(m.imports.aliases, alias)
}

/// The global a reference written `alias.name` or `name` means: an alias
/// names its module; a bare name is the module's own, else an unqualified
/// import, else the prelude's.
fn reference(
  m: ModuleInfo,
  span: g.Span,
  module: Option(String),
  name: String,
  unqualified: List(#(String, Global)),
  own: fn(Global) -> Bool,
) -> Result(Global, Finding) {
  case module {
    Some(alias) ->
      case alias_module(m, alias) {
        Error(_) -> Error(disagrees(m, span))
        Ok(module) -> {
          let global = InModule(module, name)
          case list.any(unqualified, fn(u) { u.1 == global }) {
            True ->
              Error(finding(
                m,
                MixedReference,
                span,
                alias
                  <> "."
                  <> name
                  <> " is also imported unqualified; write it unqualified",
              ))
            False -> Ok(global)
          }
        }
      }
    None -> {
      let mine = InModule(m.name, name)
      case own(mine), list.key_find(unqualified, name) {
        True, _ -> Ok(mine)
        False, Ok(global) -> Ok(global)
        False, Error(_) -> Ok(Prelude(name))
      }
    }
  }
}

fn type_global(
  type_names: Set(Global),
  m: ModuleInfo,
  span: g.Span,
  module: Option(String),
  name: String,
) -> Result(Global, Finding) {
  let known = set.contains(type_names, _)
  use global <- result.try(reference(
    m,
    span,
    module,
    name,
    m.imports.types,
    known,
  ))
  case known(global), global {
    True, _ -> Ok(global)
    False, Prelude("Float") -> Error(finding(m, Float, span, float_message))
    False, Prelude("BitArray") ->
      Error(finding(m, BitArray, span, bit_array_message))
    False, Prelude(_) ->
      Error(finding(
        m,
        ForeignType,
        span,
        "type " <> name <> " is outside the spec subset",
      ))
    False, InModule(module, _) ->
      Error(finding(
        m,
        ForeignType,
        span,
        "type "
          <> name
          <> " comes from "
          <> module
          <> "; a spec uses Int, String, Bool, Nil, List, Result, Option, tazuna's types and its own",
      ))
  }
}

/// A type a declaration writes: it has no hole.
fn declared(
  type_names: Set(Global),
  m: ModuleInfo,
  t: g.Type,
) -> Result(Ty, Finding) {
  case t {
    g.VariableType(_, n) -> Ok(Var(n))
    g.HoleType(span, _) ->
      Error(finding(m, AnnotationNeeded, span, "write the type here"))
    g.TupleType(_, items) ->
      list.try_map(items, declared(type_names, m, _)) |> result.map(Tuple)
    g.FunctionType(_, ps, r) -> {
      use ps <- result.try(list.try_map(ps, declared(type_names, m, _)))
      use r <- result.map(declared(type_names, m, r))
      Fun(ps, r)
    }
    g.NamedType(span, name, module, args) -> {
      use global <- result.try(type_global(type_names, m, span, module, name))
      use args <- result.map(list.try_map(args, declared(type_names, m, _)))
      Con(global, args)
    }
  }
}

fn expand(aliases: Dict(Global, AliasDef), t: Ty) -> Ty {
  case t {
    Con(n, args) -> {
      let args = list.map(args, expand(aliases, _))
      case dict.get(aliases, n) {
        Ok(AliasDef(params, body)) ->
          expand(aliases, instantiate(body, list.zip(params, args)))
        Error(_) -> Con(n, args)
      }
    }
    Fun(ps, r) -> Fun(list.map(ps, expand(aliases, _)), expand(aliases, r))
    Tuple(items) -> Tuple(list.map(items, expand(aliases, _)))
    Var(_) -> t
  }
}

fn instantiate(t: Ty, by: List(#(String, Ty))) -> Ty {
  case t {
    Var(n) -> list.key_find(by, n) |> result.unwrap(t)
    Con(n, args) -> Con(n, list.map(args, instantiate(_, by)))
    Fun(ps, r) -> Fun(list.map(ps, instantiate(_, by)), instantiate(r, by))
    Tuple(items) -> Tuple(list.map(items, instantiate(_, by)))
  }
}

fn type_def(
  type_names: Set(Global),
  m: ModuleInfo,
  t: g.CustomType,
) -> Result(ir.TypeDef, Finding) {
  use variants <- result.map(
    list.try_map(t.variants, fn(v) {
      list.try_map(v.fields, fn(f) {
        case f {
          g.LabelledVariantField(item, label) ->
            declared(type_names, m, item)
            |> result.map(fn(t) { #(Some(label), t) })
          g.UnlabelledVariantField(item) ->
            declared(type_names, m, item) |> result.map(fn(t) { #(None, t) })
        }
      })
      |> result.map(ir.Variant(v.name, _))
    }),
  )
  ir.TypeDef(
    InModule(m.name, t.name),
    t.parameters,
    variants,
    spec_source.at(m, t.location),
  )
}

fn has_type_variable(t: Ty) -> Bool {
  case t {
    Var(_) -> True
    Con(_, args) | Tuple(args) -> list.any(args, has_type_variable)
    Fun(ps, r) -> list.any([r, ..ps], has_type_variable)
  }
}

fn param_name(n: g.AssignmentName) -> String {
  case n {
    g.Named(n) -> n
    g.Discarded(n) -> "_" <> n
  }
}

fn function_sig(
  env: Environment,
  m: ModuleInfo,
  f: g.Function,
) -> Result(#(Global, GlobalDef), Finding) {
  let needed =
    finding(
      m,
      AnnotationNeeded,
      f.location,
      "annotate every parameter and the return type of " <> f.name,
    )
  use ps <- result.try(
    list.try_map(f.parameters, fn(p) {
      case p.type_ {
        Some(t) -> declared(env.type_names, m, t)
        None -> Error(needed)
      }
    }),
  )
  use r <- result.map(case f.return {
    Some(t) -> declared(env.type_names, m, t)
    None -> Error(needed)
  })
  #(InModule(m.name, f.name), GFn(ps, r))
}

/// A constant's written type has no type variable. One written without a type
/// has its value's, which Lean infers.
fn constant_sig(
  env: Environment,
  m: ModuleInfo,
  c: g.Constant,
) -> Result(#(Global, GlobalDef), Finding) {
  let name = InModule(m.name, c.name)
  case c.annotation {
    None -> Ok(#(name, GConst(None)))
    Some(annotation) -> {
      use t <- result.try(declared(env.type_names, m, annotation))
      case has_type_variable(t) {
        False -> Ok(#(name, GConst(Some(t))))
        True ->
          Error(finding(
            m,
            AnnotationNeeded,
            c.location,
            "the type of constant "
              <> c.name
              <> " has a type variable; write the type its value has",
          ))
      }
    }
  }
}

type Context {
  Context(env: Environment, m: ModuleInfo, scope: Set(String))
}

fn at(cx: Context, span: g.Span) -> ir.At {
  spec_source.at(cx.m, span)
}

fn node(cx: Context, span: g.Span, n: ir.Node) -> ir.Expr {
  Expr(at(cx, span), n)
}

fn bind(cx: Context, names: List(String)) -> Context {
  Context(..cx, scope: list.fold(names, cx.scope, set.insert))
}

fn function(
  env: Environment,
  m: ModuleInfo,
  f: g.Function,
) -> Result(ir.Function, Finding) {
  let name = InModule(m.name, f.name)
  let assert Ok(GFn(ps, r)) = dict.get(env.globals, name)
  let params =
    list.map2(f.parameters, ps, fn(p, t) {
      ir.FnParam(p.label, param_name(p.name), t)
    })
  let cx = Context(env, m, set.from_list(list.map(params, fn(p) { p.name })))
  use body <- result.map(body(cx, f.location, f.body))
  ir.Function(name, params, r, body, at(cx, f.location))
}

fn constant(
  env: Environment,
  m: ModuleInfo,
  c: g.Constant,
) -> Result(ir.Constant, Finding) {
  let name = InModule(m.name, c.name)
  let assert Ok(GConst(annotation)) = dict.get(env.globals, name)
  let cx = Context(env, m, set.new())
  use value <- result.map(expr(cx, c.value))
  ir.Constant(name, annotation, value, at(cx, c.location))
}

fn body(
  cx: Context,
  span: g.Span,
  stmts: List(g.Statement),
) -> Result(ir.Expr, Finding) {
  case stmts {
    [] -> Error(finding(cx.m, Todo, span, "an empty body is a todo"))
    [g.Expression(g.Block(..))]
    | [_, _, ..]
    | [g.Assignment(..)]
    | [g.Use(..)]
    | [g.Assert(..)] ->
      block(cx, span, stmts)
      |> result.map(fn(s) { node(cx, span, ir.Block(s)) })
    [g.Expression(e)] -> expr(cx, e)
  }
}

fn exprs(
  cx: Context,
  es: List(g.Expression),
) -> Result(List(ir.Expr), Finding) {
  list.try_map(es, expr(cx, _))
}

fn expr(cx: Context, e: g.Expression) -> Result(ir.Expr, Finding) {
  let restrict = fn(k, span, message) { Error(finding(cx.m, k, span, message)) }
  let made = fn(span, n) { Ok(node(cx, span, n)) }
  case e {
    g.Int(span, text) -> made(span, ir.IntLit(text))
    g.String(span, text) -> made(span, ir.StrLit("\"" <> text <> "\""))
    g.Float(span, _) -> restrict(Float, span, float_message)
    g.Panic(span, _) ->
      restrict(Panic, span, "panic: a spec names its failures as rejections")
    g.Todo(span, _) -> restrict(Todo, span, "todo: finish the expression")
    g.Echo(span, _, _) ->
      restrict(Echo, span, "echo: debugging output is not part of a spec")
    g.BitString(span, _) -> restrict(BitArray, span, bit_array_message)
    g.FnCapture(span, label, f, before, after) ->
      capture(cx, span, label, f, before, after)
    g.Variable(span, name) ->
      case set.contains(cx.scope, name) {
        True -> made(span, ir.Local(name))
        False -> {
          use #(global, gl) <- result.map(value_global(cx, span, None, name))
          global_value(cx, span, global, gl)
        }
      }
    g.NegateInt(span, x) -> {
      use x <- result.map(expr(cx, x))
      node(cx, span, ir.Un(ir.Negate, x))
    }
    g.NegateBool(span, x) -> {
      use x <- result.map(expr(cx, x))
      node(cx, span, ir.Un(ir.Not, x))
    }
    g.Block(span, stmts) ->
      block(cx, span, stmts)
      |> result.map(fn(s) { node(cx, span, ir.Block(s)) })
    g.Tuple(span, items) ->
      exprs(cx, items) |> result.map(fn(xs) { node(cx, span, ir.TupleOf(xs)) })
    g.List(span, _, Some(_)) ->
      restrict(ListSpread, span, "list spread: a spec builds lists as literals")
    g.List(span, items, None) ->
      exprs(cx, items) |> result.map(fn(xs) { node(cx, span, ir.ListOf(xs)) })
    g.Fn(span, params, ret, stmts) -> lambda(cx, span, params, ret, stmts)
    g.RecordUpdate(span, module, ctor, record, fields) ->
      update(cx, span, module, ctor, record, fields)
    g.FieldAccess(span, container, label) ->
      case module_alias(cx, container) {
        Some(alias) -> {
          use #(global, gl) <- result.map(value_global(
            cx,
            span,
            Some(alias),
            label,
          ))
          global_value(cx, span, global, gl)
        }
        None -> {
          use x <- result.map(expr(cx, container))
          node(cx, span, ir.Field(x, label))
        }
      }
    g.TupleIndex(span, tuple, k) -> {
      use x <- result.map(expr(cx, tuple))
      node(cx, span, ir.Index(x, k))
    }
    g.Call(span, f, args) -> {
      use c <- result.try(callee(cx, f))
      apply(cx, span, c, args, False)
    }
    g.Case(span, subjects, clauses) -> case_(cx, span, subjects, clauses)
    g.BinaryOperator(span, g.Pipe, l, r) -> pipe(cx, span, l, r)
    g.BinaryOperator(span, op, l, r) -> binary(cx, span, op, l, r)
  }
}

fn binary(
  cx: Context,
  span: g.Span,
  op: g.BinaryOperator,
  l: g.Expression,
  r: g.Expression,
) -> Result(ir.Expr, Finding) {
  let both = fn(symbol) {
    use l <- result.try(expr(cx, l))
    use r <- result.map(expr(cx, r))
    node(cx, span, ir.Bin(symbol, l, r))
  }
  case op {
    g.And -> both(ir.And)
    g.Or -> both(ir.Or)
    g.LtInt -> both(ir.Lt)
    g.LtEqInt -> both(ir.LtEq)
    g.GtInt -> both(ir.Gt)
    g.GtEqInt -> both(ir.GtEq)
    g.AddInt -> both(ir.Add)
    g.SubInt -> both(ir.Sub)
    g.MultInt -> both(ir.Mul)
    g.DivInt -> both(ir.Div)
    g.RemainderInt -> both(ir.Rem)
    g.Concatenate -> both(ir.Concat)
    g.Eq -> both(ir.Eq)
    g.NotEq -> both(ir.NotEq)
    g.Pipe -> pipe(cx, span, l, r)
    g.LtFloat
    | g.LtEqFloat
    | g.GtFloat
    | g.GtEqFloat
    | g.AddFloat
    | g.SubFloat
    | g.MultFloat
    | g.DivFloat -> Error(finding(cx.m, Float, span, float_message))
  }
}

fn module_alias(cx: Context, e: g.Expression) -> Option(String) {
  case e {
    g.Variable(_, a) ->
      case set.contains(cx.scope, a), alias_module(cx.m, a) {
        False, Ok(_) -> Some(a)
        _, _ -> None
      }
    _ -> None
  }
}

fn value_global(
  cx: Context,
  span: g.Span,
  module: Option(String),
  name: String,
) -> Result(#(Global, GlobalDef), Finding) {
  let env = cx.env
  let m = cx.m
  use global <- result.try(
    reference(m, span, module, name, m.imports.values, dict.has_key(
      env.globals,
      _,
    )),
  )
  let builtin = list.contains(dsl_source.builtins, names.text(global))
  let in_dsl = list.any(env.dsl_modules, names.in_module(global, _))
  case dict.get(env.globals, global) {
    Ok(GFn(..)) | Ok(GConst(..)) if in_dsl && !builtin ->
      Error(finding(
        m,
        ForeignFunction,
        span,
        names.text(global)
          <> " is not a built-in: a spec calls its own functions and tazuna's built-ins",
      ))
    Ok(gl) -> Ok(#(global, gl))
    Error(_) ->
      case list.any(dict.keys(env.mods), names.in_module(global, _)) {
        True -> Error(disagrees(m, span))
        False ->
          Error(finding(
            m,
            ForeignFunction,
            span,
            names.text(global)
              <> " is outside the spec: use tazuna/bag, tazuna/table, tazuna/string, tazuna/date, tazuna/duration or tazuna/instant, or write the function in src/",
          ))
      }
  }
}

fn global_value(
  cx: Context,
  span: g.Span,
  global: Global,
  gl: GlobalDef,
) -> ir.Expr {
  case gl {
    GFn(..) | GConst(..) -> node(cx, span, ir.Ref(global))
    GCtor(type_, variant) -> node(cx, span, ir.Ctor(type_, variant, []))
  }
}

fn capture(
  cx: Context,
  span: g.Span,
  label: Option(String),
  f: g.Expression,
  before: List(g.Field(g.Expression)),
  after: List(g.Field(g.Expression)),
) -> Result(ir.Expr, Finding) {
  use c <- result.try(callee(cx, f))
  let function = case c {
    CCtor(type_, variant, cspan) -> node(cx, cspan, ir.Ctor(type_, variant, []))
    CFn(x) -> x
  }
  use before <- result.try(args(cx, before))
  use after <- result.map(args(cx, after))
  node(cx, span, ir.Capture(label, function, before, after))
}

fn update(
  cx: Context,
  span: g.Span,
  module: Option(String),
  ctor: String,
  record: g.Expression,
  fields: List(g.RecordUpdateField(g.Expression)),
) -> Result(ir.Expr, Finding) {
  use #(_, gl) <- result.try(value_global(cx, span, module, ctor))
  case gl {
    GCtor(type_, variant) ->
      case dict.get(cx.env.types, type_) {
        Ok([_, _, ..]) ->
          Error(finding(
            cx.m,
            MultiVariantUpdate,
            span,
            "record update on "
              <> names.bare(type_)
              <> ", which has several variants: build the variant with its constructor",
          ))
        _ -> {
          use r <- result.try(expr(cx, record))
          use args <- result.map(
            list.try_map(fields, fn(f) {
              case f.item {
                Some(v) -> expr(cx, v) |> result.map(ir.Labelled(f.label, _))
                None -> Ok(ir.Shorthand(at(cx, span), f.label))
              }
            }),
          )
          node(cx, span, ir.Update(type_, variant, r, args))
        }
      }
    _ -> Error(disagrees(cx.m, span))
  }
}

fn lambda(
  cx: Context,
  span: g.Span,
  params: List(g.FnParameter),
  ret: Option(g.Type),
  stmts: List(g.Statement),
) -> Result(ir.Expr, Finding) {
  use ps <- result.try(
    list.try_map(params, fn(p) {
      option_annotation(cx, p.type_)
      |> result.map(ir.Param(param_name(p.name), _))
    }),
  )
  use b <- result.try(body(
    bind(cx, list.map(ps, fn(p) { p.name })),
    span,
    stmts,
  ))
  use ret <- result.map(option_annotation(cx, ret))
  node(cx, span, ir.Lam(ps, ret, b))
}

fn option_annotation(
  cx: Context,
  t: Option(g.Type),
) -> Result(Option(Annotation), Finding) {
  case t {
    Some(a) -> annotation(cx, a) |> result.map(Some)
    None -> Ok(None)
  }
}

/// A source annotation, which may hold holes and type variables of its own.
fn annotation(cx: Context, t: g.Type) -> Result(Annotation, Finding) {
  case t {
    g.HoleType(_, name) -> Ok(ir.AHole("_" <> name))
    g.VariableType(_, n) -> Ok(ir.AVar(n))
    g.TupleType(_, items) ->
      list.try_map(items, annotation(cx, _)) |> result.map(ir.ATuple)
    g.FunctionType(_, ps, r) -> {
      use ps <- result.try(list.try_map(ps, annotation(cx, _)))
      use r <- result.map(annotation(cx, r))
      ir.AFun(ps, r)
    }
    g.NamedType(span, name, module, args) -> {
      use global <- result.try(type_global(
        cx.env.type_names,
        cx.m,
        span,
        module,
        name,
      ))
      use args <- result.map(list.try_map(args, annotation(cx, _)))
      ir.ACon(global, args)
    }
  }
}

type Callee {
  CFn(function: ir.Expr)
  CCtor(type_: Global, variant: String, span: g.Span)
}

fn callee(cx: Context, f: g.Expression) -> Result(Callee, Finding) {
  let named = case f {
    g.Variable(span, name) ->
      case set.contains(cx.scope, name) {
        True -> None
        False -> Some(#(span, None, name))
      }
    g.FieldAccess(span, container, label) ->
      module_alias(cx, container)
      |> option.map(fn(a) { #(span, Some(a), label) })
    _ -> None
  }
  case named {
    Some(#(span, module, name)) -> {
      use #(global, gl) <- result.map(value_global(cx, span, module, name))
      case gl {
        GCtor(type_, variant) -> CCtor(type_, variant, span)
        GFn(..) | GConst(..) -> CFn(global_value(cx, span, global, gl))
      }
    }
    None -> expr(cx, f) |> result.map(CFn)
  }
}

fn args(
  cx: Context,
  args: List(g.Field(g.Expression)),
) -> Result(List(ir.Arg), Finding) {
  list.try_map(args, fn(a) {
    case a {
      g.UnlabelledField(v) -> expr(cx, v) |> result.map(ir.Positional)
      g.LabelledField(l, _, v) -> expr(cx, v) |> result.map(ir.Labelled(l, _))
      g.ShorthandField(l, lspan) -> Ok(ir.Shorthand(at(cx, lspan), l))
    }
  })
}

/// A call written `f(..)`; `through` when a pipe or `use` supplies an
/// argument, which a constructor does not take.
fn apply(
  cx: Context,
  span: g.Span,
  c: Callee,
  written: List(g.Field(g.Expression)),
  through: Bool,
) -> Result(ir.Expr, Finding) {
  case c {
    CCtor(_, variant, cspan) if through ->
      Error(finding(
        cx.m,
        ConstructorValue,
        cspan,
        variant
          <> " called through a pipe or use: write "
          <> variant
          <> "(..) with every argument",
      ))
    CCtor(type_, variant, _) -> {
      use xs <- result.map(args(cx, written))
      node(cx, span, ir.Ctor(type_, variant, xs))
    }
    CFn(f) -> {
      use xs <- result.map(args(cx, written))
      node(cx, span, ir.Call(f, xs))
    }
  }
}

fn pipe(
  cx: Context,
  span: g.Span,
  l: g.Expression,
  r: g.Expression,
) -> Result(ir.Expr, Finding) {
  use left <- result.try(expr(cx, l))
  use right <- result.map(case r {
    g.Call(cspan, f, written) -> {
      use c <- result.try(callee(cx, f))
      apply(cx, cspan, c, written, True)
    }
    _ -> expr(cx, r)
  })
  node(cx, span, ir.Pipe(left, right))
}

fn block(
  cx: Context,
  span: g.Span,
  stmts: List(g.Statement),
) -> Result(List(ir.Stmt), Finding) {
  let prepend = fn(r: Result(List(ir.Stmt), Finding), s: ir.Stmt) {
    result.map(r, fn(rest) { [s, ..rest] })
  }
  case stmts {
    [] -> Error(disagrees(cx.m, span))
    [g.Expression(e)] -> expr(cx, e) |> result.map(fn(x) { [ir.Do(x)] })
    [g.Expression(e), ..rest] -> {
      use x <- result.try(expr(cx, e))
      prepend(block(cx, span, rest), ir.Do(x))
    }
    [g.Assert(s, ..), ..] ->
      Error(finding(
        cx.m,
        Assert,
        s,
        "assert: state the property as an invariant or ensures",
      ))
    [g.Assignment(s, g.LetAssert(_), ..), ..] ->
      Error(finding(
        cx.m,
        LetAssert,
        s,
        "let assert: a spec names its failures; use case and a rejection",
      ))
    [g.Assignment(s, g.Let, p, ann, value), ..rest] -> {
      use ann <- result.try(option_annotation(cx, ann))
      use v <- result.try(expr(cx, value))
      use #(pat, bound) <- result.try(pattern(cx, p))
      let stmt = ir.Let(at(cx, s), pat, ann, v)
      case rest {
        [] -> Ok([stmt])
        _ -> prepend(block(bind(cx, bound), span, rest), stmt)
      }
    }
    [g.Use(s, patterns, function), ..rest] -> {
      let #(f, written) = case function {
        g.Call(_, f, written) -> #(f, Some(written))
        f -> #(f, None)
      }
      use c <- result.try(callee(cx, f))
      use call <- result.try(apply(
        cx,
        function.location,
        c,
        option.unwrap(written, []),
        True,
      ))
      use #(pats, bound) <- result.try(
        list.try_fold(patterns, #([], []), fn(acc, up) {
          use ann <- result.try(option_annotation(cx, up.annotation))
          use #(pat, bs) <- result.map(pattern(cx, up.pattern))
          #(list.append(acc.0, [#(pat, ann)]), list.append(acc.1, bs))
        }),
      )
      use rest <- result.map(block(bind(cx, bound), s, rest))
      let shown = case written, call.node {
        None, ir.Call(fx, _) -> fx
        _, _ -> call
      }
      [ir.Use(at(cx, s), pats, shown), ..rest]
    }
  }
}

fn case_(
  cx: Context,
  span: g.Span,
  subjects: List(g.Expression),
  clauses: List(g.Clause),
) -> Result(ir.Expr, Finding) {
  use subjects <- result.try(exprs(cx, subjects))
  use clauses <- result.map(
    list.try_map(clauses, fn(c) {
      use alts <- result.try(
        list.try_map(c.patterns, list.try_map(_, pattern(cx, _))),
      )
      let inner = case alts {
        [first, ..] -> bind(cx, list.flat_map(first, fn(p) { p.1 }))
        [] -> cx
      }
      use guard <- result.try(case c.guard {
        Some(gd) -> expr(inner, gd) |> result.map(Some)
        None -> Ok(None)
      })
      use b <- result.map(expr(inner, c.body))
      ir.Clause(list.map(alts, list.map(_, fn(p) { p.0 })), guard, b)
    }),
  )
  node(cx, span, ir.Case(subjects, clauses))
}

/// The pattern, and the names it binds.
fn pattern(
  cx: Context,
  p: g.Pattern,
) -> Result(#(ir.Pat, List(String)), Finding) {
  let pat = fn(span: g.Span, n) { Pat(at(cx, span), n) }
  let restrict = fn(k, span, message) { Error(finding(cx.m, k, span, message)) }
  case p {
    g.PatternInt(span, text) -> Ok(#(pat(span, ir.PInt(text)), []))
    g.PatternString(span, text) ->
      Ok(#(pat(span, ir.PStr("\"" <> text <> "\"")), []))
    g.PatternFloat(span, _) -> restrict(Float, span, float_message)
    g.PatternDiscard(span, name) ->
      Ok(#(pat(span, ir.PDiscard("_" <> name)), []))
    g.PatternVariable(span, name) -> Ok(#(pat(span, ir.PVar(name)), [name]))
    g.PatternList(span, ..) ->
      restrict(
        ListPattern,
        span,
        "list pattern: read the list as a bag, bag.from_list(items), with tazuna/bag's functions",
      )
    g.PatternConcatenate(span, ..) ->
      restrict(
        StringPrefixPattern,
        span,
        "string prefix pattern is outside the spec subset: compare whole strings with ==, or keep the parts in fields of their own",
      )
    g.PatternBitString(span, ..) -> restrict(BitArray, span, bit_array_message)
    g.PatternAssignment(span, inner, name) -> {
      use #(q, bs) <- result.map(pattern(cx, inner))
      #(pat(span, ir.PAs(q, name)), list.append(bs, [name]))
    }
    g.PatternTuple(span, items) -> {
      use qs <- result.map(list.try_map(items, pattern(cx, _)))
      #(
        pat(span, ir.PTuple(list.map(qs, fn(q) { q.0 }))),
        list.flat_map(qs, fn(q) { q.1 }),
      )
    }
    g.PatternVariant(span, module, ctor, args, spread) -> {
      use #(_, gl) <- result.try(value_global(cx, span, module, ctor))
      case gl {
        GCtor(type_, variant) -> {
          use qs <- result.map(
            list.try_map(args, fn(a) {
              case a {
                g.UnlabelledField(q) ->
                  pattern(cx, q)
                  |> result.map(fn(r) { #(ir.PPositional(r.0), r.1) })
                g.LabelledField(l, _, q) ->
                  pattern(cx, q)
                  |> result.map(fn(r) { #(ir.PLabelled(l, r.0), r.1) })
                g.ShorthandField(l, lspan) ->
                  Ok(#(ir.PShorthand(at(cx, lspan), l), [l]))
              }
            }),
          )
          #(
            pat(
              span,
              ir.PCtor(type_, variant, list.map(qs, fn(q) { q.0 }), spread),
            ),
            list.flat_map(qs, fn(q) { q.1 }),
          )
        }
        _ -> Error(disagrees(cx.m, span))
      }
    }
  }
}
