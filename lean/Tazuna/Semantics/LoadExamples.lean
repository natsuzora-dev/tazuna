import Lean.Data.Json.Elab
import Tazuna.Semantics.Load

/-! Each fixture's types are chosen so that a wrong desugaring or placement would be ill-typed. -/

namespace Tazuna.Ir.LoadExamples

open Lean (Json)

def I : Json := json% {"con": "Int", "args": []}
def S : Json := json% {"con": "String", "args": []}
def B : Json := json% {"con": "Bool", "args": []}
def named (n : String) : Json := json% {"con": $(n), "args": []}
def fnT (ps : List Json) (r : Json) : Json := json% {"fn": $(Json.arr ps.toArray), "ret": $(r)}
def tupT (ts : List Json) : Json := json% {"tuple": $(Json.arr ts.toArray)}
def varT (n : String) : Json := json% {"var": $(n)}
def pos (l c : Nat) : Json := json% [$(l), $(c)]
def arr (xs : List Json) : Json := .arr xs.toArray

def node (op : String) (l c : Nat) (fields : List (String × Json)) : Json :=
  Json.mkObj ([("op", Json.str op), ("at", pos l c)] ++ fields)
def int (l c : Nat) (text : String) : Json := node "int" l c [("text", text)]
def str (l c : Nat) (text : String) : Json := node "str" l c [("text", text)]
def var (l c : Nat) (n : String) : Json := node "var" l c [("name", n)]
def ref (l c : Nat) (n : String) : Json := node "ref" l c [("name", n)]
def arg (v : Json) : Json := Json.mkObj [("value", v)]
def larg (label : String) (v : Json) : Json := Json.mkObj [("label", label), ("value", v)]
def short (label : String) (l c : Nat) : Json := Json.mkObj [("label", label), ("at", pos l c)]
def call (l c : Nat) (f : Json) (args : List Json) : Json := node "call" l c [("fn", f), ("args", arr args)]
def pipe (l c : Nat) (a f : Json) : Json := node "pipe" l c [("left", a), ("right", f)]
def bin (l c : Nat) (op : String) (a b : Json) : Json :=
  node "bin" l c [("operator", op), ("left", a), ("right", b)]
def ctor (l c : Nat) (type variant : String) (args : List Json) : Json :=
  node "ctor" l c [("type", type), ("variant", variant), ("args", arr args)]
def update (l c : Nat) (type variant : String) (record : Json) (fields : List Json) : Json :=
  node "update" l c [("type", type), ("variant", variant), ("record", record), ("fields", arr fields)]
def field (l c : Nat) (record : Json) (label : String) : Json :=
  node "field" l c [("record", record), ("label", label)]
def tuple (l c : Nat) (items : List Json) : Json := node "tuple" l c [("items", arr items)]
def block (l c : Nat) (stmts : List Json) : Json := node "block" l c [("stmts", arr stmts)]
def sLet (l c : Nat) (p v : Json) : Json := Json.mkObj [("stmt", "let"), ("at", pos l c), ("pattern", p), ("value", v)]
def sUse (l c : Nat) (ps : List Json) (f : Json) (annotations : List (Option Json) := []) : Json :=
  let pats := ps.zipIdx.map fun (p, k) =>
    Json.mkObj ([("pattern", p)] ++ ((annotations[k]?.join).map ("annotation", ·)).toList)
  Json.mkObj [("stmt", "use"), ("at", pos l c), ("patterns", arr pats), ("call", f)]
def sExpr (v : Json) : Json := Json.mkObj [("stmt", "expr"), ("value", v)]
def case (l c : Nat) (subjects clauses : List Json) : Json :=
  node "case" l c [("subjects", arr subjects), ("clauses", arr clauses)]
def clause (alts : List (List Json)) (body : Json) (guard : Option Json := none) : Json :=
  Json.mkObj ([("alternatives", arr (alts.map arr)), ("body", body)] ++ (guard.map ("guard", ·)).toList)

def pat (p : String) (l c : Nat) (fields : List (String × Json)) : Json :=
  Json.mkObj ([("p", Json.str p), ("at", pos l c)] ++ fields)
def pVar (l c : Nat) (n : String) : Json := pat "var" l c [("name", n)]
def pDiscard (l c : Nat) : Json := pat "discard" l c [("name", "_")]
def pTuple (l c : Nat) (items : List Json) : Json := pat "tuple" l c [("items", arr items)]
def pCtor (l c : Nat) (type variant : String) (args : List Json) (spread := false) : Json :=
  pat "ctor" l c [("type", type), ("variant", variant), ("args", arr args), ("spread", spread)]
def pArg (p : Json) : Json := Json.mkObj [("pattern", p)]
def pLabel (label : String) (p : Json) : Json := Json.mkObj [("label", label), ("pattern", p)]

def param (label : Option String) (n : String) (ty : Json) : Json :=
  Json.mkObj ((label.map fun l => ("label", Json.str l)).toList ++ [("name", Json.str n), ("ty", ty)])
def function (name : String) (params : List Json) (ret body : Json) (l : Nat := 1) : Json :=
  Json.mkObj [("name", name), ("params", arr params), ("ret", ret), ("body", body), ("at", pos l 1)]
def constant (name : String) (annotation : Option Json) (value : Json) (l : Nat := 1) : Json :=
  Json.mkObj ([("name", Json.str name), ("value", value), ("at", pos l 1)] ++ (annotation.map fun a => ("annotation", a)).toList)
def typeDecl (name : String) (variants : List (String × List (Option String × Json))) (l : Nat := 1) : Json :=
  Json.mkObj [("name", name), ("params", arr []), ("at", pos l 1), ("variants", arr (variants.map fun (v, fs) =>
    Json.mkObj [("name", v), ("fields", arr (fs.map fun (lab, t) =>
      Json.mkObj ((lab.map fun l => ("label", Json.str l)).toList ++ [("ty", t)])))]))]

def alias (name : String) (params : List String) (ty : Json) (l : Nat := 1) : Json :=
  Json.mkObj [("name", name), ("params", arr (params.map Json.str)), ("ty", ty), ("at", pos l 1)]

def program (types functions constants : List Json) (root : String := "m.main") (aliases : List Json := []) : Json :=
  Json.mkObj [("tazuna", Json.str Tazuna.version), ("root", root), ("sources", arr [json% {"module": "m", "path": "src/m.gleam"}]),
    ("types", arr types), ("aliases", arr aliases), ("functions", arr functions), ("constants", arr constants)]

def box : Json := typeDecl "m.Box" [("Box", [(some "left", I), (some "right", S)])]
def boxT : Json := named "m.Box"

def shape : Json := typeDecl "m.Shape"
  [("Circle", [(some "r", I), (some "name", S)]), ("Square", [(some "r", I), (some "name", S), (some "side", I)])]
def shapeT : Json := named "m.Shape"

/-- `pub fn sub(from a: Int, label b: String) -> Int { a }`: the two parameters have different types, so a call that
places an argument wrongly does not type-check. -/
def sub : Json := function "m.sub" [param "from" "a" I, param "label" "b" S] I (var 1 40 "a")
def subT : Json := fnT [I, S] I
def subRef (l c : Nat) : Json := ref l c "m.sub"

def twice : Json := function "m.twice" [param "f" "f" (fnT [I] I), param "n" "n" I] I
  (call 2 3 (var 2 3 "f") [arg (call 2 5 (var 2 5 "f") [arg (var 2 7 "n")])]) 2

def id : Json := function "m.id" [param none "x" (varT "a")] (varT "a") (var 3 20 "x") 3

def wellTypedFns : List Json := [sub, twice, id,
  function "m.t1" [] I (pipe 10 3 (int 10 3 "10") (call 10 9 (subRef 10 9) [larg "label" (str 10 20 "\"x\"")])) 10,
  function "m.t2" [] I (pipe 11 3 (str 11 3 "\"x\"") (call 11 10 (subRef 11 10) [larg "from" (int 11 20 "10")])) 11,
  function "m.t3" [] I (call 12 3 (subRef 12 3) [larg "label" (str 12 15 "\"x\""), larg "from" (int 12 25 "1")]) 12,
  function "m.t4" [param none "label" S] I (call 13 3 (subRef 13 3) [short "label" 13 7, larg "from" (int 13 20 "1")]) 13,
  function "m.t5" [] I (block 14 3 [
    sUse 14 3 [pVar 14 7 "y"] (call 14 12 (ref 14 12 "m.twice") [larg "n" (int 14 20 "1")]),
    sExpr (bin 15 3 "+" (var 15 3 "y") (int 15 7 "3"))]) 14,
  function "m.t7" [param none "s" shapeT] I (case 16 3 [var 16 8 "s"] [
    clause [[pCtor 17 5 "m.Shape" "Circle" [pLabel "name" (pDiscard 17 18), pLabel "r" (pVar 17 24 "x")]],
            [pCtor 17 30 "m.Shape" "Square" [pLabel "r" (pVar 17 40 "x")] true]]
      (var 17 60 "x") (some (bin 17 50 ">" (var 17 50 "x") (int 17 54 "0"))),
    clause [[pCtor 18 5 "m.Shape" "Circle" [Json.mkObj [("label", "r"), ("at", pos 18 12)]] true]] (var 18 20 "r"),
    clause [[pCtor 19 5 "m.Shape" "Square" [Json.mkObj [("label", "side"), ("at", pos 19 12)]] true]]
      (var 19 20 "side")]) 16,
  function "m.t8" [param none "b" boxT] boxT
    (update 20 3 "m.Box" "Box" (var 20 9 "b") [larg "right" (str 20 19 "\"y\"")]) 20,
  function "m.t9" [param none "s" shapeT] I (block 21 3 [
    sLet 21 3 (pTuple 21 7 [pVar 21 9 "a", pVar 21 12 "t"])
      (tuple 21 17 [int 21 19 "1", str 21 22 "\"t\""]),
    sLet 22 3 (pVar 22 7 "n") (field 22 11 (var 22 11 "s") "r"),
    sExpr (call 23 3 (ref 23 3 "m.id")
      [arg (bin 23 6 "+" (var 23 6 "a") (var 23 10 "n"))])]) 21,
  function "m.big" [] I (int 24 3 "1_000_000_000_000_000_000_000") 24]

def table : Json := constant "m.table" (some (tupT [subT, I])) (tuple 30 15 [subRef 30 17, int 30 22 "0"]) 30

def wellTyped : Json := program [box, shape]
  (wellTypedFns ++ [function "m.main" [] S (str 25 3 "\"a\\u{1F600}\\n\\\"\"") 25]) [table]

def loaded (rootTy : Ty) (j : Json) (hroot : rootTy.within prelude.length = true := by decide) :
    Except (List Elab.LoadError) (Program rootTy) := do
  let w ← match Trace.Wire.parse j.compress with
    | .ok w => pure w
    | .error e => throw [⟨none, none, e, .converterBug⟩]
  Load.loadRoot rootTy (← Load.one (Load.read w)) hroot

-- Message text: an error without a file prints `?`.
set_option linter.tazuna.silentDefault false in
def verdict (rootTy : Ty) (j : Json) (hroot : rootTy.within prelude.length = true := by decide) : String :=
  match loaded rootTy j hroot with
  | .ok _ => "accepted"
  | .error es => "\n".intercalate <| es.map fun e =>
    let place := match e.pos with | some p => s!"{e.file.getD "?"}:{p.line}:{p.col}: " | none => ""
    place ++ e.message

def rootStr : Ty := .fn [] .str

def evalMain (ret : Ty) (retJ body : Json) (hret : ret.within prelude.length = true := by decide) : Option ret.den :=
  match loaded (.fn [] ret) (program [box, shape] (wellTypedFns ++ [function "m.main" [] retJ body 40]) [table])
    (by simpa using hret) with
  | .ok p => some (p.eval ())
  | .error _ => none

#guard verdict rootStr wellTyped == "accepted"

def evalInt (body : Json) : Option Int := evalMain .int I body
def evalStr (body : Json) : Option String := (evalMain .str S body).map Subtype.val
def evalBool (body : Json) : Option Bool := (evalMain .bool B body).map Ty.toBool

def callFn (name : String) (args : List Json) : Json := call 40 3 (ref 40 3 name) args
def circle (r : Json) : Json := ctor 40 10 "m.Shape" "Circle" [larg "r" r, larg "name" (str 40 20 "\"c\"")]
def square (side : Json) : Json :=
  ctor 40 10 "m.Shape" "Square" [larg "r" (int 40 12 "0"), larg "name" (str 40 20 "\"s\""), larg "side" side]
def neg (n : Json) : Json := node "un" 40 9 [("operator", "-"), ("arg", n)]

#guard evalInt (callFn "m.t1" []) == some 10
#guard evalInt (callFn "m.t5" []) == some 7
#guard evalInt (callFn "m.t7" [arg (circle (int 40 12 "5"))]) == some 5
#guard evalInt (callFn "m.t7" [arg (circle (neg (int 40 12 "2")))]) == some (-2)
#guard evalInt (callFn "m.t7" [arg (square (int 40 12 "9"))]) == some 9
#guard evalInt (callFn "m.t9" [arg (square (int 40 12 "9"))]) == some 1
#guard evalInt (callFn "m.t9" [arg (circle (int 40 12 "4"))]) == some 5
#guard evalStr (field 40 3 (call 40 3 (ref 40 3 "m.t8")
    [arg (ctor 40 10 "m.Box" "Box" [larg "left" (int 40 12 "1"), larg "right" (str 40 20 "\"x\"")])]) "right")
  == some "y"
#guard evalInt (bin 40 3 "/" (neg (int 40 4 "7")) (int 40 8 "2")) == some (-3)
#guard evalInt (bin 40 3 "%" (neg (int 40 4 "7")) (int 40 8 "2")) == some (-1)
#guard evalInt (bin 40 3 "%" (int 40 4 "7") (int 40 8 "0")) == some 0
#guard evalBool (bin 40 3 "==" (circle (int 40 12 "4")) (circle (int 40 12 "4")))
  == some true
#guard evalBool (bin 40 3 "==" (circle (int 40 12 "4")) (square (int 40 12 "4")))
  == some false
#guard evalInt (field 40 3 (call 40 3 (ctor 40 3 "m.Box" "Box" [])
    [arg (int 40 8 "7"), arg (str 40 11 "\"a\"")]) "left") == some 7
def capture (l c : Nat) (f : Json) (before after : List Json) (label : Option String := none) : Json :=
  node "capture" l c ([("fn", f), ("before", arr before), ("after", arr after)] ++
    (label.map fun x => ("label", Json.str x)).toList)
#guard evalInt (call 40 3 (capture 40 3 (subRef 40 3) [] [arg (str 40 10 "\"x\"")]) [arg (int 40 20 "5")])
  == some 5
#guard evalInt (call 40 3 (capture 40 3 (subRef 40 3) [larg "label" (str 40 13 "\"x\"")] [] (label := "from"))
    [arg (int 40 30 "6")]) == some 6
#guard evalStr (field 40 3 (call 40 3 (capture 40 3 (ctor 40 3 "m.Box" "Box" [])
    [] [larg "right" (str 40 20 "\"b\"")] (label := "left")) [arg (int 40 30 "1")]) "right") == some "b"


def withMain (ret body : Json) (fns : List Json := []) (consts : List Json := []) (aliases : List Json := []) : Json :=
  program [box, shape] ([sub, twice, id] ++ fns ++ [function "m.main" [] ret body 40]) consts (aliases := aliases)

-- A case no unguarded clause covers is refused: a guard does not count, as in Gleam.
#guard verdict (.fn [] .int) (withMain I (case 40 3 [circle (int 40 12 "1")] [
    clause [[pCtor 41 5 "m.Shape" "Circle" [] true]] (int 41 20 "1"),
    clause [[pCtor 42 5 "m.Shape" "Square" [] true]] (int 42 20 "2") (some (bin 42 30 ">" (int 42 30 "1") (int 42 34 "0")))]))
  == "src/m.gleam:40:3: m.main: case is not exhaustive"
#guard (match loaded rootStr (withMain S (str 40 3 "\"a\\u{1F600}\\n\\\"\"")) with
  | .ok p => @BEq.beq String _ (p.eval ()).1 ("a" ++ String.singleton (Char.ofNat 0x1F600) ++ "\n\"")
  | .error _ => false)
#guard (match loaded (.fn [] .int) (withMain I (int 40 3 "1_000_000_000_000_000_000_000")) with
  | .ok p => @BEq.beq Int _ (p.eval ()) 1000000000000000000000
  | .error _ => false)
#guard (match loaded (.fn [] .int) (withMain I (int 40 3 "0x_DEAD_beef")) with
  | .ok p => @BEq.beq Int _ (p.eval ()) 0xDEADBEEF
  | .error _ => false)

#guard verdict (.fn [] .int) (withMain I (case 40 3 [ctor 40 8 "m.Box" "Box" [arg (int 40 12 "1"), arg (str 40 15 "\"s\"")]]
    [clause [[pCtor 41 5 "m.Box" "Box" [pLabel "right" (pVar 41 16 "l"), pLabel "left" (pVar 41 25 "r")]]]
      (var 41 35 "l")]))
  == "src/m.gleam:40:3: m.main: expected Int, found String"

#guard verdict (.fn [] .int) (withMain I (block 40 3 [
    sLet 40 3 (pVar 40 7 "b") (ctor 40 11 "m.Box" "Box" [arg (int 40 15 "1"), arg (str 40 18 "\"s\"")]),
    sExpr (field 41 3 (update 41 3 "m.Box" "Box" (var 41 9 "b") [larg "left" (str 41 18 "\"y\"")]) "left")]))
  == "src/m.gleam:41:18: m.main: expected Int, found String"

#guard verdict (.fn [] .int) (withMain I (field 40 3 (update 40 3 "m.Box" "Box"
    (ctor 40 9 "m.Box" "Box" [arg (int 40 13 "1"), arg (str 40 16 "\"s\"")]) [larg "middle" (int 40 25 "2")]) "left"))
  == "src/m.gleam:40:3: m.main: Box has no field labelled middle"

#guard verdict (.fn [] .int) (withMain I (pipe 40 3 (int 40 3 "10")
    (call 40 9 (subRef 40 9) [larg "from" (int 40 20 "1")])))
  == "src/m.gleam:40:9: m.main: expected String, found Int"

#guard verdict (.fn [] .int) (withMain I (call 40 3 (subRef 40 3) [arg (int 40 12 "1"), arg (str 40 7 "\"s\"")]))
  == "src/m.gleam:40:7: m.main: m.sub: positional arguments are out of source order"

#guard verdict (.fn [] .int) (withMain I (bin 40 3 "+" (str 40 3 "\"1\"") (int 40 7 "2")))
  == "src/m.gleam:40:3: m.main: expected Int, found String"

#guard verdict (.fn [] .int) (withMain I (int 40 3 "0")
    [function "m.down" [param none "n" I] I (node "index" 50 3
      [("tuple", ref 50 3 "m.step"), ("index", 0)]) 50]
    [constant "m.step" none
      (tuple 51 10 [ref 51 12 "m.down", int 51 18 "0"]) 51])
  == "src/m.gleam:51:12: m.step: m.down depends on itself: m.down -> m.step -> m.down"

#guard verdict rootStr (withMain S (str 40 3 "\"\\u{D800}\"")) == "src/m.gleam:40:3: m.main: not a Gleam String literal: \"\\u{D800}\""
#guard verdict (.fn [] .int) (withMain I (int 40 3 "1__0")) == "src/m.gleam:40:3: m.main: not a Gleam Int literal: 1__0"

#guard verdict (.fn [] .int) (withMain I (block 40 3 [
    sLet 40 3 (pCtor 40 7 "m.Shape" "Circle" [pArg (pVar 40 14 "r"), pArg (pDiscard 40 17)])
      (ctor 40 22 "m.Shape" "Circle" [arg (int 40 29 "1"), arg (str 40 32 "\"c\"")]),
    sExpr (var 41 3 "r")]))
  == "src/m.gleam:40:3: m.main: let pattern can fail to match"

def aliases : List Json :=
  [alias "m.Counts" [] (json% {"con": "m.Two", "args": [{"con": "m.Count", "args": []}]}) 3,
   alias "m.Two" ["a"] (tupT [varT "a", varT "a"]) 1, alias "m.Count" [] I 2]
#guard verdict (.fn [] .int) (program [typeDecl "m.Tally" [("Tally", [(some "n", named "m.Count")])]]
    [function "m.pair" [param none "n" (named "m.Count")] (named "m.Counts")
      (tuple 5 3 [var 5 5 "n", var 5 8 "n"]) 5,
     function "m.main" [] (named "m.Count")
      (field 6 3 (ctor 6 3 "m.Tally" "Tally" [larg "n" (int 6 12 "1")]) "n") 6] []
    (aliases := aliases))
  == "accepted"
#guard verdict (.fn [] .int) (withMain I (int 40 3 "1")
    (aliases := [alias "m.Loop" [] (tupT [named "m.Loop", I]) 7]))
  == "src/m.gleam:7:1: m.Loop: type alias m.Loop refers to itself"
#guard verdict (.fn [] .int) (withMain I (int 40 3 "1")
    (aliases := [alias "m.Count" [] (json% {"con": "m.Two", "args": [{"con": "Int", "args": []}, {"con": "Int", "args": []}]}) 2,
      alias "m.Two" ["a"] (tupT [varT "a", varT "a"]) 1]))
  == "src/m.gleam:2:1: m.Count: type alias m.Two takes 1 arguments, given 2"
#guard verdict (.fn [] .int) (withMain I (int 40 3 "1") (aliases := [alias "m.Box" [] I 7]))
  == "type m.Box is declared twice or is built in"
-- Variants whose Erlang atoms coincide, which Gleam's naming rules rule out (`AB` and `A_b` are both `a_b`).
#guard verdict (.fn [] .int) (program [typeDecl "m.T" [("AB", []), ("A_b", [])] 1]
    [function "m.main" [] I (int 40 3 "1") 40] [])
  == "src/m.gleam:1:1: m.T: two variants have the Erlang atom a_b"
#guard verdict (.fn [] .int) (program [typeDecl "m.Outer" [("Outer", [(none, named "m.Inner")])] 1,
    typeDecl "m.Inner" [("Inner", [(none, I)])] 2] [function "m.main" [] I (int 40 3 "1") 40] [])
  == "accepted"
#guard verdict (.fn [] .int) (program [typeDecl "m.A" [("A", [(none, named "m.B")])] 1,
    typeDecl "m.B" [("Leaf", []), ("Node", [(none, named "m.A")])] 2] [function "m.main" [] I (int 40 3 "1") 40] [])
  == "src/m.gleam:1:1: m.A: refers to itself: m.A -> m.B -> m.A"

def useTwice (ann : Json) : Json := block 40 3 [
  sUse 40 3 [pVar 40 7 "y"] (call 40 17 (ref 40 17 "m.twice") [larg "n" (int 40 25 "1")])
    [some ann],
  sExpr (var 41 3 "y")]
#guard verdict (.fn [] .int) (withMain I (useTwice I)) == "accepted"
#guard verdict (.fn [] .int) (withMain I (useTwice S))
  == "src/m.gleam:40:3: m.main: expected String, found Int"

#guard verdict (.fn [] (.tuple [.int, .str])) (withMain (tupT [I, S]) (block 40 3 [
    sLet 40 3 (pTuple 40 7 [pVar 40 9 "a", pDiscard 40 12])
      (tuple 40 17 [int 40 19 "7", str 40 22 "\"s\""])]))
  == "accepted"
#guard (match loaded (.fn [] .int) (withMain I (block 40 3 [sLet 40 3 (pVar 40 7 "x") (int 40 11 "7")])) with
  | .ok p => @BEq.beq Int _ (p.eval ()) 7
  | .error _ => false)
#guard verdict (.fn [] .int) (withMain shapeT (block 40 3 [
    sLet 40 3 (pCtor 40 7 "m.Shape" "Circle" [pArg (pVar 40 14 "r"), pArg (pDiscard 40 17)])
      (ctor 40 22 "m.Shape" "Circle" [arg (int 40 29 "1"), arg (str 40 32 "\"c\"")])]))
  == "src/m.gleam:40:3: m.main: let pattern can fail to match"

#guard verdict (Ty.fn [] Ty.spec) (withMain I (int 40 3 "1")) == "src/m.gleam:40:1: root m.main has type fn() -> Int; it must be fn() -> tazuna.Spec"

#guard verdict rootStr (json% {"types": [], "functions": []}) == "missing \"tazuna\" in {\"functions\":[],\"types\":[]}"

end Tazuna.Ir.LoadExamples
