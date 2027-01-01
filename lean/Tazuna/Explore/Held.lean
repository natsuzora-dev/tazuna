import Tazuna.Core

/-! What stands in values and in the text of a spec, to make new values from. -/

namespace Tazuna.Explore

open Tazuna.Core

/-- What some values hold, by what it is. -/
structure Held where
  ints : Array Int := #[]
  texts : Array Gleam.Str := #[]
  dates : Array Int := #[]
  durations : Array Int := #[]
  instants : Array Int := #[]
  ids : Array Ident := #[]
  /-- each value of a custom type that has parts, with the name of the type -/
  wholes : Array (String × Val) := #[]
  /-- what stands in each field that has a name -/
  fields : Array (String × Val) := #[]
  deriving Inhabited

namespace Held

/-- Each once. -/
def once (h : Held) : Held where
  ints := h.ints.toList.eraseDups.toArray
  texts := h.texts.toList.eraseDups.toArray
  dates := h.dates.toList.eraseDups.toArray
  durations := h.durations.toList.eraseDups.toArray
  instants := h.instants.toList.eraseDups.toArray
  ids := h.ids.toList.eraseDups.toArray
  wholes := h.wholes
  fields := h.fields

mutual

/-- With all that is in this value. -/
def add (h : Held) : Ty → Val → Held
  | .atom .int, .n i => { h with ints := h.ints.push i }
  | .atom .date, .n i => { h with dates := h.dates.push i }
  | .atom .duration, .n i => { h with durations := h.durations.push i }
  | .atom .instant, .n i => { h with instants := h.instants.push i }
  | .atom .str, .s s => { h with texts := h.texts.push s }
  | .atom .id, .id i => { h with ids := h.ids.push i }
  | .data name cs, v@(.con k xs) =>
    addCtor (if xs.isEmpty then h else { h with wholes := h.wholes.push (name, v) }) cs k xs
  | .list a, .lst xs | .bag a, .bag xs => xs.foldl (fun h x => h.add a x) h
  | .table k v, .tbl rows => rows.foldl (fun h r => (h.add k r.1).add v r.2) h
  | _, _ => h
  termination_by t _ => sizeOf t

def addCtor (h : Held) : Ctors → Nat → List Val → Held
  | .nil, _, _ => h
  | .cons _ fs _, 0, xs => h.addFields fs xs
  | .cons _ _ r, k + 1, xs => h.addCtor r k xs
  termination_by cs _ _ => sizeOf cs

def addFields (h : Held) : Fields → List Val → Held
  | .cons name t r, x :: xs =>
    let h := h.add t x
    (name.elim h fun n => { h with fields := h.fields.push (n, x) }).addFields r xs
  | _, _ => h
  termination_by fs _ => sizeOf fs

end

end Held

mutual

/-- What each item of a collection in it holds. A row of a table has its key, and so have the items inside the row:
which order a line stands in is half of what an ask about it says. -/
def itemsIn (under : Held) : Ty → Val → List Held
  | .data _ cs, .con k xs => itemsInCtor under cs k xs
  | .list a, .lst xs | .bag a, .bag xs => xs.flatMap fun x => under.add a x :: itemsIn under a x
  | .table k v, .tbl rows => rows.flatMap fun r => (under.add k r.1).add v r.2 :: itemsIn (under.add k r.1) v r.2
  | _, _ => []
  termination_by t _ => sizeOf t

def itemsInCtor (under : Held) : Ctors → Nat → List Val → List Held
  | .nil, _, _ => []
  | .cons _ fs _, 0, xs => itemsInFields under fs xs
  | .cons _ _ r, k + 1, xs => itemsInCtor under r k xs
  termination_by cs _ _ => sizeOf cs

def itemsInFields (under : Held) : Fields → List Val → List Held
  | .cons _ t r, x :: xs => itemsIn under t x ++ itemsInFields under r xs
  | _, _ => []
  termination_by fs _ => sizeOf fs

end

/-! ## What the text of a spec writes out -/

/-- Some value for each variable; nothing that is run with it looks at one. -/
private def anyEnv : (ts : List Ty) → Env Run ts
  | [] => ()
  | _ :: ts => (default, anyEnv ts)

mutual

/-- The term asks for no variable, so it is one value. -/
private def isConstant : {ctx : List Ty} → {t : Ty} → Term ctx t → Bool
  | _, _, .var _ | _, _, .let_ .. | _, _, .case .. | _, _, .ite .. => false
  | _, _, .int _ | _, _, .bool _ | _, _, .str _ => true
  | _, _, .bi _ args .nil => areConstant args
  | _, _, .bi _ _ (.cons ..) => false
  | _, _, .con _ _ args => areConstant args

private def areConstant : {ctx ts : List Ty} → Terms ctx ts → Bool
  | _, _, .nil => true
  | _, _, .cons x xs => isConstant x && areConstant xs

end

/-- Where a text's length is held against a number, texts of that length and of those next to it, two of each. -/
private def lengthsIn {ins : List Ty} {fns : List Arg} {out : Ty} {ctx : List Ty} (b : Bi ins fns out)
    (args : Terms ctx ins) (h : Held) : Held :=
  let near (n : Int) : Held :=
    if 0 ≤ n && n ≤ 10000 then
      { h with texts := h.texts ++ ([n.toNat - 1, n.toNat, n.toNat + 1].flatMap textsOf).toArray }
    else h
  match b, args with
  | .le, .cons (.bi .strLength _ _) (.cons (.int n) .nil) | .le, .cons (.int n) (.cons (.bi .strLength _ _) .nil)
  | .lt, .cons (.bi .strLength _ _) (.cons (.int n) .nil) | .lt, .cons (.int n) (.cons (.bi .strLength _ _) .nil)
  | .eq .int, .cons (.bi .strLength _ _) (.cons (.int n) .nil) | .eq .int, .cons (.int n) (.cons (.bi .strLength _ _) .nil) =>
      near n
  | _, _ => h
where
  textsOf (n : Nat) : List Gleam.Str :=
    let a (n : Nat) : String := "".pushn 'a' n
    (match n with
      | 0 => [""]
      | n + 1 => [a (n + 1), a n ++ "b"]).filterMap Gleam.Str.of?

mutual

/-- The largest parts of a term that are one value whoever runs it: `duration.minutes(5)`, and not its 5. -/
def writtenIn : {ctx : List Ty} → {t : Ty} → Term ctx t → Held → Held
  | ctx, t, e, h => if isConstant e then h.add t (run e (anyEnv ctx)) else match e with
    | .bi b args fs => writtenInLams fs (writtenInAll args (lengthsIn b args h))
    | .con _ _ args => writtenInAll args h
    | .case of bs => writtenInArms bs (writtenIn of h)
    | .ite c a b => writtenIn b (writtenIn a (writtenIn c h))
    | .let_ e body => writtenIn body (writtenIn e h)
    | _ => h
  termination_by _ _ e _ => sizeOf e

def writtenInAll : {ctx ts : List Ty} → Terms ctx ts → Held → Held
  | _, _, .nil, h => h
  | _, _, .cons x xs, h => writtenInAll xs (writtenIn x h)
  termination_by _ _ xs _ => sizeOf xs

def writtenInArms : {ctx : List Ty} → {cs : Ctors} → {t : Ty} → Branches ctx cs t → Held → Held
  | _, _, _, .nil, h => h
  | _, _, _, .cons b bs, h => writtenInArms bs (writtenIn b h)
  termination_by _ _ _ bs _ => sizeOf bs

def writtenInLams : {ctx : List Ty} → {as : List Arg} → Lams ctx as → Held → Held
  | _, _, .nil, h => h
  | _, _, .cons f fs, h => writtenInLams fs (writtenIn f h)
  termination_by _ _ fs _ => sizeOf fs

end

variable {ts : Topics}

private def rules {takes : List Ty} (rs : List (Rule takes)) (h : Held) : Held :=
  rs.foldl (fun h r => writtenIn r.holds h) h

/-- What the text of a service and of what the others promise writes out. -/
def writtenBy (s : Service ts) (others : List (Party ts)) : Held :=
  let h := writtenIn s.apply (writtenIn s.start {})
  let h := s.commands.foldl (fun h c =>
    rules c.ensures (writtenIn (c.events.term Answer.term) (rules c.requires (writtenIn c.allows h)))) h
  let h := s.hears.foldl (fun h x => writtenIn (x.events.term Term.listOf) h) h
  let h := s.timers.foldl (fun h t => writtenIn (t.events.term Term.listOf) (writtenIn t.due (writtenIn t.rows h))) h
  let h := rules s.always (s.outputs.foldl (fun h o => writtenIn o.messages h) h)
  let h := (s.party :: others).foldl (fun h p =>
    p.deadlines.foldl (fun h d => writtenIn d.done (writtenIn d.due h))
      (p.sends.foldl (fun h x => rules x.promises h) h)) h
  (s.ownDeadlines.foldl (fun h d => writtenIn d.done (writtenIn d.due h)) h).once

end Tazuna.Explore
