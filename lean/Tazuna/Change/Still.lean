import Tazuna.Change.Sound

/-! A rule that held before a change, judged after it. Only those items of a collection are asked again
that the change can matter for, and each of them by running the rule's own term. So the answer is that of
judging the whole rule again (`still_iff`), at a cost that does not grow with what a rule asks of each item.

A rule of another shape is run whole where the change can matter for it. -/

namespace Tazuna.Core

mutual

/-- Whether the two are one and the same value. -/
def Val.same : Val → Val → Bool
  | .b a, .b c => a == c
  | .n a, .n c => a == c
  | .s a, .s c => a == c
  | .id a, .id c => a == c
  | .con k xs, .con j ys => k == j && Val.sameAll xs ys
  | .lst xs, .lst ys | .bag xs, .bag ys => Val.sameAll xs ys
  | .tbl xs, .tbl ys => Val.sameRows xs ys
  | _, _ => false

def Val.sameAll : List Val → List Val → Bool
  | [], [] => true
  | x :: xs, y :: ys => Val.same x y && Val.sameAll xs ys
  | _, _ => false

def Val.sameRows : List (Val × Val) → List (Val × Val) → Bool
  | [], [] => true
  | (k, v) :: xs, (j, w) :: ys => Val.same k j && Val.same v w && Val.sameRows xs ys
  | _, _ => false

end

mutual

theorem Val.same_iff : ∀ {a b : Val}, Val.same a b = true ↔ a = b
  | .b _, w | .n _, w | .id _, w => by cases w <;> simp [Val.same]
  | .s _, w => by cases w <;> simp [Val.same, Subtype.ext_iff]
  | .con _ _, w | .lst _, w | .bag _, w => by cases w <;> simp [Val.same, Val.sameAll_iff]
  | .tbl _, w => by cases w <;> simp [Val.same, Val.sameRows_iff]

theorem Val.sameAll_iff : ∀ {a b : List Val}, Val.sameAll a b = true ↔ a = b
  | [], w => by cases w <;> simp [Val.sameAll]
  | _ :: _, w => by cases w <;> simp [Val.sameAll, Val.same_iff, Val.sameAll_iff]

theorem Val.sameRows_iff : ∀ {a b : List (Val × Val)}, Val.sameRows a b = true ↔ a = b
  | [], w => by cases w <;> simp [Val.sameRows]
  | (_, _) :: _, w => by
      cases w with
      | nil => simp [Val.sameRows]
      | cons r _ => obtain ⟨_, _⟩ := r; simp [Val.sameRows, Val.same_iff, Val.sameRows_iff, and_assoc]

end

end Tazuna.Core

namespace Tazuna.Change

open Tazuna.Core

/-- Those of the items that are among `w`. -/
def Which.pick (w : Which) (items : List Val) : List Val := match w with
  | .oneOf [] => []
  | w => items.filter w.has

/-- The items of a bag that have to be asked again: what was added, and those that the change matters for. -/
def askedBag (w : Which) (added old : List Val) : List Val := added ++ w.pick old

/-- The same of the rows of a table, a row being the two values in one. -/
def askedRows (w : Which) (changed new : List (Val × Val)) : List (Val × Val) :=
  new.filter fun r => w.has (.con 0 [r.1, r.2]) || changed.any fun c => Val.same c.1 r.1 && Val.same c.2 r.2

/-- The key and the value of the row that `x` is. -/
def rowLooks : Look × Look := (.part [(0, 0)], .part [(0, 1)])

/-- What a bag got, where that is known for every `x`. -/
def gained : Look → Option (List Val)
  | .bag (.oneOf []) added => some added
  | .val _ | .any (.oneOf []) => some []
  | _ => none

/-- The rows of a table that came, went or changed, where that is known for every `x`. -/
def touchedRows : Look → Option (List (Val × Val))
  | .table (.oneOf []) rows => some rows
  | .val _ | .any (.oneOf []) => some []
  | _ => none

/-- `bag.all`, or `!bag.any` where `want` is `False`. -/
def stillBag {ctx : List Ty} {a : Ty} (want : Bool) (xs : Term ctx (.bag a)) (f : Term (a :: ctx) .bool)
    (l : Env Looks ctx) (o n : Env Run ctx) (whole : Unit → Bool) : Bool :=
  match gained (eval xs () l) with
  | some added =>
      (askedBag (eval f () (.part [], l)).changes added (run xs o).items).all fun x => (run f (x, n)).toBool == want
  | none => whole ()

def stillTable {ctx : List Ty} {k v : Ty} (want : Bool) (xs : Term ctx (.table k v)) (f : Term (k :: v :: ctx) .bool)
    (l : Env Looks ctx) (n : Env Run ctx) (whole : Unit → Bool) : Bool :=
  match touchedRows (eval xs () l) with
  | some rows =>
      (askedRows (eval f () (rowLooks.1, rowLooks.2, l)).changes rows (run xs n).rows).all
        fun r => (run f (r.1, r.2, n)).toBool == want
  | none => whole ()

/-- Nothing that the change did matters. -/
def quiet {ctx : List Ty} {t : Ty} (r : Term ctx t) (l : Env Looks ctx) : Bool :=
  !(eval r () l).changes.has default

/-- The one term of a list of one. -/
def one {ctx : List Ty} {t : Ty} : Terms ctx [t] → Term ctx t
  | .cons x .nil => x

def oneFn {ctx : List Ty} {a : Arg} : Lams ctx [a] → Term (a.under ++ ctx) a.ty
  | .cons f .nil => f

/-- A built-in under `!`: that nothing is so of any. -/
def stillNot {ctx ins : List Ty} {fns : List Arg} {out : Ty} (b : Bi ins fns out) (args : Terms ctx ins)
    (fs : Lams ctx fns) (l : Env Looks ctx) (o n : Env Run ctx) (whole : Unit → Bool) : Bool :=
  match b with
  | .bagAny _ => stillBag false (one args) (oneFn fs) l o n whole
  | .tableAny _ _ _ => stillTable false (one args) (oneFn fs) l n whole
  | b => quiet (.bi b args fs) l || whole ()

def stillBi {ctx ins : List Ty} {fns : List Arg} {out : Ty} (b : Bi ins fns out) (args : Terms ctx ins)
    (fs : Lams ctx fns) (l : Env Looks ctx) (o n : Env Run ctx) (whole : Unit → Bool) : Bool :=
  match b with
  | .bagAll _ => stillBag true (one args) (oneFn fs) l o n whole
  | .tableAll _ _ _ => stillTable true (one args) (oneFn fs) l n whole
  | .not => match one args with
    | .bi b args fs => stillNot b args fs l o n whole
    | _ => quiet (.bi .not args fs) l || whole ()
  | b => quiet (.bi b args fs) l || whole ()

/-- `False`, written out: `a && b` is a `case` with it. -/
def isFalse {ctx : List Ty} {t : Ty} : Term ctx t → Bool
  | .bool b => !b
  | _ => false

mutual

/-- Whether the rule still holds, `o` being what it was given when it last held. -/
def still : {ctx : List Ty} → {t : Ty} → Term ctx t → (l : Env Looks ctx) → (o n : Env Run ctx) → Bool
  | _, _, .ite c a b, l, o, n =>
      if isFalse b then still c l o n && still a l o n
      else if quiet c l then if (run c n).toBool then still a l o n else still b l o n
      else (run (.ite c a b) n).toBool
  | _, _, .let_ e b, l, o, n => still b (eval e () l, l) (run e o, o) (run e n, n)
  | _, _, .case scr bs, l, o, n => match run scr o, run scr n with
      | .con k os, .con j ns =>
          if k == j then stillArm bs k (fun fs => Looks.fill (eval scr () l) k fs 0) os ns l o n
          else (run (.case scr bs) n).toBool
      | _, _ => (run (.case scr bs) n).toBool
  | _, _, .bi b args fs, l, o, n => stillBi b args fs l o n fun _ => (run (.bi b args fs) n).toBool
  | _, _, r, _, _, n => (run r n).toBool

def stillArm : {ctx : List Ty} → {cs : Ctors} → {t : Ty} → Branches ctx cs t → (k : Nat) →
    ((fs : Fields) → Env Looks fs.tys) → (os ns : List Val) → (l : Env Looks ctx) → (o n : Env Run ctx) → Bool
  | _, _, _, .nil, _, _, _, _, _, _, _ => false
  | _, _, _, .cons (fs := fs) b _, 0, g, os, ns, l, o, n =>
      still b (Env.appendFields fs (g fs) l) (Env.appendFields fs (Run.fill fs os) o)
        (Env.appendFields fs (Run.fill fs ns) n)
  | _, _, _, .cons _ bs, k + 1, g, os, ns, l, o, n => stillArm bs k g os ns l o n

end

/-! ## It is the answer of the whole rule -/

/-- The looks say what is true whatever `x` is. -/
def Always {ctx : List Ty} (l : Env Looks ctx) (o n : Env Run ctx) : Prop := ∀ x, EnvIs x l o n

variable {ctx : List Ty} {l : Env Looks ctx} {o n : Env Run ctx}

private theorem pick_mem {w : Which} {xs : List Val} {x : Val} : x ∈ w.pick xs ↔ x ∈ xs ∧ w.has x = true := by
  unfold Which.pick
  split
  · simp [Which.has]
  · exact List.mem_filter

private theorem quiet_same {t : Ty} {r : Term ctx t} (h : Always l o n) (hq : quiet r l = true) : run r o = run r n :=
  (look_sound r (h default)).same (by simpa [quiet] using hq)

private theorem gained_sound {l : Look} {o n : Val} {added : List Val} (h : Is default l o n)
    (hg : gained l = some added) : n.items.Perm (added ++ o.items) := by
  unfold gained at hg
  split at hg <;> simp only [Option.some.injEq, reduceCtorEq] at hg <;> subst hg
  · obtain ⟨os, ns, rfl, rfl, hp⟩ := h rfl; exact hp
  · rw [h.1, h.2]; exact .refl _
  · rw [h rfl]; exact .refl _

private theorem touchedRows_sound {l : Look} {o n : Val} {rows : List (Val × Val)} (h : Is default l o n)
    (hg : touchedRows l = some rows) (keep : Val × Val → Bool) (hk : ∀ r, r ∈ rows → keep r = false) :
    o.rows.filter keep = n.rows.filter keep := by
  unfold touchedRows at hg
  split at hg <;> simp only [Option.some.injEq, reduceCtorEq] at hg <;> subst hg
  · obtain ⟨os, ns, rfl, rfl, hp⟩ := h rfl; exact hp keep hk
  · rw [h.1, h.2]
  · rw [h rfl]

theorem stillBag_iff {a : Ty} {want : Bool} {xs : Term ctx (.bag a)} {f : Term (a :: ctx) .bool} {whole : Unit → Bool}
    (h : Always l o n) (held : ((run xs o).items.all fun x => (run f (x, o)).toBool == want) = true)
    (hw : whole () = (run xs n).items.all fun x => (run f (x, n)).toBool == want) :
    stillBag want xs f l o n whole = whole () := by
  unfold stillBag
  split
  · rename_i added hl
    have hp := gained_sound (look_sound xs (h default)) hl
    rw [hw, Bool.eq_iff_iff]
    simp only [List.all_eq_true, askedBag, List.mem_append, pick_mem]
    constructor
    · intro hs x hx
      rcases List.mem_append.1 (hp.mem_iff.1 hx) with hm | hm
      · exact hs x (.inl hm)
      · by_cases hc : (eval f () (Look.part [], l)).changes.has x = true
        · exact hs x (.inr ⟨hm, hc⟩)
        · have := (look_sound f (l := (Look.part [], l)) (o := (x, o)) (n := (x, n)) ⟨⟨rfl, rfl⟩, h x⟩).same
            (by simpa using hc)
          rw [← this]
          exact List.all_eq_true.1 held x hm
    · intro hs x hx
      exact hs x (hp.mem_iff.2 (List.mem_append.2 (hx.imp id (·.1))))
  · rfl

theorem stillTable_iff {k v : Ty} {want : Bool} {xs : Term ctx (.table k v)} {f : Term (k :: v :: ctx) .bool}
    {whole : Unit → Bool} (h : Always l o n)
    (held : ((run xs o).rows.all fun r => (run f (r.1, r.2, o)).toBool == want) = true)
    (hw : whole () = (run xs n).rows.all fun r => (run f (r.1, r.2, n)).toBool == want) :
    stillTable want xs f l n whole = whole () := by
  unfold stillTable
  split
  · rename_i rows hl
    have hp := touchedRows_sound (look_sound xs (h default)) hl
    rw [hw, Bool.eq_iff_iff]
    simp only [List.all_eq_true, askedRows, List.mem_filter]
    refine ⟨fun hs r hr => ?_, fun hs r hr => hs r hr.1⟩
    by_cases hc : (eval f () (rowLooks.1, rowLooks.2, l)).changes.has (.con 0 [r.1, r.2]) = true
    · exact hs r ⟨hr, by simp [hc]⟩
    · by_cases hm : (rows.any fun c => Val.same c.1 r.1 && Val.same c.2 r.2) = true
      · exact hs r ⟨hr, by simp [hm]⟩
      · have hk := hp (fun r => !rows.any fun c => Val.same c.1 r.1 && Val.same c.2 r.2) fun z hz => by
          simp only [Bool.not_eq_false', List.any_eq_true]
          exact ⟨z, hz, by simp [Val.same_iff]⟩
        have hr' : r ∈ (run xs o).rows := (List.mem_filter.1 (hk ▸ List.mem_filter.2 ⟨hr, by simpa using hm⟩)).1
        have := (look_sound f (l := (rowLooks.1, rowLooks.2, l)) (o := (r.1, r.2, o)) (n := (r.1, r.2, n))
          (x := .con 0 [r.1, r.2]) ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, h _⟩).same (by simpa using hc)
        rw [← this]
        exact List.all_eq_true.1 held r hr'
  · rfl

private theorem quiet_or {t : Ty} {r : Term ctx t} (h : Always l o n) (held : (run r o).toBool = true) :
    (quiet r l || (run r n).toBool) = (run r n).toBool := by
  cases hq : quiet r l
  · rfl
  · rw [← quiet_same h hq, held]; rfl

private theorem all_true {α : Type} {p : α → Bool} {xs : List α} : (xs.all fun x => p x == true) = xs.all p := by
  simp

private theorem all_false {α : Type} {p : α → Bool} {xs : List α} : (xs.all fun x => p x == false) = !xs.any p := by
  simp [List.not_any_eq_all_not]

private theorem run_tableAny {k v : Ty} {hk : k.simple = true} {args : Terms ctx [.table k v]} {fs : Lams ctx [⟨[k, v], .bool⟩]}
    {e : Env Run ctx} : (run (.bi (.tableAny k v hk) args fs) e).toBool =
      (run (one args) e).rows.any fun x => (run (oneFn fs) (x.1, x.2, e)).toBool :=
  match args, fs with
  | .cons _ .nil, .cons _ .nil => rfl

private theorem run_tableAll {k v : Ty} {hk : k.simple = true} {args : Terms ctx [.table k v]} {fs : Lams ctx [⟨[k, v], .bool⟩]}
    {e : Env Run ctx} : (run (.bi (.tableAll k v hk) args fs) e).toBool =
      (run (one args) e).rows.all fun x => (run (oneFn fs) (x.1, x.2, e)).toBool :=
  match args, fs with
  | .cons _ .nil, .cons _ .nil => rfl

private theorem run_bagAny {a : Ty} {args : Terms ctx [.bag a]} {fs : Lams ctx [⟨[a], .bool⟩]}
    {e : Env Run ctx} : (run (.bi (.bagAny a) args fs) e).toBool =
      (run (one args) e).items.any fun x => (run (oneFn fs) (x, e)).toBool :=
  match args, fs with
  | .cons _ .nil, .cons _ .nil => rfl

private theorem run_bagAll {a : Ty} {args : Terms ctx [.bag a]} {fs : Lams ctx [⟨[a], .bool⟩]}
    {e : Env Run ctx} : (run (.bi (.bagAll a) args fs) e).toBool =
      (run (one args) e).items.all fun x => (run (oneFn fs) (x, e)).toBool :=
  match args, fs with
  | .cons _ .nil, .cons _ .nil => rfl

theorem stillNot_iff {ins : List Ty} {fns : List Arg} {out : Ty} {b : Bi ins fns out} {args : Terms ctx ins}
    {fs : Lams ctx fns} (h : Always l o n) (held : (!(run (.bi b args fs) o).toBool) = true) :
    stillNot b args fs l o n (fun _ => !(run (.bi b args fs) n).toBool) = !(run (.bi b args fs) n).toBool := by
  have other : (quiet (.bi b args fs) l || !(run (.bi b args fs) n).toBool) = !(run (.bi b args fs) n).toBool := by
    cases hq : quiet (.bi b args fs) l
    · rfl
    · rw [← quiet_same h hq, held]; rfl
  cases b
  case bagAny =>
    rw [run_bagAny] at held
    exact stillBag_iff (whole := fun _ => !(run (.bi (.bagAny _) args fs) n).toBool) h (all_false.trans held)
      (by rw [run_bagAny]; exact all_false.symm)
  case tableAny =>
    rw [run_tableAny] at held
    exact stillTable_iff (whole := fun _ => !(run (.bi (.tableAny _ _ _) args fs) n).toBool) h (all_false.trans held)
      (by rw [run_tableAny]; exact all_false.symm)
  all_goals exact other

theorem stillBi_iff {ins : List Ty} {fns : List Arg} {out : Ty} {b : Bi ins fns out} {args : Terms ctx ins}
    {fs : Lams ctx fns} (h : Always l o n) (held : (run (.bi b args fs) o).toBool = true) :
    stillBi b args fs l o n (fun _ => (run (.bi b args fs) n).toBool) = (run (.bi b args fs) n).toBool := by
  cases b
  case bagAll =>
    rw [run_bagAll] at held
    exact stillBag_iff (whole := fun _ => (run (.bi (.bagAll _) args fs) n).toBool) h (all_true.trans held)
      (by rw [run_bagAll]; exact all_true.symm)
  case tableAll =>
    rw [run_tableAll] at held
    exact stillTable_iff (whole := fun _ => (run (.bi (.tableAll _ _ _) args fs) n).toBool) h (all_true.trans held)
      (by rw [run_tableAll]; exact all_true.symm)
  case not =>
    cases args with | cons e r => cases r; cases fs; cases e with
      | bi => exact stillNot_iff h held
      | _ => exact quiet_or h held
  all_goals exact quiet_or h held

mutual

/-- **Judging what a change can matter for is judging the rule**, where it held before. -/
theorem still_iff : ∀ {ctx : List Ty} {t : Ty} (r : Term ctx t) {l : Env Looks ctx} {o n : Env Run ctx},
    Always l o n → (run r o).toBool = true → still r l o n = (run r n).toBool
  | _, _, .ite c a b, l, o, n, h, held => by
      have ho : run (.ite c a b) o = if (run c o).toBool then run a o else run b o := rfl
      have hn : run (.ite c a b) n = if (run c n).toBool then run a n else run b n := rfl
      rw [ho] at held
      unfold still
      split
      · rename_i hb
        have hf : ∀ e, (run b e).toBool = false := fun e => by
          cases b <;> simp [isFalse] at hb
          subst hb; rfl
        have hc : (run c o).toBool = true := by
          by_cases hc : (run c o).toBool = true
          · exact hc
          · rw [ite_eq_right hc, hf] at held; cases held
        rw [ite_eq_left hc] at held
        rw [still_iff c h hc, still_iff a h held, hn]
        cases hc' : (run c n).toBool <;> simp [hf]
      · split
        · rename_i hq
          have := quiet_same h hq
          rw [this] at held
          rw [hn]
          split
          · rename_i ht; rw [ite_eq_left ht] at held; exact still_iff a h held
          · rename_i ht; rw [ite_eq_right ht] at held; exact still_iff b h held
        · rfl
  | _, _, .let_ e b, l, o, n, h, held => by
      unfold still
      exact still_iff b (l := (eval e () l, l)) (fun x => ⟨look_sound e (h x), h x⟩) held
  | _, _, .case (name := nm) (cs := cs) scr bs, l, o, n, h, held => by
      unfold still
      split
      · rename_i k os j ns ho hn
        split
        · rename_i hk
          cases eq_of_beq hk
          have run_eq : ∀ (e : Env Run _), run (.case scr bs) e =
              Domain.case (name := nm) (V := Run) (run scr e) fun k _ hk xs => evalArm bs () e k hk xs := fun _ => rfl
          rw [run_eq, ho] at held
          rw [run_eq, hn]
          cases hat : cs.at? k with
          | some fs =>
            rw [run_case hat] at held ⊢
            exact stillArm_iff bs hat h (fun x => .fill fs (by have := look_sound scr (h x); rwa [ho, hn] at this)) held
          | none =>
            simp only [Domain.case] at held
            split at held
            · rename_i hq; rw [hat] at hq; cases hq
            · cases held
        · rfl
      · rfl
  | _, _, .bi b args fs, l, o, n, h, held => by unfold still; exact stillBi_iff h held
  | _, _, .var _, _, _, _, _, _ | _, _, .int _, _, _, _, _, _ | _, _, .bool _, _, _, _, _, _
  | _, _, .str _, _, _, _, _, _ | _, _, .con _ _ _, _, _, _, _, _ => by unfold still; rfl

theorem stillArm_iff : ∀ {ctx : List Ty} {cs : Ctors} {t : Ty} (bs : Branches ctx cs t) {k : Nat} {fs : Fields}
    (hk : cs.at? k = some fs) {g : (fs : Fields) → Env Looks fs.tys} {os ns : List Val} {l : Env Looks ctx}
    {o n : Env Run ctx}, Always l o n → (∀ x, EnvIs x (g fs) (Run.fill fs os) (Run.fill fs ns)) →
    (evalArm bs () o k hk (Run.fill fs os)).toBool = true →
    stillArm bs k g os ns l o n = (evalArm bs () n k hk (Run.fill fs ns)).toBool
  | _, _, _, .cons b _, 0, _, rfl, _, _, _, _, _, _, h, h', held => by
      unfold stillArm; exact still_iff b (fun x => (h' x).appendFields (h x)) held
  | _, _, _, .cons _ bs, k + 1, _, hk, _, _, _, _, _, _, h, h', held => by
      unfold stillArm; exact stillArm_iff bs (k := k) hk h h' held

end

/-! ## Two values of one type

What a handler did to the data is not written anywhere, so the two are held side by side. -/

/-- The rows in which the two tables differ. Both keep their rows in one order. -/
def differ : (before after : List (Val × Val)) → List (Val × Val)
  | [], after => after
  | before, [] => before
  | b :: before, a :: after =>
      if Val.same b.1 a.1 then
        if Val.same b.2 a.2 then differ before after else b :: a :: differ before after
      else match Val.cmp b.1 a.1 with
        | .lt => b :: differ before (a :: after)
        | _ => a :: differ (b :: before) after
termination_by b a => b.length + a.length

def Look.either (before after : Val) : Look := if Val.same before after then .val after else .any .all

mutual

def Look.between : Ty → (before after : Val) → Look
  | .data _ cs, .con k os, .con j ns =>
      if k == j && os.length == ns.length then .con k (betweenCtor cs k os ns) else .any .all
  | .table _ _, .tbl os, .tbl ns => .table .nobody (differ os ns)
  | _, o, n => Look.either o n
termination_by t _ _ => sizeOf t

def betweenCtor : Ctors → Nat → (before after : List Val) → List Look
  | .cons _ fs _, 0, os, ns => betweenFields fs os ns
  | .cons _ _ r, k + 1, os, ns => betweenCtor r k os ns
  | .nil, _, os, ns => List.zipWith Look.either os ns
termination_by cs _ _ _ => sizeOf cs

def betweenFields : Fields → (before after : List Val) → List Look
  | .cons _ t r, o :: os, n :: ns => Look.between t o n :: betweenFields r os ns
  | _, os, ns => List.zipWith Look.either os ns
termination_by fs _ _ => sizeOf fs

end

private theorem differ_sound : ∀ (os ns : List (Val × Val)) (keep : Val × Val → Bool),
    (∀ r, r ∈ differ os ns → keep r = false) → os.filter keep = ns.filter keep
  | [], ns, keep, h => by
      rw [differ] at h
      exact (List.filter_eq_nil_iff.2 fun r hr => by simp [h r hr]).symm
  | b :: os, [], keep, h => by
      rw [differ] at h
      · exact List.filter_eq_nil_iff.2 fun r hr => by simp [h r hr]
      · exact nofun
  | b :: os, a :: ns, keep, h => by
      rw [differ] at h
      split at h
      · rename_i h1
        split at h
        · rename_i h2
          have : b = a := Prod.ext (Val.same_iff.1 h1) (Val.same_iff.1 h2)
          subst this
          rw [List.filter_cons, List.filter_cons, differ_sound os ns keep h]
        · rw [List.filter_cons_of_neg (by simp [h b (by simp)]), List.filter_cons_of_neg (by simp [h a (by simp)])]
          exact differ_sound os ns keep fun r hr => h r (by simp [hr])
      · split at h
        · rw [List.filter_cons_of_neg (by simp [h b (by simp)])]
          exact differ_sound os (a :: ns) keep fun r hr => h r (by simp [hr])
        · rw [List.filter_cons_of_neg (l := ns) (by simp [h a (by simp)])]
          exact differ_sound (b :: os) ns keep fun r hr => h r (by simp [hr])
termination_by os ns => os.length + ns.length

private theorem either_sound {o n x : Val} : Is x (Look.either o n) o n := by
  unfold Look.either
  split
  · rename_i h; exact ⟨Val.same_iff.1 h, rfl⟩
  · exact nofun

private theorem zip_sound {x : Val} : ∀ {os ns : List Val}, os.length = ns.length →
    AllAre x (List.zipWith Look.either os ns) os ns
  | [], [], _ => trivial
  | _ :: _, _ :: _, h => ⟨either_sound, zip_sound (by simpa using h)⟩

mutual

theorem between_sound {x : Val} (t : Ty) (o n : Val) : Is x (Look.between t o n) o n := by
  unfold Look.between
  split
  · split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨_, _, rfl, rfl, betweenCtor_sound _ _ h⟩
    · exact nofun
  · exact fun _ => ⟨_, _, rfl, rfl, differ_sound _ _⟩
  · exact either_sound
termination_by sizeOf t

theorem betweenCtor_sound {x : Val} (cs : Ctors) (k : Nat) {os ns : List Val} (h : os.length = ns.length) :
    AllAre x (betweenCtor cs k os ns) os ns := by
  match cs, k with
  | .cons _ fs _, 0 => rw [betweenCtor]; exact betweenFields_sound fs h
  | .cons _ _ r, k + 1 => rw [betweenCtor]; exact betweenCtor_sound r k h
  | .nil, _ => rw [betweenCtor]; exact zip_sound h
termination_by sizeOf cs

theorem betweenFields_sound {x : Val} (fs : Fields) {os ns : List Val} (h : os.length = ns.length) :
    AllAre x (betweenFields fs os ns) os ns := by
  match fs, os, ns with
  | .cons _ t r, o :: os, n :: ns =>
    rw [betweenFields]
    exact ⟨between_sound t o n, betweenFields_sound r (by simpa using h)⟩
  | .cons _ _ _, [], [] => rw [betweenFields]; exact zip_sound h; exact nofun
  | .nil, os, ns => rw [betweenFields]; exact zip_sound h; exact nofun
termination_by sizeOf fs

end

end Tazuna.Change
