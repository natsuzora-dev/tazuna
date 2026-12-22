import Tazuna.Smt.Encode.EqFns

/-! Default values on typed handles. -/

namespace Tazuna.Smt

open Tazuna.Ir

namespace G
/-- The builders `f` gives for each of `xs`, run left to right; none where `f` gives none for one. -/
def mapMemP {α : Type} : (xs : List α) → ((x : α) → x ∈ xs → Option (Make fun t => (s : SmtSort) × TmIn t s)) →
    Option (Make ArgsIn)
  | [], _ => some fun _ => .pure ⟨[], fun _ h => nomatch h⟩
  | x :: xs, f => do
    let b ← f x List.mem_cons_self
    let bs ← mapMemP xs fun y h => f y (List.mem_cons_of_mem _ h)
    pure fun t => (b t).bind fun _ y => (bs _).bind fun h ys => .pure ⟨⟨y.1, y.2.tm⟩ :: ys.args, by
      simp only [TermTable.AllValid, List.mem_cons, forall_eq_or_imp]; exact ⟨y.2.valid.le h, ys.valid⟩⟩

/-- A collection whose `n` slots are all free and hold `xs`. -/
def freeSlotsTerm {ss : List SmtSort} {t : TermTable} (d dt n : Nat) (xs : ItemsIn t ss) : Grown t (TmIn · (.dt d)) :=
  (lit false).bind fun h ff => slotsTerm d dt ⟨List.replicate n (ff.tm, xs.items), fun sl hsl => by
    rw [(List.mem_replicate.1 hsl).2]; exact ⟨ff.valid, xs.valid.le h⟩⟩

theorem freeSlotsTerm_keeps {ss : List SmtSort} {t : TermTable} {d dt n : Nat} (xs : ItemsIn t ss) : (freeSlotsTerm d dt n xs).Keeps
    fun X r => ∀ M, X.den M r.id = slotsVal d dt (List.replicate n (false, xs.items.dens X M)) :=
  .bind (lit_keeps false) fun _ ff hff => (slotsTerm_keeps _).mono fun X hX hr M =>
    hr M _ (empty_den (ff := ff.tm) (fun M => hff X ((Grown.le _).trans hX) M) xs.items n)

variable (L : Layout)

section
variable (dsl : (k : Dsl) → (a : List Ty) → Option (Make (TmIn · (L.sort (.dsl k a)))))

/-- A default value's term of each type, a declared type's by its first variant; none for a type the layout gives no
default, which is decided before anything is built. -/
def defaultWith (T : TypeTable) : (t : Ty) → Option (Make (TmIn · (L.sort t)))
  | .int | .point _ | .span => some fun _ => int 0
  | .bool => some fun _ => lit false
  | .str => some fun _ => str (str! "")
  | .adt i a => do
    let _ ← L.find? (.adt i a)
    let fs ← onFirst (some fun _ => .pure ⟨[], fun _ h => nomatch h⟩) (TypeDecl.altsAt T i a) fun a0 _ =>
      mapMemP a0.tys fun u _ => (defaultWith T u).map fun b t => (b t).bind fun _ x => .pure ⟨L.sort u, x⟩
    pure fun t => (fs t).bind fun _ xs => ctor (L.dtOf (.adt i a)) 0 xs
  | .tuple ts => do
    let _ ← L.find? (.tuple ts)
    let fs ← mapMemP ts fun u _ => (defaultWith T u).map fun b t => (b t).bind fun _ x => .pure ⟨L.sort u, x⟩
    pure fun t => (fs t).bind fun _ xs => ctor (L.dtOf (.tuple ts)) 0 xs
  | .id => (L.find? .id).map fun _ _ => (int 0).bind fun _ n => (str (str! "")).bind fun h s =>
      ctor (L.dtOf .id) 0 ⟨[⟨.int, n.tm⟩, ⟨.str, s.tm⟩], by
        simp only [TermTable.AllValid, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨n.valid.le h, s.valid⟩⟩
  | .bag t => do
    let (_, n, dt) ← L.coll? (.bag t) [t]
    let e ← defaultWith T t
    pure fun u => (e u).bind fun _ x =>
      freeSlotsTerm (ss := [L.sort t]) (L.dtOf (.bag t)) dt n ⟨(x.tm, ()), x.valid, trivial⟩
  | .table k v => do
    let (_, n, dt) ← L.coll? (.table k v) [k, v]
    let ek ← defaultWith T k
    let ev ← defaultWith T v
    pure fun u => (ek u).bind fun _ x => (ev _).bind fun h y =>
      freeSlotsTerm (ss := [L.sort k, L.sort v]) (L.dtOf (.table k v)) dt n ⟨(x.tm, y.tm, ()), x.valid.le h, y.valid, trivial⟩
  | .list t => do
    let (_, n, dt) ← L.coll? (.list t) [t]
    let e ← defaultWith T t
    pure fun u => (e u).bind fun _ x =>
      freeSlotsTerm (ss := [L.sort t]) (L.dtOf (.list t)) dt n ⟨(x.tm, ()), x.valid, trivial⟩
  | .dsl k a => dsl k a
  | .fn .. | .param _ => none
termination_by t => t.size T

def defaultsWith (T : TypeTable) (ts : List Ty) : Option (Make ArgsIn) :=
  mapMemP ts fun u _ => (defaultWith L dsl T u).map fun b t => (b t).bind fun _ x => .pure ⟨L.sort u, x⟩
end

def freshDefault : (k : Dsl) → (a : List Ty) → Option (Make (TmIn · (L.sort (.dsl k a))))
  | .fresh, _ => some fun _ => int 0
  | .rule, _ => some fun _ => lit false
  | _, _ => none

def requestDefault (T : TypeTable) (e : Ty) : Option (Make (TmIn · (L.sort (.dsl .request [e])))) := do
  let _ ← L.find? (.dsl .request [e])
  match L.firstRequestFields e with
  | none => some fun _ => ctor (L.dtOf (.dsl .request [e])) 0 ⟨[], fun _ h => nomatch h⟩
  | some fs => (defaultsWith L (freshDefault L) T fs).map fun b t =>
      (b t).bind fun _ xs => ctor (L.dtOf (.dsl .request [e])) 0 xs

def defaultT (T : TypeTable) : (t : Ty) → Option (Make (TmIn · (L.sort t))) :=
  defaultWith L (fun
    | .request, [e] => requestDefault L T e
    | .fresh, _ => some fun _ => int 0
    | .rule, _ => some fun _ => lit false
    | _, _ => none) T

def defaultsS (T : TypeTable) : (item : List Ty) → Option (Make (ItemsIn · (item.map L.sort)))
  | [] => some fun _ => .pure ⟨(), trivial⟩
  | t :: ts => do
    let b ← defaultT L T t
    let bs ← defaultsS T ts
    pure fun u => (b u).bind fun _ x => (bs _).bind fun h xs => .pure ⟨(x.tm, xs.items), x.valid.le h, xs.valid⟩
end G
end Tazuna.Smt
