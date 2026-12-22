import Tazuna.Smt.Encode.Puts

/-! Codes, their terms, and patterns. -/

namespace Tazuna.Smt

open Tazuna.Ir BuildE
variable {T : TypeTable}

/-- A type's codes and what it is for one's handles to be in a table. -/
structure Coded where
  Code : Type
  Valid : TermTable → Code → Prop

/-- A function's code: it runs in the tables `ok` admits, which keep the one it was made in. -/
structure FnCode (Args : TermTable → Type) (Res : TermTable → Type) where
  ok : TermTable → Prop
  keep : ∀ {t u : TermTable}, ok t → t.Le u → ok u
  run : {t : TermTable} → ok t → Args t → BuildE t fun u => Res u × TmIn u .bool

def term (s : SmtSort) : Coded := ⟨Tm s, fun t x => x.Valid t⟩
def plain (α : Type) : Coded := ⟨α, fun _ _ => True⟩

@[reducible] def dslCoded (s : SmtSort) (k : DslCoding) : Coded := ⟨k.Code s, fun t c => k.Valid t c⟩

mutual
@[reducible] def coded (L : Layout) : Ty → Coded
  | .fn ps r => ⟨FnCode (In (codeds L ps).Valid) (In (coded L r).Valid), fun t f => f.ok t⟩
  | .dsl k a => dslCoded (L.sort (.dsl k a)) k.coding
  | .bool => term .bool
  | .int | .point _ | .span => term .int
  | .str => term .str
  | t => term (L.sort t)
@[reducible] def codeds (L : Layout) : List Ty → Coded
  | [] => plain Unit
  | t :: ts => ⟨(coded L t).Code × (codeds L ts).Code, fun X c => (coded L t).Valid X c.1 ∧ (codeds L ts).Valid X c.2⟩
end

mutual
theorem coded_le (L : Layout) : (t : Ty) → {X Y : TermTable} → {c : (coded L t).Code} → (coded L t).Valid X c → X.Le Y →
    (coded L t).Valid Y c
  | .fn _ _, _, _, f, h, hle => f.keep h hle
  | .dsl k _, _, _, _, h, hle => DslCoding.Valid.le (c := k.coding) hle h
  | .bool, _, _, _, h, hle | .int, _, _, _, h, hle | .point _, _, _, _, h, hle | .span, _, _, _, h, hle
  | .str, _, _, _, h, hle | .list _, _, _, _, h, hle | .tuple _, _, _, _, h, hle | .adt .., _, _, _, h, hle
  | .param _, _, _, _, h, hle | .bag _, _, _, _, h, hle | .table .., _, _, _, h, hle | .id, _, _, _, h, hle => Tm.Valid.le h hle
theorem codeds_le (L : Layout) : (ts : List Ty) → {X Y : TermTable} → {c : (codeds L ts).Code} → (codeds L ts).Valid X c →
    X.Le Y → (codeds L ts).Valid Y c
  | [], _, _, _, _, _ => trivial
  | t :: ts, _, _, _, h, hle => ⟨coded_le L t h.1 hle, codeds_le L ts h.2 hle⟩
end
instance (L : Layout) (t : Ty) : Stays (coded L t).Valid := ⟨coded_le L t⟩
instance (L : Layout) (ts : List Ty) : Stays (codeds L ts).Valid := ⟨codeds_le L ts⟩

abbrev CodeIn (L : Layout) (t : Ty) := In (coded L t).Valid
abbrev CodesIn (L : Layout) (ts : List Ty) := In (codeds L ts).Valid

def CodesIn.append {L : Layout} {X : TermTable} : {a b : List Ty} → CodesIn L a X → CodesIn L b X → CodesIn L (a ++ b) X
  | [], _, _, ys => ys
  | _ :: as, _, xs, ys => let r := CodesIn.append (a := as) ⟨xs.val.2, xs.valid.2⟩ ys; ⟨(xs.val.1, r.val), xs.valid.1, r.valid⟩


section
variable {L : Layout} {t : TermTable}

/-- Where a type's codes are terms, they are its sort's. -/
theorem coded_term : {a : Ty} → a.termCoded = true → coded L a = term (L.sort a)
  | .fn .., h => by simp [Ty.termCoded] at h
  | .dsl k _, h => by cases k <;> first | rfl | simp [Ty.termCoded, Dsl.coding] at h
  | .list _, _ | .int, _ | .str, _ | .tuple _, _ | .adt .., _ | .param _, _ | .bag _, _ | .table .., _ | .point _, _
  | .id, _ | .span, _ | .bool, _ => rfl

/-- The term a code is. -/
def CodeIn.term {a : Ty} (h : a.termCoded = true) (c : CodeIn L a t) : TmIn t (L.sort a) :=
  let c := cast (congrArg (fun C : Coded => In C.Valid t) (coded_term h)) c
  ⟨c.val.id, c.valid⟩

/-- A term as the code of its type. -/
def CodeIn.ofTerm {a : Ty} (h : a.termCoded = true) (x : TmIn t (L.sort a)) : CodeIn L a t :=
  cast (congrArg (fun C : Coded => In C.Valid t) (coded_term h).symm) ⟨x.tm, x.valid⟩

@[simp] theorem CodeIn.term_ofTerm {a : Ty} (h : a.termCoded = true) (x : TmIn t (L.sort a)) :
    (CodeIn.ofTerm h x).term h = x := by
  simp [CodeIn.term, CodeIn.ofTerm]; rfl

/-- Whether each type's codes are terms. -/
abbrev termsCoded (ts : List Ty) : Prop := ∀ a ∈ ts, a.termCoded = true

/-- Codes of the items a slot holds. -/
def CodesIn.ofItems : (ts : List Ty) → termsCoded ts → ItemsIn t (ts.map L.sort) → CodesIn L ts t
  | [], _, _ => ⟨(), trivial⟩
  | _ :: ts, h, xs =>
    let x := CodeIn.ofTerm (h _ (.head _)) ⟨xs.items.1.id, xs.valid.1⟩
    let ys := CodesIn.ofItems ts (fun a ha => h a (.tail _ ha)) ⟨xs.items.2, xs.valid.2⟩
    ⟨(x.val, ys.val), x.valid, ys.valid⟩

/-- The codes' terms. -/
def CodesIn.terms : (ts : List Ty) → termsCoded ts → CodesIn L ts t → ArgsIn t
  | [], _, _ => .nil
  | _ :: ts, h, c =>
    let x := CodeIn.term (h _ (.head _)) ⟨c.val.1, c.valid.1⟩
    let xs := CodesIn.terms ts (fun a ha => h a (.tail _ ha)) ⟨c.val.2, c.valid.2⟩
    ⟨⟨_, x.tm⟩ :: xs.args, by
      simp only [TermTable.AllValid, List.mem_cons, forall_eq_or_imp]; exact ⟨x.valid, xs.valid⟩⟩

/-- `x`'s fields from the `j`th on, of the types `ts`. -/
def selItems (d k : Nat) : {t : TermTable} → TmIn t (.dt d) → (ts : List Ty) → Nat → Build t (ItemsIn · (ts.map L.sort))
  | _, _, [], _ => .pure ⟨(), trivial⟩
  | _, x, _ :: ts, j => (G.sel d k j x).bind fun h a => (selItems d k (x.lift h) ts (j + 1)).bind fun h' xs =>
      .pure ⟨(a.tm, xs.items), a.valid.le h', xs.valid⟩

def lookupVar : {Γ : List Ty} → {a : Ty} → Var Γ a → CodesIn L Γ t → CodeIn L a t
  | _ :: _, _, .here, σ => ⟨σ.val.1, σ.valid.1⟩
  | _ :: _, _, .there v, σ => lookupVar v ⟨σ.val.2, σ.valid.2⟩
end

/-- `k` where `p` holds, else the gap `r`. -/
@[inline] def needs {t : TermTable} {F : TermTable → Type} (p : Prop) [Decidable p] (r : EncodeGap) (k : p → BuildE t F) : BuildE t F :=
  if h : p then k h else .pure (.error r)

theorem _root_.Tazuna.Smt.BuildE.KeepsOk.needs {t : TermTable} {F : TermTable → Type} {p : Prop} [Decidable p] {r : EncodeGap} {k : p → BuildE t F}
    {Q : {u : TermTable} → TermTable → F u → Prop} (h : ∀ hp, KeepsOk (k hp) Q) : KeepsOk (needs p r k) Q := by
  unfold Tazuna.Smt.needs; split
  · exact h _
  · exact fun _ _ _ h => nomatch h

/-- A code and the condition under which it stands for its value. -/
abbrev CondIn (L : Layout) (a : Ty) (t : TermTable) := CodeIn L a t × TmIn t .bool

section
variable (L : Layout)

mutual
/-- Whether `p` matches the code, and the codes it binds. -/
def encodePat {a : Ty} {Δ : List Ty} {t : TermTable} : Pat T a Δ → CodeIn L a t → BuildE t fun u => TmIn u .bool × CodesIn L Δ u
  | .wild, _ => ofG ((G.lit true).bind fun _ c => .pure (c, ⟨(), trivial⟩))
  | .bind, s => ofG ((G.lit true).bind fun h c => .pure (c, ⟨(s.val, ()), (s.lift h).valid, trivial⟩))
  | .int n, s => ofG ((G.int n).bind fun h x => (G.eq (TmIn.lift ⟨s.val.id, s.valid⟩ h) x).bind fun _ c => .pure (c, ⟨(), trivial⟩))
  | .str lit, s => ofG ((G.str lit).bind fun h x => (G.eq (TmIn.lift ⟨s.val.id, s.valid⟩ h) x).bind fun _ c => .pure (c, ⟨(), trivial⟩))
  | .bool b, s => ofG ((if b then .pure ⟨s.val.id, s.valid⟩ else G.not ⟨s.val.id, s.valid⟩).bind fun _ c => .pure (c, ⟨(), trivial⟩))
  | @Pat.tuple _ ts _ ps, s =>
    look (Found.of L T (.tuple ts)) fun F _ =>
    bindE (ofG (selItems F.d 0 (F.viewT ⟨s.val.id, s.valid⟩) ts 0)) fun _ xs =>
    needs (termsCoded ts) (.unencodable (.function (.tuple ts))) fun h => encodePats ps (.ofItems ts h xs)
  | @Pat.ctor _ i args _ v ps, s =>
    look (Found.of L T (.adt i args)) fun F _ =>
    let a := (TypeDecl.altsAt T i args).get v
    let x := F.viewT ⟨s.val.id, s.valid⟩
    bindE (ofG (selItems F.d v x a.tys 0)) fun h1 xs =>
    needs (termsCoded a.tys) (.unencodable (.function (.tuple a.tys))) fun h =>
    bindE (encodePats ps (.ofItems a.tys h xs)) fun h2 r => ofG ((G.is F.d v (x.lift (by le_chain))).bind fun h3 c =>
      (G.andT c (r.1.lift h3)).bind fun h4 m => .pure (m, r.2.lift (by le_chain)))
  | .as p, s => bindE (encodePat p s) fun h r => .pure (.ok (r.1, CodesIn.append r.2 ⟨(s.val, ()), (s.lift h).valid, trivial⟩))
def encodePats {ts Δ : List Ty} {t : TermTable} : Pats T ts Δ → CodesIn L ts t → BuildE t fun u => TmIn u .bool × CodesIn L Δ u
  | .nil, _ => ofG ((G.lit true).bind fun _ c => .pure (c, ⟨(), trivial⟩))
  | .cons p ps, s =>
    bindE (encodePat p ⟨s.val.1, s.valid.1⟩) fun h1 r1 =>
    bindE (encodePats ps (In.lift ⟨s.val.2, s.valid.2⟩ h1)) fun h2 r2 =>
    ofG ((G.andT (r1.1.lift h2) r2.1).bind fun h3 m => .pure (m, CodesIn.append (r1.2.lift (by le_chain)) (r2.2.lift h3)))
end
end
end Tazuna.Smt
