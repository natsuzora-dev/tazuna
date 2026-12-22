import Tazuna.Smt.Encode.Codes

/-! What a code stands for. -/

namespace Tazuna.Smt

open Tazuna.Ir GrownE
variable {T : TypeTable}

section
variable (M : SolverModel) (L : Layout)

mutual
/-- A code stands for a value in `X`: a term's value there is related to it; a function's code, run in any table after
`X`, turns codes of arguments into the code of the result, where the condition it builds holds. -/
def Rel (X : TermTable) : (t : Ty) → t.den T → (coded L t).Code → Prop
  | .fn ps r, f, sf => ∃ h : sf.ok X, ∀ (u : TermTable) (hu : X.Le u) (xs : CodesIn L ps u),
      KeepsOk (sf.run (sf.keep h hu) xs) fun Y o => ∀ a, Rels u ps a xs.val → Y.Holds M o.2.tm → Rel Y r (f a) o.1.val
  | .dsl k a, x, s => DslRel X M L k a x s
  | .list t, x, s => Tm.Valid X s ∧ RelV L (.list t) x (X.den M s.id)
  | .int, x, s => Tm.Valid X s ∧ RelV (T := T) L .int x (X.den M s.id)
  | .span, x, s => Tm.Valid X s ∧ RelV (T := T) L .span x (X.den M s.id)
  | .str, x, s => Tm.Valid X s ∧ RelV L .str x (X.den M s.id)
  | .bool, x, s => Tm.Valid X s ∧ RelV L .bool x (X.den M s.id)
  | .tuple ts, x, s => Tm.Valid X s ∧ RelV L (.tuple ts) x (X.den M s.id)
  | .adt i a, x, s => Tm.Valid X s ∧ RelV L (.adt i a) x (X.den M s.id)
  | .param k, x, s => Tm.Valid X s ∧ RelV L (.param k) x (X.den M s.id)
  | .bag t, x, s => Tm.Valid X s ∧ RelV L (.bag t) x (X.den M s.id)
  | .table k v, x, s => Tm.Valid X s ∧ RelV L (.table k v) x (X.den M s.id)
  | .point u, x, s => Tm.Valid X s ∧ RelV L (.point u) x (X.den M s.id)
  | .id, x, s => Tm.Valid X s ∧ RelV L .id x (X.den M s.id)
def Rels (X : TermTable) : (ts : List Ty) → Ty.dens T ts → (codeds L ts).Code → Prop
  | [], _, _ => True
  | t :: ts, (x, xs), (s, ss) => Rel X t x s ∧ Rels X ts xs ss
end

mutual
/-- As `Rel`, at functions: the condition one builds holds exactly where the call fits. -/
def FRel (X : TermTable) : (t : Ty) → t.den T → Fitting T t → (coded L t).Code → Prop
  | .fn ps r, f, φ, sf => ∃ h : sf.ok X, ∀ (u : TermTable) (hu : X.Le u) (xs : CodesIn L ps u),
      KeepsOk (sf.run (sf.keep h hu) xs) fun Y o => ∀ a φs, Rels M L u ps a xs.val → FRels u ps a φs xs.val →
        (Y.Holds M o.2.tm ↔ (φ a φs).1) ∧ (Y.Holds M o.2.tm → FRel Y r (f a) (φ a φs).2 o.1.val)
  | .dsl _ _, _, _, _ | .list _, _, _, _ | .int, _, _, _ | .str, _, _, _ | .tuple _, _, _, _ | .adt .., _, _, _
  | .param _, _, _, _ | .bag _, _, _, _ | .table .., _, _, _ | .point _, _, _, _ | .id, _, _, _ | .span, _, _, _
  | .bool, _, _, _ => True
def FRels (X : TermTable) : (ts : List Ty) → Ty.dens T ts → Fittings T ts → (codeds L ts).Code → Prop
  | [], _, _, _ => True
  | t :: ts, (x, xs), (φ, φs), (s, ss) => FRel X t x φ s ∧ FRels X ts xs φs ss
end
end

variable {M : SolverModel} {L : Layout} {t X Y : TermTable}

mutual
theorem Rel.le (h : X.Le Y) : {a : Ty} → {x : a.den T} → {c : (coded L a).Code} → Rel M L X a x c → Rel M L Y a x c
  | .fn _ _, _, _, ⟨o, hf⟩ => ⟨FnCode.keep _ o h, fun u hu => hf u (by le_chain)⟩
  | .dsl _ _, _, _, r => dslRel_le h r
  | .list _, _, _, r | .int, _, _, r | .span, _, _, r | .str, _, _, r | .bool, _, _, r | .tuple _, _, _, r
  | .adt .., _, _, r | .param _, _, _, r | .bag _, _, _, r | .table .., _, _, r | .point _, _, _, r | .id, _, _, r =>
    ⟨r.1.le h, by rw [TermTable.den_le h M r.1.1]; exact r.2⟩
theorem Rels.le (h : X.Le Y) : {ts : List Ty} → {x : Ty.dens T ts} → {c : (codeds L ts).Code} →
    Rels M L X ts x c → Rels M L Y ts x c
  | [], _, _, _ => trivial
  | _ :: _, _, _, ⟨a, b⟩ => ⟨a.le h, b.le h⟩
end

theorem FRel.le (h : X.Le Y) : {a : Ty} → {x : a.den T} → {φ : Fitting T a} → {c : (coded L a).Code} →
    FRel M L X a x φ c → FRel M L Y a x φ c
  | .fn _ _, _, _, _, ⟨o, hf⟩ => ⟨FnCode.keep _ o h, fun u hu => hf u (by le_chain)⟩
  | .dsl _ _, _, _, _, r | .list _, _, _, _, r | .int, _, _, _, r | .span, _, _, _, r | .str, _, _, _, r
  | .bool, _, _, _, r | .tuple _, _, _, _, r | .adt .., _, _, _, r | .param _, _, _, _, r | .bag _, _, _, _, r
  | .table .., _, _, _, r | .point _, _, _, _, r | .id, _, _, _, r => r
theorem FRels.le (h : X.Le Y) : {ts : List Ty} → {x : Ty.dens T ts} → {φ : Fittings T ts} → {c : (codeds L ts).Code} →
    FRels M L X ts x φ c → FRels M L Y ts x φ c
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, _, ⟨a, b⟩ => ⟨a.le h, b.le h⟩

theorem frel_of_notFn : {a : Ty} → a.isFn = false → (x : a.den T) → (φ : Fitting T a) → (c : (coded L a).Code) → FRel M L X a x φ c
  | .fn .., h, _, _, _ => nomatch h
  | .dsl _ _, _, _, _, _ | .list _, _, _, _, _ | .int, _, _, _, _ | .str, _, _, _, _ | .tuple _, _, _, _, _
  | .adt .., _, _, _, _ | .param _, _, _, _, _ | .bag _, _, _, _, _ | .table .., _, _, _, _ | .point _, _, _, _, _
  | .id, _, _, _, _ | .span, _, _, _, _ | .bool, _, _, _, _ => trivial

theorem frels_of_notFn : {ts : List Ty} → (∀ a ∈ ts, a.isFn = false) → (xs : Ty.dens T ts) → (φs : Fittings T ts) →
    (cs : (codeds L ts).Code) → FRels M L X ts xs φs cs
  | [], _, _, _, _ => trivial
  | _ :: _, h, (x, xs), (φ, φs), (s, ss) =>
    ⟨frel_of_notFn (h _ (.head _)) x φ s, frels_of_notFn (fun a ha => h a (.tail _ ha)) xs φs ss⟩

theorem rels_append : {a b : List Ty} → {x : Ty.dens T a} → {y : Ty.dens T b} → {xs : CodesIn L a t} →
    {ys : CodesIn L b t} → Rels M L X a x xs.val → Rels M L X b y ys.val → Rels M L X (a ++ b) (Dens.append x y) (xs.append ys).val
  | [], _, _, _, _, _, _, h => h
  | _ :: as, _, _, _, xs, _, ⟨h, h'⟩, hy => ⟨h, rels_append (a := as) (xs := ⟨xs.val.2, xs.valid.2⟩) h' hy⟩

theorem frels_append : {a b : List Ty} → {x : Ty.dens T a} → {y : Ty.dens T b} → {φ : Fittings T a} → {ψ : Fittings T b} →
    {xs : CodesIn L a t} → {ys : CodesIn L b t} → FRels M L X a x φ xs.val → FRels M L X b y ψ ys.val →
    FRels M L X (a ++ b) (Dens.append x y) (Fittings.append φ ψ) (xs.append ys).val
  | [], _, _, _, _, _, _, _, _, h => h
  | _ :: as, _, _, _, _, _, xs, _, ⟨h, h'⟩, hy =>
    ⟨h, frels_append (a := as) (xs := ⟨xs.val.2, xs.valid.2⟩) h' hy⟩

theorem _root_.Tazuna.Ir.Ty.notFn_of_termCoded : {a : Ty} → a.termCoded = true → a.isFn = false
  | .fn .., h => by simp [Ty.termCoded] at h
  | .dsl _ _, _ | .list _, _ | .int, _ | .str, _ | .tuple _, _ | .adt .., _ | .param _, _ | .bag _, _ | .table .., _
  | .point _, _ | .id, _ | .span, _ | .bool, _ => rfl

/-- Where codes are terms, a code stands for what its term's value is related to. -/
theorem rel_term : {a : Ty} → (h : a.termCoded = true) → (v : a.den T) → {c : CodeIn L a t} → t.Le X →
    (Rel M L X a v c.val ↔ RelV L a v (X.den M (c.term h).id))
  | .fn .., h, _, _, _ => by simp [Ty.termCoded] at h
  | .dsl k _, h, _, c, hX => by
    have hv := DslCoding.Valid.le (c := k.coding) hX c.valid
    simp only [RelV, RelWith_dsl]
    cases k <;> first
      | exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
      | exact ⟨fun h => h.elim, fun h => h.elim⟩
      | exact absurd h (by simp [Ty.termCoded, Dsl.coding])
  | .list _, _, _, c, hX | .int, _, _, c, hX | .str, _, _, c, hX | .tuple _, _, _, c, hX | .adt .., _, _, c, hX
  | .param _, _, _, c, hX | .bag _, _, _, c, hX | .table .., _, _, c, hX | .point _, _, _, c, hX | .id, _, _, c, hX
  | .span, _, _, c, hX | .bool, _, _, c, hX => by
    rw [Rel]; exact ⟨fun h => h.2, fun h => ⟨Tm.Valid.le c.valid hX, h⟩⟩

theorem rel_ofTerm {a : Ty} {h : a.termCoded = true} {v : a.den T} {x : TmIn t (L.sort a)} (hX : t.Le X) :
    Rel M L X a v (CodeIn.ofTerm h x).val ↔ RelV L a v (X.den M x.id) := by
  rw [rel_term h v hX, CodeIn.term_ofTerm]

theorem rels_ofItems : {ts : List Ty} → {h : termsCoded ts} → {vs : Ty.dens T ts} → {xs : ItemsIn t (ts.map L.sort)} →
    t.Le X → RelVs L ts vs (xs.items.dens X M) → Rels M L X ts vs (CodesIn.ofItems ts h xs).val
  | [], _, _, _, _, _ => trivial
  | _ :: _, _, (_, _), _, hX, hr => by
    obtain ⟨_, _, e, h1, h2⟩ := hr
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    exact ⟨(rel_ofTerm hX).2 h1, rels_ofItems hX h2⟩

theorem rels_terms : {ts : List Ty} → {h : termsCoded ts} → {vs : Ty.dens T ts} → {c : CodesIn L ts t} → t.Le X →
    Rels M L X ts vs c.val → RelVs L ts vs (X.dens M (c.terms ts h).args)
  | [], _, _, _, _, _ => rfl
  | _ :: _, h, (_, _), c, hX, ⟨h1, h2⟩ =>
    ⟨_, _, rfl, (rel_term (h _ (.head _)) _ (c := ⟨c.val.1, c.valid.1⟩) hX).1 h1,
      rels_terms (h := fun a ha => h a (.tail _ ha)) (c := ⟨c.val.2, c.valid.2⟩) hX h2⟩

theorem lookupVar_rel : {Γ : List Ty} → {a : Ty} → (v : Var Γ a) → {ρ : Ty.dens T Γ} → {σ : CodesIn L Γ t} →
    Rels M L X Γ ρ σ.val → Rel M L X a (v.get ρ) (lookupVar v σ).val
  | _ :: _, _, .here, _, _, h => h.1
  | _ :: _, _, .there v, _, σ, h => lookupVar_rel v (σ := ⟨σ.val.2, σ.valid.2⟩) h.2

theorem lookupVar_frel : {Γ : List Ty} → {a : Ty} → (v : Var Γ a) → {ρ : Ty.dens T Γ} → {φ : Fittings T Γ} → {σ : CodesIn L Γ t} →
    FRels M L X Γ ρ φ σ.val → FRel M L X a (v.get ρ) (v.ft φ) (lookupVar v σ).val
  | _ :: _, _, .here, _, _, _, h => h.1
  | _ :: _, _, .there v, _, _, σ, h => lookupVar_frel v (σ := ⟨σ.val.2, σ.valid.2⟩) h.2
end Tazuna.Smt
