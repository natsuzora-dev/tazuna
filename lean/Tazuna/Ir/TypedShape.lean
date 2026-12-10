import Tazuna.Ir.Resolve
import Tazuna.Ir.Typed

/-! What inference leaves the elaborator of each constructor pattern and record update: one entry per field of the
variant, as the declaration names them. The facts read no type and no reference, so settling the types and resolving
the references keep them. -/

namespace Tazuna.Ir.Typed

/-- The fields of the variant named `variant` of the declaration named `type`, found by name as inference finds them. -/
def ctorFields (T : List TypeDecl) (type variant : String) : Option (List (Field Ty)) :=
  (T.find? (·.name == type)).bind fun d => (d.variants.find? (·.name == variant)).map (·.fields)

/-- The fields of the one variant of the declaration named `type`. -/
def recordFields (T : List TypeDecl) (type : String) : Option (List (Field Ty)) :=
  (T.find? (·.name == type)).bind fun d => match d.variants with
    | [v] => some v.fields
    | _ => none

section
variable (T : List TypeDecl)

mutual
/-- Each constructor pattern of a declared type has one pattern per field of its variant. -/
def Pat.Shaped : Pat → Prop
  | .mk _ node => PatNode.Shaped node
def PatNode.Shaped : PatNode → Prop
  | .discard | .var _ | .int _ | .str _ => True
  | .tuple items => Pat.Shapeds items
  | .ctor type variant args =>
    (type ≠ Elab.boolDecl.name → ∃ fs, ctorFields T type variant = some fs ∧ args.length = fs.length) ∧
      Pat.Shapeds args
  | .as p _ => Pat.Shaped p
def Pat.Shapeds : List Pat → Prop
  | [] => True
  | p :: ps => Pat.Shaped p ∧ Pat.Shapeds ps
end

variable {T} in
theorem Pat.shapeds_iff : {ps : List Pat} → Pat.Shapeds T ps ↔ ∀ p ∈ ps, Pat.Shaped T p
  | [] => by simp [Pat.Shapeds]
  | p :: ps => by simp [Pat.Shapeds, Pat.shapeds_iff (ps := ps)]

variable {γ τ : Type}

mutual
/-- Each pattern the expression holds is `Pat.Shaped`, and each record update has one entry per field. -/
def Expr.Shaped : Expr γ τ → Prop
  | .mk _ node => Node.Shaped node
def Node.Shaped : Node γ τ → Prop
  | .int _ | .str _ | .var _ | .global .. => True
  | .ctor _ _ _ args | .tuple args | .list _ args => Expr.Shapeds args
  | .call f args => Expr.Shaped f ∧ Expr.Shapeds args
  | .field e _ | .index e _ | .un _ e | .lam _ e => Expr.Shaped e
  | .update type _ r fs =>
    (∃ fields, recordFields T type = some fields ∧ fs.length = fields.length) ∧ Expr.Shaped r ∧ Expr.ShapedOpts fs
  | .block stmts => Stmt.Shapeds stmts
  | .case ss _ cs => Expr.Shapeds ss ∧ Clause.Shapeds cs
  | .bin _ l r => Expr.Shaped l ∧ Expr.Shaped r
def Expr.Shapeds : List (Expr γ τ) → Prop
  | [] => True
  | e :: es => Expr.Shaped e ∧ Expr.Shapeds es
def Expr.ShapedOpts : List (Option (Expr γ τ)) → Prop
  | [] => True
  | none :: es => Expr.ShapedOpts es
  | some e :: es => Expr.Shaped e ∧ Expr.ShapedOpts es
def Stmt.Shapeds : List (Stmt γ τ) → Prop
  | [] => True
  | .let_ _ p v :: ss => Pat.Shaped T p ∧ Expr.Shaped v ∧ Stmt.Shapeds ss
  | .expr v :: ss => Expr.Shaped v ∧ Stmt.Shapeds ss
def Clause.Shapeds : List (Clause γ τ) → Prop
  | [] => True
  | .mk alts none b :: cs => (∀ alt ∈ alts, Pat.Shapeds T alt) ∧ Expr.Shaped b ∧ Clause.Shapeds cs
  | .mk alts (some g) b :: cs => (∀ alt ∈ alts, Pat.Shapeds T alt) ∧ Expr.Shaped g ∧ Expr.Shaped b ∧ Clause.Shapeds cs
end

variable {T} in
theorem Expr.shapeds_iff : {es : List (Expr γ τ)} → Expr.Shapeds T es ↔ ∀ e ∈ es, Expr.Shaped T e
  | [] => by simp [Expr.Shapeds]
  | e :: es => by simp [Expr.Shapeds, Expr.shapeds_iff (es := es)]

variable {T} in
theorem Expr.shapedOpts_of : {es : List (Option (Expr γ τ))} → (∀ e, some e ∈ es → Expr.Shaped T e) →
    Expr.ShapedOpts T es
  | [], _ => trivial
  | none :: es, h => Expr.shapedOpts_of (es := es) fun e he => h e (List.mem_cons_of_mem _ he)
  | some e :: es, h => ⟨h e List.mem_cons_self, Expr.shapedOpts_of (es := es) fun e he => h e (List.mem_cons_of_mem _ he)⟩

variable {T} in
theorem Stmt.shapeds_append : {a b : List (Stmt γ τ)} → Stmt.Shapeds T a → Stmt.Shapeds T b → Stmt.Shapeds T (a ++ b)
  | [], _, _, hb => hb
  | .let_ _ _ _ :: a, _, ha, hb => ⟨ha.1, ha.2.1, Stmt.shapeds_append (a := a) ha.2.2 hb⟩
  | .expr _ :: a, _, ha, hb => ⟨ha.1, Stmt.shapeds_append (a := a) ha.2 hb⟩

end

theorem Expr.length_mapRefOpts {γ δ τ : Type} (f : γ → δ) :
    (es : List (Option (Expr γ τ))) → (Expr.mapRefOpts f es).length = es.length
  | [] => rfl
  | none :: es => by simp [Expr.mapRefOpts, Expr.length_mapRefOpts f es]
  | some _ :: es => by simp [Expr.mapRefOpts, Expr.length_mapRefOpts f es]

theorem Expr.length_mapOpts {γ τ σ : Type} (f : τ → σ) :
    (es : List (Option (Expr γ τ))) → (Expr.mapOpts f es).length = es.length
  | [] => rfl
  | none :: es => by simp [Expr.mapOpts, Expr.length_mapOpts f es]
  | some _ :: es => by simp [Expr.mapOpts, Expr.length_mapOpts f es]

section
variable {T : List TypeDecl} {γ δ τ : Type} (f : γ → δ)

mutual
theorem Expr.shaped_mapRefs : (e : Expr γ τ) → (e.mapRefs f).Shaped T ↔ e.Shaped T
  | .mk _ node => Node.shaped_mapRefs node
theorem Node.shaped_mapRefs : (n : Node γ τ) → (n.mapRefs f).Shaped T ↔ n.Shaped T
  | .int _ | .str _ | .var _ | .global .. => Iff.rfl
  | .ctor _ _ _ args | .tuple args | .list _ args => Expr.shapeds_mapRefs args
  | .call g args => and_congr (Expr.shaped_mapRefs g) (Expr.shapeds_mapRefs args)
  | .field e _ | .index e _ | .un _ e | .lam _ e => Expr.shaped_mapRefs e
  | .update _ _ r fs => by
    simp only [Node.mapRefs, Node.Shaped, Expr.length_mapRefOpts]
    exact and_congr Iff.rfl (and_congr (Expr.shaped_mapRefs r) (Expr.shapedOpts_mapRefs fs))
  | .block stmts => Stmt.shapeds_mapRefs stmts
  | .case ss _ cs => and_congr (Expr.shapeds_mapRefs ss) (Clause.shapeds_mapRefs cs)
  | .bin _ l r => and_congr (Expr.shaped_mapRefs l) (Expr.shaped_mapRefs r)
theorem Expr.shapeds_mapRefs : (es : List (Expr γ τ)) → Expr.Shapeds T (Expr.mapRefss f es) ↔ Expr.Shapeds T es
  | [] => Iff.rfl
  | e :: es => and_congr (Expr.shaped_mapRefs e) (Expr.shapeds_mapRefs es)
theorem Expr.shapedOpts_mapRefs : (es : List (Option (Expr γ τ))) →
    Expr.ShapedOpts T (Expr.mapRefOpts f es) ↔ Expr.ShapedOpts T es
  | [] => Iff.rfl
  | none :: es => Expr.shapedOpts_mapRefs es
  | some e :: es => and_congr (Expr.shaped_mapRefs e) (Expr.shapedOpts_mapRefs es)
theorem Stmt.shapeds_mapRefs : (ss : List (Stmt γ τ)) → Stmt.Shapeds T (Stmt.mapRefss f ss) ↔ Stmt.Shapeds T ss
  | [] => Iff.rfl
  | .let_ _ _ v :: ss => and_congr Iff.rfl (and_congr (Expr.shaped_mapRefs v) (Stmt.shapeds_mapRefs ss))
  | .expr v :: ss => and_congr (Expr.shaped_mapRefs v) (Stmt.shapeds_mapRefs ss)
theorem Clause.shapeds_mapRefs : (cs : List (Clause γ τ)) →
    Clause.Shapeds T (Clause.mapRefss f cs) ↔ Clause.Shapeds T cs
  | [] => Iff.rfl
  | .mk _ none b :: cs => and_congr Iff.rfl (and_congr (Expr.shaped_mapRefs b) (Clause.shapeds_mapRefs cs))
  | .mk _ (some g) b :: cs =>
    and_congr Iff.rfl (and_congr (Expr.shaped_mapRefs g) (and_congr (Expr.shaped_mapRefs b) (Clause.shapeds_mapRefs cs)))
end

end

section
variable {T : List TypeDecl} {γ τ σ : Type} (f : τ → σ)

mutual
theorem Expr.shaped_map : (e : Expr γ τ) → (e.map f).Shaped T ↔ e.Shaped T
  | .mk _ node => Node.shaped_map node
theorem Node.shaped_map : (n : Node γ τ) → (n.map f).Shaped T ↔ n.Shaped T
  | .int _ | .str _ | .var _ | .global .. => Iff.rfl
  | .ctor _ _ _ args | .tuple args | .list _ args => Expr.shapeds_map args
  | .call g args => and_congr (Expr.shaped_map g) (Expr.shapeds_map args)
  | .field e _ | .index e _ | .un _ e | .lam _ e => Expr.shaped_map e
  | .update _ _ r fs => by
    simp only [Node.map, Node.Shaped, Expr.length_mapOpts]
    exact and_congr Iff.rfl (and_congr (Expr.shaped_map r) (Expr.shapedOpts_map fs))
  | .block stmts => Stmt.shapeds_map stmts
  | .case ss _ cs => and_congr (Expr.shapeds_map ss) (Clause.shapeds_map cs)
  | .bin _ l r => and_congr (Expr.shaped_map l) (Expr.shaped_map r)
theorem Expr.shapeds_map : (es : List (Expr γ τ)) → Expr.Shapeds T (Expr.maps f es) ↔ Expr.Shapeds T es
  | [] => Iff.rfl
  | e :: es => and_congr (Expr.shaped_map e) (Expr.shapeds_map es)
theorem Expr.shapedOpts_map : (es : List (Option (Expr γ τ))) → Expr.ShapedOpts T (Expr.mapOpts f es) ↔ Expr.ShapedOpts T es
  | [] => Iff.rfl
  | none :: es => Expr.shapedOpts_map es
  | some e :: es => and_congr (Expr.shaped_map e) (Expr.shapedOpts_map es)
theorem Stmt.shapeds_map : (ss : List (Stmt γ τ)) → Stmt.Shapeds T (Stmt.maps f ss) ↔ Stmt.Shapeds T ss
  | [] => Iff.rfl
  | .let_ _ _ v :: ss => and_congr Iff.rfl (and_congr (Expr.shaped_map v) (Stmt.shapeds_map ss))
  | .expr v :: ss => and_congr (Expr.shaped_map v) (Stmt.shapeds_map ss)
theorem Clause.shapeds_map : (cs : List (Clause γ τ)) → Clause.Shapeds T (Clause.maps f cs) ↔ Clause.Shapeds T cs
  | [] => Iff.rfl
  | .mk _ none b :: cs => and_congr Iff.rfl (and_congr (Expr.shaped_map b) (Clause.shapeds_map cs))
  | .mk _ (some g) b :: cs =>
    and_congr Iff.rfl (and_congr (Expr.shaped_map g) (and_congr (Expr.shaped_map b) (Clause.shapeds_map cs)))
end

end


section
variable {γ δ ε τ : Type} (f : γ → δ) (h : δ → ε)

mutual
theorem Expr.mapRefs_mapRefs : (e : Expr γ τ) → (e.mapRefs f).mapRefs h = e.mapRefs (h ∘ f)
  | .mk _ node => by simp only [Expr.mapRefs]; rw [Node.mapRefs_mapRefs node]
theorem Node.mapRefs_mapRefs : (n : Node γ τ) → (n.mapRefs f).mapRefs h = n.mapRefs (h ∘ f)
  | .int _ | .str _ | .var _ | .global .. => rfl
  | .ctor _ _ _ args => by simp only [Node.mapRefs]; rw [Expr.mapRefss_mapRefss args]
  | .tuple args => by simp only [Node.mapRefs]; rw [Expr.mapRefss_mapRefss args]
  | .list _ args => by simp only [Node.mapRefs]; rw [Expr.mapRefss_mapRefss args]
  | .call g args => by simp only [Node.mapRefs]; rw [Expr.mapRefs_mapRefs g, Expr.mapRefss_mapRefss args]
  | .field e _ => by simp only [Node.mapRefs]; rw [Expr.mapRefs_mapRefs e]
  | .index e _ => by simp only [Node.mapRefs]; rw [Expr.mapRefs_mapRefs e]
  | .un _ e => by simp only [Node.mapRefs]; rw [Expr.mapRefs_mapRefs e]
  | .lam _ e => by simp only [Node.mapRefs]; rw [Expr.mapRefs_mapRefs e]
  | .update _ _ r fs => by simp only [Node.mapRefs]; rw [Expr.mapRefs_mapRefs r, Expr.mapRefOpts_mapRefOpts fs]
  | .block stmts => by simp only [Node.mapRefs]; rw [Stmt.mapRefss_mapRefss stmts]
  | .case ss _ cs => by simp only [Node.mapRefs]; rw [Expr.mapRefss_mapRefss ss, Clause.mapRefss_mapRefss cs]
  | .bin _ l r => by simp only [Node.mapRefs]; rw [Expr.mapRefs_mapRefs l, Expr.mapRefs_mapRefs r]
theorem Expr.mapRefss_mapRefss : (es : List (Expr γ τ)) →
    Expr.mapRefss h (Expr.mapRefss f es) = Expr.mapRefss (h ∘ f) es
  | [] => rfl
  | e :: es => by simp only [Expr.mapRefss]; rw [Expr.mapRefs_mapRefs e, Expr.mapRefss_mapRefss es]
theorem Expr.mapRefOpts_mapRefOpts : (es : List (Option (Expr γ τ))) →
    Expr.mapRefOpts h (Expr.mapRefOpts f es) = Expr.mapRefOpts (h ∘ f) es
  | [] => rfl
  | none :: es => by simp only [Expr.mapRefOpts]; rw [Expr.mapRefOpts_mapRefOpts es]
  | some e :: es => by simp only [Expr.mapRefOpts]; rw [Expr.mapRefs_mapRefs e, Expr.mapRefOpts_mapRefOpts es]
theorem Stmt.mapRefss_mapRefss : (ss : List (Stmt γ τ)) →
    Stmt.mapRefss h (Stmt.mapRefss f ss) = Stmt.mapRefss (h ∘ f) ss
  | [] => rfl
  | .let_ _ _ v :: ss => by simp only [Stmt.mapRefss]; rw [Expr.mapRefs_mapRefs v, Stmt.mapRefss_mapRefss ss]
  | .expr v :: ss => by simp only [Stmt.mapRefss]; rw [Expr.mapRefs_mapRefs v, Stmt.mapRefss_mapRefss ss]
theorem Clause.mapRefss_mapRefss : (cs : List (Clause γ τ)) →
    Clause.mapRefss h (Clause.mapRefss f cs) = Clause.mapRefss (h ∘ f) cs
  | [] => rfl
  | .mk _ none b :: cs => by simp only [Clause.mapRefss]; rw [Expr.mapRefs_mapRefs b, Clause.mapRefss_mapRefss cs]
  | .mk _ (some g) b :: cs => by
    simp only [Clause.mapRefss]; rw [Expr.mapRefs_mapRefs g, Expr.mapRefs_mapRefs b, Clause.mapRefss_mapRefss cs]
end

end

end Tazuna.Ir.Typed
