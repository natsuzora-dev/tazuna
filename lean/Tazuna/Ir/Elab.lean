import Tazuna.Ir.Table
import Tazuna.Ir.Capture
import Tazuna.Ir.TyRel

/-! Elaboration of an inferred body into typed terms. Inference (`Infer`) settled every type and Gleam's surface forms,
so each node here elaborates from its parts:

- `let p = e` followed by the rest of the block matches `e` against `p`, which must match every value. A block that ends
  with `let p = e` has the value of `e`.
- `case a, b { p, q | r, s -> .. }` matches the tuple `#(a, b)`; each alternative is its own clause.
- An argument whose parameter is a kept function (`Closure`, `EffectClosure`) becomes a closure over the data it
  captures. -/

namespace Tazuna.Ir.Elab

open Surface (SurfaceTy At)

abbrev Scope := List (String × Ty)

section
variable {T : List TypeDecl} {g : Bool}

theorem _root_.Tazuna.Ir.Ty.ok_tuple {ts : List Ty} : Ty.Ok T g (.tuple ts) ↔ ∀ u ∈ ts, Ty.Ok T g u := by
  simp only [Ty.Ok, Ty.within_tuple, Ty.effectsOk, Ty.effectsOks_iff, Ty.adtsOk, Ty.adtsOks_iff, Ty.paramsBelow,
    Ty.paramsBelows_iff]
  exact ⟨fun h u hu => ⟨h.1 u hu, h.2.1 u hu, h.2.2.1 u hu, fun hg => h.2.2.2 hg u hu⟩,
    fun h => ⟨fun u hu => (h u hu).1, fun u hu => (h u hu).2.1, fun u hu => (h u hu).2.2.1,
      fun hg u hu => (h u hu).2.2.2 hg⟩⟩

theorem _root_.Tazuna.Ir.Ty.ok_fn {ps : List Ty} {r : Ty} :
    Ty.Ok T g (.fn ps r) ↔ (∀ u ∈ ps, Ty.Ok T g u) ∧ Ty.Ok T g r := by
  simp only [Ty.Ok, Ty.within_fn, Ty.effectsOk, Bool.and_eq_true, Ty.effectsOks_iff, Ty.adtsOk, Ty.adtsOks_iff,
    Ty.paramsBelow, Ty.paramsBelows_iff]
  exact ⟨fun h => ⟨fun u hu => ⟨h.1.1 u hu, h.2.1.1 u hu, h.2.2.1.1 u hu, fun hg => (h.2.2.2 hg).1 u hu⟩,
      h.1.2, h.2.1.2, h.2.2.1.2, fun hg => (h.2.2.2 hg).2⟩,
    fun h => ⟨⟨fun u hu => (h.1 u hu).1, h.2.1⟩, ⟨fun u hu => (h.1 u hu).2.1, h.2.2.1⟩,
      ⟨fun u hu => (h.1 u hu).2.2.1, h.2.2.2.1⟩, fun hg => ⟨fun u hu => (h.1 u hu).2.2.2 hg, h.2.2.2.2 hg⟩⟩⟩

theorem _root_.Tazuna.Ir.Ty.ok_list {t : Ty} : Ty.Ok T g (.list t) ↔ Ty.Ok T g t := by
  simp [Ty.Ok, Ty.effectsOk, Ty.adtsOk, Ty.paramsBelow]

theorem _root_.Tazuna.Ir.Ty.ok_adt {i : Nat} {ts : List Ty} {vs : List (Alt Ty)} (h : Ty.Ok T g (.adt i ts vs)) :
    i < T.length ∧ (∀ u ∈ ts, Ty.Ok T g u) ∧ ∀ a ∈ vs, ∀ u ∈ a.tys, Ty.Ok T g u := by
  have hw := Ty.within_adt.1 h.1
  have he := h.2.1
  have ha := Ty.adtsOk_adt.1 h.2.2.1
  simp only [Ty.effectsOk, Bool.and_eq_true, Ty.effectsOks_iff, Ty.effectsOkss_iff] at he
  have hp : g = true → (∀ u ∈ ts, u.paramsBelow 0 = true) ∧ ∀ a ∈ vs, ∀ u ∈ a.tys, u.paramsBelow 0 = true := fun hg => by
    have := h.2.2.2 hg
    simp only [Ty.paramsBelow, Bool.and_eq_true, Ty.paramsBelows_iff, Ty.paramsBelowss_iff] at this
    exact this
  exact ⟨hw.1, fun u hu => ⟨hw.2.1 u hu, he.1 u hu, ha.2.1 u hu, fun hg => (hp hg).1 u hu⟩,
    fun a ha' u hu => ⟨hw.2.2 a ha' u hu, he.2 a ha' u hu, ha.2.2 a ha' u hu, fun hg => (hp hg).2 a ha' u hu⟩⟩

theorem _root_.Tazuna.Ir.Ty.ok_dsl {k : Dsl} {ts : List Ty} (h : Ty.Ok T g (.dsl k ts)) : ∀ u ∈ ts, Ty.Ok T g u := by
  have hw := Ty.within_dsl.1 h.1
  have he := h.2.1
  have ha := h.2.2.1
  simp only [Ty.effectsOk, Bool.and_eq_true, Ty.effectsOks_iff] at he
  simp only [Ty.adtsOk, Ty.adtsOks_iff] at ha
  exact fun u hu => ⟨hw u hu, he.2 u hu, ha u hu, fun hg => by
    have := h.2.2.2 hg
    simp only [Ty.paramsBelow, Ty.paramsBelows_iff] at this
    exact this u hu⟩

theorem _root_.Tazuna.Ir.Ty.effect_result {ps : List Ty} {r : Ty} (h : Ty.Ok T g (.dsl .effectClosure [.fn ps r])) :
    r.isData = false := by
  have he := h.2.1
  simp only [Ty.effectsOk, Bool.and_eq_true, Bool.or_eq_true] at he
  exact Ty.isData_of_neverData (by simpa [Ty.effectArgs] using he.1)


theorem _root_.Tazuna.Ir.Ty.effect_fn {u : Ty} (h : Ty.Ok T g (.dsl .effectClosure [u])) : u.fn?.isSome = true := by
  have he := h.2.1
  simp only [Ty.effectsOk, Bool.and_eq_true, Bool.or_eq_true] at he
  cases u <;> simp_all [Ty.effectArgs, Ty.fn?]

theorem _root_.Tazuna.Ir.Ty.okD_tuple {ts : List Ty} : Ty.OkD T g (.tuple ts) ↔ ∀ u ∈ ts, Ty.OkD T g u := by
  simp only [Ty.OkD, Ty.ok_tuple, Ty.declOk, Ty.declOks_iff]
  exact ⟨fun h u hu => ⟨h.1 u hu, h.2 u hu⟩, fun h => ⟨fun u hu => (h u hu).1, fun u hu => (h u hu).2⟩⟩

theorem _root_.Tazuna.Ir.Ty.okD_fn {ps : List Ty} {r : Ty} :
    Ty.OkD T g (.fn ps r) ↔ (∀ u ∈ ps, Ty.OkD T g u) ∧ Ty.OkD T g r := by
  simp only [Ty.OkD, Ty.ok_fn, Ty.declOk, Bool.and_eq_true, Ty.declOks_iff]
  exact ⟨fun h => ⟨fun u hu => ⟨h.1.1 u hu, h.2.1 u hu⟩, h.1.2, h.2.2⟩,
    fun h => ⟨⟨fun u hu => (h.1 u hu).1, h.2.1⟩, fun u hu => (h.1 u hu).2, h.2.2⟩⟩

theorem _root_.Tazuna.Ir.Ty.okD_list {t : Ty} : Ty.OkD T g (.list t) ↔ Ty.OkD T g t := by
  simp only [Ty.OkD, Ty.ok_list, Ty.declOk]

theorem _root_.Tazuna.Ir.Ty.okD_dsl {k : Dsl} {ts : List Ty} (h : Ty.OkD T g (.dsl k ts)) : ∀ u ∈ ts, Ty.OkD T g u :=
  fun u hu => ⟨Ty.ok_dsl h.1 u hu, by have := h.2; simp only [Ty.declOk, Ty.declOks_iff] at this; exact this u hu⟩

/-- A field type of a custom type the elaborator builds is one it keeps: the type has its declaration's variants, whose
field types the table keeps. -/
theorem _root_.Tazuna.Ir.Ty.okD_mem (hT : TableOk T) {i : Nat} {ts : List Ty} {vs : List (Alt Ty)}
    (h : Ty.OkD T g (.adt i ts vs)) : ∀ a ∈ vs, ∀ u ∈ a.tys, Ty.OkD T g u := fun a ha u hu =>
  ⟨(Ty.ok_adt h.1).2.2 a ha u hu, Ty.declOk_field hT.paramsOk hT.declFields h.2 a ha u hu⟩

theorem _root_.Tazuna.Ir.Ty.okD_get (hT : TableOk T) {i : Nat} {ts : List Ty} {vs : List (Alt Ty)}
    (h : Ty.OkD T g (.adt i ts vs)) (v : Fin vs.length) : ∀ u ∈ (vs.get v).tys, Ty.OkD T g u :=
  Ty.okD_mem hT h _ (List.get_mem _ _)

end

theorem findIdx?_name_instss (args : List Ty) (vs : List (Alt Ty)) (x : String) :
    (Ty.instss args vs).findIdx? (·.name == x) = vs.findIdx? (·.name == x) := by
  have h : (Ty.instss args vs).map (·.name) = vs.map (·.name) := by
    have := congrArg (List.map Prod.fst) (Ty.instss_shape args vs)
    simpa [List.map_map, Function.comp_def] using this
  have e : ∀ l : List (Alt Ty), l.findIdx? (·.name == x) = (l.map (·.name)).findIdx? (· == x) := fun l => by
    rw [List.findIdx?_map]; rfl
  rw [e, e, h]

theorem instFields_tys (args : List Ty) : (fs : List (Field Ty)) →
    (Ty.instFields args fs).map Field.ty = Ty.insts args (fs.map Field.ty)
  | [] => rfl
  | ⟨_, _⟩ :: fs => by simp [Ty.instFields, Ty.insts, instFields_tys args fs]

theorem getElem_instss_tys (args : List Ty) : (vs : List (Alt Ty)) → (k : Nat) → (h : k < (Ty.instss args vs).length) →
    (h' : k < vs.length) → ((Ty.instss args vs)[k]).tys = Ty.insts args (vs[k]).tys
  | [], _, _, h' => absurd h' (by simp)
  | ⟨_, fs⟩ :: _, 0, _, _ => by simp only [Ty.instss, List.getElem_cons_zero, Alt.tys, instFields_tys]
  | ⟨_, _⟩ :: vs, k + 1, h, h' => by
    simp only [Ty.instss, List.getElem_cons_succ]
    exact getElem_instss_tys args vs k (by simpa [Ty.instss] using h) (by simpa using h')

theorem length_instss (args : List Ty) : (vs : List (Alt Ty)) → (Ty.instss args vs).length = vs.length
  | [] => rfl
  | ⟨_, _⟩ :: vs => by simp [Ty.instss, length_instss args vs]

theorem mem_instss {args : List Ty} : {vs : List (Alt Ty)} → {a : Alt Ty} → a ∈ Ty.instss args vs →
    ∃ w ∈ vs, a = ⟨w.name, Ty.instFields args w.fields⟩
  | [], _, ha => by cases ha
  | ⟨n, fs⟩ :: vs, a, ha => by
    simp only [Ty.instss, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨⟨n, fs⟩, List.mem_cons_self, rfl⟩
    · obtain ⟨w, hw, e⟩ := mem_instss ha; exact ⟨w, List.mem_cons_of_mem _ hw, e⟩

/-- The variant named `x` of a declaration at `as` is found where the declaration's is, with its fields at `as`. -/
theorem alts_variant {d : TypeDecl} {x : String} {v : Alt Ty} (hv : d.variants.find? (·.name == x) = some v)
    (as : List Ty) : ∃ k, (d.alts as).findIdx? (·.name == x) = some k ∧
      ∀ hk : k < (d.alts as).length, ((d.alts as)[k]).tys = Ty.insts as v.tys := by
  obtain ⟨hp, i, hi, rfl, hbefore⟩ := List.find?_eq_some_iff_getElem.1 hv
  have hidx : d.variants.findIdx? (·.name == x) = some i :=
    List.findIdx?_eq_some_iff_getElem.2 ⟨hi, hp, fun j hj => by simpa using hbefore j hj⟩
  exact ⟨i, by unfold TypeDecl.alts; rw [findIdx?_name_instss]; exact hidx, fun hk =>
    getElem_instss_tys as d.variants i hk hi⟩

theorem find_index {T : List TypeDecl} {n : String} {d : TypeDecl} (h : T.find? (·.name == n) = some d) :
    ∃ i : Nat, T[i]? = some d ∧ d.name = n := by
  obtain ⟨hp, i, hi, rfl, -⟩ := List.find?_eq_some_iff_getElem.1 h
  exact ⟨i, List.getElem?_eq_getElem hi, by simpa using hp⟩

/-- The declaration a constructor of a type other than `Bool` names, at its index in the table. -/
theorem found_index {T : List TypeDecl} {type : String} {d : TypeDecl} (hf : Typed.Found T type d)
    (hb : type ≠ boolDecl.name) : ∃ i : Nat, T[i]? = some d ∧ d.name = type := by
  rcases hf with ⟨h, -⟩ | ⟨-, h⟩
  · exact absurd h hb
  · exact find_index h

/-- A constructor of `Bool` is typed `Bool`, and has no fields. -/
theorem bool_variant {T : List TypeDecl} {type variant : String} {targs fs : List SurfaceTy} {t : SurfaceTy}
    (h : Typed.VariantOf T type variant targs t fs) (hb : type = boolDecl.name) : t = .con "Bool" [] ∧ fs = [] := by
  obtain ⟨d, v, hf, hv, hl, rfl, hfs⟩ := h
  rcases hf with ⟨-, rfl⟩ | ⟨hne, -⟩
  · simp only [boolDecl, List.length_nil, List.length_eq_zero_iff] at hl
    subst hl
    have hv' := List.mem_of_find?_eq_some hv
    simp only [boolDecl, List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with rfl | rfl <;> exact ⟨rfl, by simpa [Typed.surfOfs?, Alt.tys] using hfs.symm⟩
  · exact absurd hb hne

/-- The field `label` sits at the same place in every variant of the declaration, at the same type. -/
theorem accessor_fields {d : TypeDecl} {label : String} {k : Nat} {ft : Ty} (h : d.accessor label = some (k, ft)) :
    (∀ w ∈ d.variants, w.tys[k]? = some ft) ∧ d.variants ≠ [] := by
  unfold TypeDecl.accessor at h
  split at h
  · cases h
  · rename_i v vs hvs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨k', -, f, -, h⟩ := h
    split at h
    · rename_i hall
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun w hw => ?_, by rw [hvs]; simp⟩
      have hw' := List.all_eq_true.1 hall w hw
      split at hw'
      · rename_i g hg
        simp only [Bool.and_eq_true] at hw'
        obtain ⟨⟨e⟩, -⟩ := Option.isSome_iff_exists.1 hw'.2
        simp [Alt.tys, hg, e]
      · cases hw'
    · cases h

/-- The field `label` sits at the same place in every variant of a declaration at `as`, at its type there. -/
theorem accessor_alts {d : TypeDecl} {label : String} {k : Nat} {ft : Ty} (h : d.accessor label = some (k, ft))
    (as : List Ty) : (∀ a ∈ d.alts as, a.tys[k]? = some (Ty.inst as ft)) ∧ d.alts as ≠ [] := by
  obtain ⟨hf, hne⟩ := accessor_fields h
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := mem_instss ha
    simp only [Alt.tys, instFields_tys, Ty.getElem?_insts]
    rw [show (w.fields.map Field.ty)[k]? = some ft from hf w hw]
    rfl
  · intro he
    have := congrArg List.length he
    simp only [TypeDecl.alts, length_instss, List.length_nil, List.length_eq_zero_iff] at this
    exact hne this
/-- The text of a type the elaborator builds. -/
abbrev showOk (T : List TypeDecl) {g : Bool} (t : Ty) (h : Ty.OkD T g t) : String := showTy T t h.1.1

def ctx (sc : Scope) : List Ty := sc.map Prod.snd

/-- The first binding whose type holds a function, in a scope that holds one. -/
def firstHoldingFn : (sc : Scope) → Ty.holdsFns (ctx sc) = true → String
  | (n, t) :: sc, h => if ht : t.holdsFn then n else firstHoldingFn sc (by simpa [ctx, Ty.holdsFns, ht] using h)
  | [], h => absurd h (by simp [ctx, Ty.holdsFns])

/-- The first binding whose type is no data, with that type, in a scope that is no data. -/
def firstNonData : (sc : Scope) → Ty.isDatas (ctx sc) = false → {b : String × Ty // b.2 ∈ ctx sc}
  | (n, t) :: sc, h =>
    if ht : t.isData then
      let ⟨b, hb⟩ := firstNonData sc (by simpa [ctx, Ty.isDatas, ht] using h)
      ⟨b, by simp only [ctx, List.map_cons, List.mem_cons] at hb ⊢; exact Or.inr hb⟩
    else ⟨(n, t), by simp [ctx]⟩
  | [], h => absurd h (by simp [ctx, Ty.isDatas])

def lookupVar : (sc : Scope) → String → Option ((t : Ty) × Var (ctx sc) t)
  | [], _ => none
  | (n, t) :: sc, x =>
    if n == x then some ⟨t, .here⟩ else (lookupVar sc x).map fun ⟨u, v⟩ => ⟨u, .there v⟩

theorem ctx_append (a b : Scope) : ctx (a ++ b) = ctx a ++ ctx b := by simp [ctx]

/-- `f` on each of `xs`, which gives as many results. -/
def mapMLen {α β : Type} (f : α → E β) : (xs : List α) → E {ys : List β // ys.length = xs.length}
  | [] => pure ⟨[], rfl⟩
  | x :: xs => do
    let y ← f x
    let ⟨ys, h⟩ ← mapMLen f xs
    pure ⟨y :: ys, by simp [h]⟩

/-- Every type a scope binds is within the type table. -/
abbrev ScopeWithin (T : List TypeDecl) (g : Bool) (sc : Scope) : Prop := ∀ u ∈ ctx sc, Ty.OkD T g u

theorem ScopeWithin.append {T : List TypeDecl} {g : Bool} {a b : Scope} (ha : ScopeWithin T g a) (hb : ScopeWithin T g b) :
    ScopeWithin T g (a ++ b) := fun u hu => by
  rw [ctx_append] at hu
  rcases List.mem_append.1 hu with hu | hu
  · exact ha u hu
  · exact hb u hu

theorem ScopeWithin.cons {T : List TypeDecl} {g : Bool} {x : String} {t : Ty} {sc : Scope} (ht : Ty.OkD T g t)
    (hsc : ScopeWithin T g sc) : ScopeWithin T g ((x, t) :: sc) := fun u hu => by
  simp only [ctx, List.map_cons, List.mem_cons] at hu
  rcases hu with rfl | hu
  · exact ht
  · exact hsc u hu

theorem ctx_zip {ns : List String} {tys : List Ty} (h : tys.length = ns.length) : ctx (ns.zip tys) = tys := by
  simp only [ctx]
  exact List.map_snd_zip (by omega)

theorem lookupVar_isSome : (sc : Scope) → {x : String} → {t : Ty} → sc.lookup x = some t → (lookupVar sc x).isSome
  | [], _, _, h => by cases h
  | (n, u) :: sc, x, t, h => by
    unfold lookupVar
    split
    · rfl
    · rename_i hn
      have hx : (x == n) = false := by
        simp only [beq_iff_eq] at hn; simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => hn h.symm
      simp only [List.lookup, hx] at h
      simpa using lookupVar_isSome sc h

theorem lookupVar_lookup : (sc : Scope) → {x : String} → {t : Ty} → {v : Var (ctx sc) t} →
    lookupVar sc x = some ⟨t, v⟩ → sc.lookup x = some t
  | [], _, _, _, h => by cases h
  | (n, u) :: sc, x, t, v, h => by
    unfold lookupVar at h
    split at h
    · rename_i hn
      simp only [Option.some.injEq] at h
      cases h
      simp only [beq_iff_eq] at hn
      subst hn
      simp [List.lookup]
    · rename_i hn
      obtain ⟨⟨u', v'⟩, h', he⟩ := Option.map_eq_some_iff.1 h
      cases he
      have hx : (x == n) = false := by
        simp only [beq_iff_eq] at hn; simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => hn h.symm
      simp only [List.lookup, hx]
      exact lookupVar_lookup sc h'

section Fits
variable {T : List TypeDecl} {σ : List (String × Ty)}

/-- Each variable the scope binds fits the type inference's scope gives the same name, and the scope binds every
name inference's does. -/
def ScopeFits (T : List TypeDecl) (σ : List (String × Ty)) (sc : Scope) (scS : Typed.Sc) : Prop :=
  (∀ n t tS, sc.lookup n = some t → scS.lookup n = some tS → Fits T σ t tS) ∧
    ∀ n tS, scS.lookup n = some tS → ∃ t, sc.lookup n = some t

/-- The scopes bind the same names in the same order, each type fitting inference's. -/
def ScFits (T : List TypeDecl) (σ : List (String × Ty)) : Scope → Typed.Sc → Prop
  | [], [] => True
  | (n, t) :: sc, (m, s) :: scS => n = m ∧ Fits T σ t s ∧ ScFits T σ sc scS
  | [], _ :: _ | _ :: _, [] => False

theorem ScFits.append : {a : Scope} → {aS : Typed.Sc} → {b : Scope} → {bS : Typed.Sc} → ScFits T σ a aS →
    ScFits T σ b bS → ScFits T σ (a ++ b) (aS ++ bS)
  | [], [], _, _, _, hb => hb
  | (_, _) :: _, (_, _) :: _, _, _, ha, hb => ⟨ha.1, ha.2.1, ScFits.append ha.2.2 hb⟩

theorem ScFits.fits : {Δ : Scope} → {ΔS : Typed.Sc} → {sc : Scope} → {scS : Typed.Sc} → ScFits T σ Δ ΔS →
    ScopeFits T σ sc scS → ScopeFits T σ (Δ ++ sc) (ΔS ++ scS)
  | [], [], _, _, _, h => h
  | (n, t) :: Δ, (m, s) :: ΔS, sc, scS, hd, h => by
    obtain ⟨hnm, hf, hΔ⟩ := hd
    subst hnm
    have ih := ScFits.fits hΔ h
    refine ⟨fun x u uS hx hxS => ?_, fun x uS hxS => ?_⟩
    · by_cases hn : x = n
      · subst hn
        simp only [List.cons_append, List.lookup, beq_self_eq_true, Option.some.injEq] at hx hxS
        subst hx; subst hxS; exact hf
      · have hn' : (x == n) = false := by simpa using hn
        simp only [List.cons_append, List.lookup, hn'] at hx hxS
        exact ih.1 x u uS hx hxS
    · by_cases hn : x = n
      · subst hn; exact ⟨t, by simp⟩
      · have hn' : (x == n) = false := by simpa using hn
        simp only [List.cons_append, List.lookup, hn'] at hxS ⊢
        exact ih.2 x uS hxS

theorem ScopeFits.nil : ScopeFits T σ [] [] := ⟨(fun _ _ _ h => by cases h), (fun _ _ h => by cases h)⟩

/-- A scope that gives each name the binding a fitting scope gives it fits too. -/
theorem ScopeFits.sub {sc sc' : Scope} {scS : Typed.Sc} (hsub : ∀ n, sc'.lookup n = sc.lookup n)
    (h : ScopeFits T σ sc scS) : ScopeFits T σ sc' scS :=
  ⟨fun n t tS ht htS => h.1 n t tS (hsub n ▸ ht) htS, fun n tS htS => (hsub n).symm ▸ h.2 n tS htS⟩

/-- Whether the scopes give each name the same type. -/
def sameBinds (a b : Scope) : Bool :=
  (a.map (·.1) ++ b.map (·.1)).all fun n => match a.lookup n, b.lookup n with
    | some x, some y => (Ty.same x y).isSome
    | none, none => true
    | _, _ => false

theorem lookup_none_of {β : Type} {l : List (String × β)} {n : String} (h : n ∉ l.map (·.1)) : l.lookup n = none := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨m, b⟩ := p
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hm : (n == m) = false := by simpa using h.1
    simp [List.lookup, hm, ih h.2]

theorem sameBinds_lookup {a b : Scope} (h : sameBinds a b = true) (n : String) : a.lookup n = b.lookup n := by
  by_cases hn : n ∈ a.map (·.1) ++ b.map (·.1)
  · have := List.all_eq_true.1 h n hn
    split at this
    · rename_i x y hx hy
      obtain ⟨⟨e⟩, -⟩ := Option.isSome_iff_exists.1 this
      rw [hx, hy, e]
    · rename_i hx hy; rw [hx, hy]
    · cases this
  · simp only [List.mem_append, not_or] at hn
    rw [lookup_none_of hn.1, lookup_none_of hn.2]

theorem ScopeFits.same {Δ Δ' sc : Scope} {scS : Typed.Sc} (h : sameBinds Δ' Δ = true)
    (hf : ScopeFits T σ (Δ ++ sc) scS) : ScopeFits T σ (Δ' ++ sc) scS :=
  ScopeFits.sub (fun n => by rw [List.lookup_append, List.lookup_append, sameBinds_lookup h n]) hf

theorem PatsTy.length : {tsS : List SurfaceTy} → {ps : List Typed.Pat} → {Δ : Typed.Sc} → Typed.PatsTy T tsS ps Δ →
    ps.length = tsS.length
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, _, ⟨_, _, _, h, _⟩ => by simp [PatsTy.length h]

theorem Fitss.tuple {ts : List Ty} {ss : List SurfaceTy} (h : Fits T σ (.tuple ts) (.tuple ss)) : Fitss T σ ts ss := by
  obtain ⟨ts', he, h⟩ := Fits.tuple h
  cases he; exact h

/-- The fields of a variant of a declared type fit what inference writes of them. -/
theorem fields_fit (hT : TableOk T) (hσ : ∀ p ∈ σ, p.2.declOk T = true ∧ p.2.keptFree = true) {i : Nat} {d : TypeDecl}
    (hd : T[i]? = some d) {v : Alt Ty} (hv : v ∈ d.variants) {targs : List SurfaceTy} {as : List Ty}
    (has : targs.mapM (toTy T σ) = .ok as) {fs : List SurfaceTy} (hfs : Typed.surfOfs? T targs v.tys = some fs) :
    Fitss T σ (Ty.insts as v.tys) fs := by
  have hf := hT.fields d (List.mem_of_getElem? hd) v hv
  refine surfFitss_eq hT hσ has (fun t ht => ?_) hfs
  obtain ⟨f, hfm, rfl⟩ := List.mem_map.1 ht
  obtain ⟨h1, -, -, -, h5, h6, h7⟩ := hf f hfm
  exact ⟨h1, h5, h6, h7⟩

/-- A constructor of a declared type that inference typed: the variant is the type's own, and its fields fit what
inference writes of them. -/
theorem variant_fits (hT : TableOk T) (hσ : ∀ p ∈ σ, p.2.declOk T = true ∧ p.2.keptFree = true) {j : Nat}
    {as : List Ty} {vs : List (Alt Ty)} {type variant : String} {targs fs : List SurfaceTy} {tS : SurfaceTy}
    (hb : type ≠ boolDecl.name) (hf : Fits T σ (.adt j as vs) tS) (hvo : Typed.VariantOf T type variant targs tS fs) :
    ∃ k, vs.findIdx? (·.name == variant) = some k ∧ ∀ hk : k < vs.length, Fitss T σ (vs[k]).tys fs := by
  obtain ⟨d, v, hfd, hv, -, rfl, hfs⟩ := hvo
  obtain ⟨i, hdi, -⟩ := found_index hfd hb
  obtain ⟨us, he, hus⟩ := Fits.decl hT hdi hf
  cases he
  obtain ⟨k, hk, htys⟩ := alts_variant hv as
  exact ⟨k, hk, fun hkl => htys hkl ▸ fields_fit hT hσ hdi (List.mem_of_find?_eq_some hv) hus hfs⟩

/-- The field of a declared type that inference read: the type's declaration has it, at a type that fits. -/
theorem field_fits (hT : TableOk T) (hσ : ∀ p ∈ σ, p.2.declOk T = true ∧ p.2.keptFree = true) {j : Nat}
    {as : List Ty} {vs : List (Alt Ty)} {n : String} {targs : List SurfaceTy} (hf : Fits T σ (.adt j as vs) (.con n targs))
    {d : TypeDecl} (hd : T.find? (·.name == n) = some d) : ∃ hj : j < T.length, T[j] = d ∧ ∀ {label k ft s},
      d.accessor label = some (k, ft) → Typed.surfOf? T targs ft = some s → Fits T σ (Ty.inst as ft) s := by
  obtain ⟨i, hdi, rfl⟩ := find_index hd
  obtain ⟨us, he, hus⟩ := Fits.decl hT hdi hf
  cases he
  refine ⟨(List.getElem?_eq_some_iff.1 hdi).1, (List.getElem?_eq_some_iff.1 hdi).2, fun {label k ft s} hacc hs => ?_⟩
  obtain ⟨v, hv, fd, hfd, rfl⟩ := TypeDecl.accessor_mem hacc
  obtain ⟨h1, -, -, -, h5, h6, h7⟩ := hT.fields d (List.mem_of_getElem? hdi) v hv fd hfd
  exact surfFits_eq hT hσ hus h1 h5 h6 h7 hs

end Fits

section FitsBuild
variable {T : List TypeDecl} {σ : List (String × Ty)}

theorem fits_int : Fits T σ .int (.con "Int" []) := Fits.of_toTy (toTy.eq_1 T σ)
theorem fits_str : Fits T σ .str (.con "String" []) := Fits.of_toTy (toTy.eq_2 T σ)
theorem fits_bool : Fits T σ .bool (.con "Bool" []) := Fits.of_toTy (toTy.eq_3 T σ)

theorem fits_fn {ss : List SurfaceTy} {us : List Ty} (hs : ss.mapM (toTy T σ) = .ok us) {r : Ty} {s : SurfaceTy}
    (hr : Fits T σ r s) : Fits T σ (.fn us r) (.fn ss s) := by
  unfold Fits at hr ⊢; rw [toTy_fn, hs, hr]; rfl

theorem fits_list {s : SurfaceTy} {t : Ty} (hs : toTy T σ s = .ok t) : Fits T σ (.list t) (.con "List" [s]) :=
  Fits.of_toTy (by rw [toTy_list, hs]; rfl)

theorem fits_tuple {ts : List Ty} {ss : List SurfaceTy} (h : Fitss T σ ts ss) : Fits T σ (.tuple ts) (.tuple ss) := by
  unfold Fits; rw [toTy_tuple, h.mapM]; rfl

/-- Parameters at the types `toTy` reads fit inference's. -/
theorem scFits_zip : {ps : List (String × SurfaceTy)} → {tys : List Ty} → (ps.map (·.2)).mapM (toTy T σ) = .ok tys →
    ScFits T σ ((ps.map (·.1)).zip tys) ps
  | [], tys, h => by simp [pure, Except.pure] at h; subst h; trivial
  | (n, s) :: ps, tys, h => by
    obtain ⟨u, us, hu, hus, rfl⟩ := List.mapM_except_cons.1 h
    exact ⟨rfl, Fits.of_toTy hu, scFits_zip hus⟩

/-- A record update's type is its one-variant declaration's. -/
theorem record_index {type variant : String} {targs fs : List SurfaceTy} {t : SurfaceTy}
    (h : Typed.RecordOf T type variant targs t fs) : ∃ (i : Nat) (d : TypeDecl) (v : Alt Ty), T[i]? = some d ∧
      d.variants = [v] ∧ t = .con d.name targs ∧ Typed.surfOfs? T targs v.tys = some fs := by
  obtain ⟨d, v, hf, hv, -, -, rfl, hfs⟩ := h
  rcases hf with ⟨-, rfl⟩ | ⟨-, h⟩
  · simp [boolDecl] at hv
  · obtain ⟨i, hdi, -⟩ := find_index h
    exact ⟨i, d, v, hdi, hv, rfl, hfs⟩

end FitsBuild
section Patterns
variable (T : List TypeDecl) (hT : TableOk T) (σ : List (String × Ty))
  (hσ : ∀ p ∈ σ, p.2.declOk T = true ∧ p.2.keptFree = true) {g : Bool}

/-- The pattern on `t`, the scope it binds, which is within the table where `t` is, and that the scope fits each one
inference binds with the pattern. -/
structure PatOut (g : Bool) (t : Ty) (p : Typed.Pat) where
  Δ : Scope
  pat : Pat t (ctx Δ)
  ok : ScopeWithin T g Δ
  fits : ∀ tS ΔS, Fits T σ t tS → Typed.PatTy T tS p ΔS → ScFits T σ Δ ΔS

structure PatsOut (g : Bool) (ts : List Ty) (ps : List Typed.Pat) where
  Δ : Scope
  pat : Pats ts (ctx Δ)
  ok : ScopeWithin T g Δ
  fits : ∀ tsS ΔS, Fitss T σ ts tsS → Typed.PatsTy T tsS ps ΔS → ScFits T σ Δ ΔS

include hT hσ

mutual
def elabPat (t : Ty) (ht : Ty.OkD T g t) :
    (p : Typed.Pat) → (∃ tS Δ, Fits T σ t tS ∧ Typed.PatTy T tS p Δ) → E (PatOut T σ g t p)
  | .mk _ .discard, _ => pure ⟨[], .wild, (fun _ h => by cases h), fun _ ΔS _ h => by
      simp only [Typed.PatTy, Typed.PatNodeTy] at h; subst h; trivial⟩
  | .mk _ (.var n), _ => pure ⟨[(n, t)], .bind, ScopeWithin.cons ht (fun _ h => by cases h), fun tS ΔS hf h => by
      simp only [Typed.PatTy, Typed.PatNodeTy] at h; subst h; exact ⟨rfl, hf, trivial⟩⟩
  | .mk pos (.int text), hp => do
    let some n := Literal.parseInt text | fail pos s!"not a Gleam Int literal: {text}"
    have he : Ty.int = t := by
      obtain ⟨tS, Δ, hf, h, -⟩ := hp
      rw [h] at hf; exact (Fits.int hf).symm
    pure ⟨[], he ▸ .int n, (fun _ h => by cases h), fun _ ΔS _ h => by rw [h.2]; trivial⟩
  | .mk pos (.str text), hp => do
    let s ← strLit pos text
    have he : Ty.str = t := by
      obtain ⟨tS, Δ, hf, h, -⟩ := hp
      rw [h] at hf; exact (Fits.str hf).symm
    pure ⟨[], he ▸ .str s, (fun _ h => by cases h), fun _ ΔS _ h => by rw [h.2]; trivial⟩
  | .mk pos (.tuple items), hp =>
    match hv : t.tuple? with
    | none => absurd hp fun ⟨tS, Δ, hf, ts, he, _⟩ => by
      rw [he] at hf; obtain ⟨us, rfl, -⟩ := Fits.tuple hf; simp [Ty.tuple?] at hv
    | some ts => do
      have he := Ty.eq_of_tuple? hv
      have hp' : ∃ tsS Δ, Fitss T σ ts tsS ∧ Typed.PatsTy T tsS items Δ := by
        obtain ⟨tS, Δ, hf, tsS, rfl, hps⟩ := hp
        rw [he] at hf
        exact ⟨tsS, Δ, Fitss.tuple hf, hps⟩
      have hl : items.length = ts.length := by
        obtain ⟨tsS, Δ, hf, hps⟩ := hp'
        rw [PatsTy.length hps, hf.length]
      let ⟨Δ, ps, hΔ, hfΔ⟩ ← elabPats ts (Ty.okD_tuple.1 (he ▸ ht)) items hp' hl
      pure ⟨Δ, he ▸ .tuple ps, hΔ, fun tS ΔS hf h => by
        obtain ⟨tsS, rfl, hps⟩ := h
        rw [he] at hf
        exact hfΔ tsS ΔS (Fitss.tuple hf) hps⟩
  | .mk _ (.ctor type variant args), hp =>
    if hb : type = boolDecl.name then
      have hb' : ∀ {tS ΔS}, Fits T σ t tS → Typed.PatNodeTy T tS (.ctor type variant args) ΔS → Ty.bool = t ∧ ΔS = [] :=
        fun {tS ΔS} hf ⟨targs, fs, hvo, hps⟩ => by
          obtain ⟨rfl, rfl⟩ := bool_variant hvo hb
          refine ⟨(Fits.bool hf).symm, ?_⟩
          match args, hps with
          | [], hps => exact hps
      have he : Ty.bool = t := by obtain ⟨tS, Δ, hf, h⟩ := hp; exact (hb' hf h).1
      pure ⟨[], he ▸ .bool (variant == "True"), (fun _ h => by cases h), fun _ ΔS hf h => by
        rw [(hb' hf h).2]; trivial⟩
    else
    match hv : t.adt? with
    | none => absurd hp fun ⟨tS, Δ, hf, targs, fs, ⟨d, v, hfd, _, _, htS, _⟩, _⟩ => by
      obtain ⟨i, hdi, rfl⟩ := found_index hfd hb
      rw [htS] at hf
      obtain ⟨us, rfl, -⟩ := Fits.decl hT hdi hf
      simp [Ty.adt?] at hv
    | some (j, as, vs) =>
      have he := Ty.eq_of_adt? hv
      have hfits : ∀ {tS ΔS}, Fits T σ t tS → Typed.PatNodeTy T tS (.ctor type variant args) ΔS →
          ∃ k, vs.findIdx? (·.name == variant) = some k ∧ ∃ fs, Typed.PatsTy T fs args ΔS ∧
            ∀ hk : k < vs.length, Fitss T σ (vs[k]).tys fs := fun {tS ΔS} hf ⟨targs, fs, hvo, hps⟩ => by
        obtain ⟨k, hk, hfs⟩ := variant_fits hT hσ hb (he ▸ hf) hvo
        exact ⟨k, hk, fs, hps, hfs⟩
      match hk : vs.findIdx? (·.name == variant) with
      | none => absurd hp fun ⟨tS, Δ, hf, h⟩ => by obtain ⟨k, hk', -⟩ := hfits hf h; rw [hk] at hk'; cases hk'
      | some k => do
        have hkl : k < vs.length := (List.findIdx?_eq_some_iff_getElem.1 hk).1
        have hp' : ∃ fsS Δ, Fitss T σ (vs.get ⟨k, hkl⟩).tys fsS ∧ Typed.PatsTy T fsS args Δ := by
          obtain ⟨tS, Δ, hf, h⟩ := hp
          obtain ⟨k', hk', fs, hps, hfs⟩ := hfits hf h
          rw [hk] at hk'; cases hk'
          exact ⟨fs, Δ, hfs hkl, hps⟩
        have hl : args.length = (vs.get ⟨k, hkl⟩).tys.length := by
          obtain ⟨fsS, Δ, hf, hps⟩ := hp'
          rw [PatsTy.length hps, hf.length]
        let ⟨Δ, ps, hΔ, hfΔ⟩ ← elabPats (vs.get ⟨k, hkl⟩).tys (Ty.okD_get hT (he ▸ ht) ⟨k, hkl⟩) args hp' hl
        pure ⟨Δ, he ▸ .ctor ⟨k, hkl⟩ ps, hΔ, fun tS ΔS hf h => by
          obtain ⟨k', hk', fs, hps, hfs⟩ := hfits hf h
          rw [hk] at hk'; cases hk'
          exact hfΔ fs ΔS (hfs hkl) hps⟩
  | .mk _ (.as p n), hp => do
    have hp' : ∃ tS Δ, Fits T σ t tS ∧ Typed.PatTy T tS p Δ := by
      obtain ⟨tS, Δ, hf, Δ0, h, -⟩ := hp; exact ⟨tS, Δ0, hf, h⟩
    let ⟨Δ, p', hΔ, hfΔ⟩ ← elabPat t ht p hp'
    pure ⟨Δ ++ [(n, t)], (by simp [ctx] : ctx Δ ++ [t] = ctx (Δ ++ [(n, t)])) ▸ Pat.as p',
      hΔ.append (ScopeWithin.cons ht fun _ h => by cases h), fun tS ΔS hf h => by
        obtain ⟨Δ0, h0, rfl⟩ := h
        exact ScFits.append (hfΔ tS Δ0 hf h0) ⟨rfl, hf, trivial⟩⟩

def elabPats : (ts : List Ty) → (∀ u ∈ ts, Ty.OkD T g u) → (ps : List Typed.Pat) →
    (∃ tsS Δ, Fitss T σ ts tsS ∧ Typed.PatsTy T tsS ps Δ) → ps.length = ts.length → E (PatsOut T σ g ts ps)
  | [], _, [], _, _ => pure ⟨[], .nil, (fun _ h => by cases h), fun tsS ΔS hf h => by
      match tsS, hf, h with
      | [], _, h => simp only [Typed.PatsTy] at h; subst h; trivial⟩
  | t :: ts, hts, p :: ps, hps, hl => do
    have hp1 : ∃ tS Δ, Fits T σ t tS ∧ Typed.PatTy T tS p Δ := by
      obtain ⟨tsS, Δ, hf, h⟩ := hps
      match tsS, hf, h with
      | s :: _, hf, ⟨Δ1, _, h1, _, _⟩ => exact ⟨s, Δ1, hf.1, h1⟩
    have hp2 : ∃ tsS Δ, Fitss T σ ts tsS ∧ Typed.PatsTy T tsS ps Δ := by
      obtain ⟨tsS, Δ, hf, h⟩ := hps
      match tsS, hf, h with
      | _ :: ss, hf, ⟨_, Δ2, _, h2, _⟩ => exact ⟨ss, Δ2, hf.2, h2⟩
    let ⟨Δ, p', hΔ, hfΔ⟩ ← elabPat t (hts t List.mem_cons_self) p hp1
    let ⟨Δ', ps', hΔ', hfΔ'⟩ ← elabPats ts (fun u hu => hts u (List.mem_cons_of_mem _ hu)) ps hp2 (by simpa using hl)
    pure ⟨Δ ++ Δ', (ctx_append Δ Δ').symm ▸ Pats.cons p' ps', hΔ.append hΔ', fun tsS ΔS hf h => by
      match tsS, hf, h with
      | s :: ss, hf, ⟨Δ1, Δ2, h1, h2, he⟩ => rw [he]; exact ScFits.append (hfΔ s Δ1 hf.1 h1) (hfΔ' ss Δ2 hf.2 h2)⟩
  | [], _, _ :: _, _, hl => absurd hl (by simp)
  | _ :: _, _, [], _, hl => absurd hl (by simp)
end

def elabPatTop (pos : At) (t : Ty) (ht : Ty.OkD T g t) (p : Typed.Pat)
    (hp : ∃ tS Δ, Fits T σ t tS ∧ Typed.PatTy T tS p Δ) : E (PatOut T σ g t p) := do
  let r ← elabPat T hT σ hσ t ht p hp
  if let some n := nodup (r.Δ.map (·.1) |>.filter (· != "")) then fail pos s!"pattern binds {n} twice"
  return r

end Patterns

def irrefutable {t : Ty} {Δ : List Ty} (pos : At) (p : Pat t Δ) : E (PLift (Exhaustive t [p.shape])) :=
  match exhaustive? t [p.shape] with
  | some h => pure h
  | none => fail pos "let pattern can fail to match"


/-- The captured variables, each read at its place in the scope. -/
def varsAt {G Γ : List Ty} : (bs : List ((String × Ty) × Nat)) → (∀ b ∈ bs, Γ[b.2]? = some b.1.2) →
    ExprsAt At G Γ (bs.map (·.1.2))
  | [], _ => .nil
  | b :: bs, h => .cons (.var (Var.atIdx Γ b.2 (h b List.mem_cons_self))) (varsAt bs fun b' hb => h b' (List.mem_cons_of_mem _ hb))

theorem varsAt_all {P : Ty → Prop} {G Γ : List Ty} : (bs : List ((String × Ty) × Nat)) →
    (h : ∀ b ∈ bs, Γ[b.2]? = some b.1.2) → (∀ b ∈ bs, P b.1.2) → (varsAt (G := G) bs h).All P
  | [], _, _ => trivial
  | b :: bs, _, hw => ⟨⟨hw b List.mem_cons_self, trivial⟩, varsAt_all bs _ fun b' hb => hw b' (List.mem_cons_of_mem _ hb)⟩

/-- What a body names once the loader elaborated it: a built-in, or a global of `G`. -/
inductive Resolved (G : List Ty) where
  | prim (p : Prim)
  | global (v : AnyVar G)

abbrev RExpr (G : List Ty) := Typed.Expr (Resolved G) SurfaceTy

/-- How a resolved reference is typed at its type arguments: a built-in as inference writes its type, a global at the
type it was elaborated at. -/
def Resolved.Typed (T : List TypeDecl) (σ : List (String × Ty)) {G : List Ty} :
    Resolved G → List SurfaceTy → SurfaceTy → Prop
  | .prim p, targs, s => targs.length = p.sig.tvars.length ∧ Typed.surfOf? T targs p.surfaceTy = some s
  | .global ⟨t, _⟩, _, s => Fits T σ t s

/-- What elaboration reads besides the body: the type variables' types, and that every type it starts from (the
table's declarations, the type variables', the globals') is within the table, and the type variables' are ones `toTy`
builds. -/
structure ElabContext (T : List TypeDecl) (g : Bool) (G : List Ty) where
  /-- The file of the module whose global is elaborated: the place of each built-in it names. -/
  file : String
  σ : List (String × Ty)
  table : TableOk T
  prelude : prelude <+: T
  σOk : ∀ p ∈ σ, Ty.OkD T g p.2
  σFree : ∀ p ∈ σ, p.2.keptFree = true
  globals : ∀ t ∈ G, Ty.OkD T g t

/-- The type variables' types are their declarations' and hold no kept function, so `toTy` builds such types. -/
theorem ElabContext.clean {T : List TypeDecl} {g : Bool} {G : List Ty} (cx : ElabContext T g G) :
    ∀ p ∈ cx.σ, p.2.declOk T = true ∧ p.2.keptFree = true := fun p hp => ⟨(cx.σOk p hp).2, cx.σFree p hp⟩

/-- An expression at some type, built within the type table (`ExprAt.All`), with `Q` of its type. -/
structure Out (T : List TypeDecl) (g : Bool) (G Γ : List Ty) (Q : Ty → Prop) where
  t : Ty
  e : ExprAt At G Γ t
  ok : e.All (Ty.OkD T g)
  post : Q t

structure Outs (T : List TypeDecl) (g : Bool) (G Γ : List Ty) (Q : List Ty → Prop) where
  ts : List Ty
  es : ExprsAt At G Γ ts
  ok : es.All (Ty.OkD T g)
  post : Q ts

/-- An alternative's patterns on the subjects `st`, and that the scope they bind fits each one inference binds. -/
structure AltOut (T : List TypeDecl) (σ : List (String × Ty)) (g : Bool) (st : Ty) (sts : List Ty)
    (alt : List Typed.Pat) where
  Δ : Scope
  pat : Pat st (ctx Δ)
  ok : ScopeWithin T g Δ
  fits : ∀ tsS ΔS, Fitss T σ sts tsS → Typed.PatsTy T tsS alt ΔS → ScFits T σ Δ ΔS

section Exprs
variable {T : List TypeDecl} {g : Bool} {G : List Ty} (cx : ElabContext T g G)

/-- The place of the code at `pos` in the module being elaborated. -/
def placeAt (pos : At) : SpecPlace := ⟨cx.file, pos.line, pos.col⟩

/-- `toTy` reads the type with the type variables' types. -/
abbrev Conv (t : SurfaceTy) : Prop := ∃ u, toTy T cx.σ t = .ok u

/-- Inference typed the expression in a scope that the elaborator's fits. -/
def InfTy (sc : Scope) (e : RExpr G) : Prop :=
  ∃ scS s, ScopeFits T cx.σ sc scS ∧ Typed.HasTy T (Resolved.Typed T cx.σ) scS e s

/-- What inference gives the expression: `toTy` reads each type its nodes carry, and its typing (`InfTy`). -/
def Inf (sc : Scope) (e : RExpr G) : Prop := e.AllTys (Conv cx) ∧ InfTy cx sc e

/-- The type fits each type inference gives the expression in a scope that the elaborator's fits. -/
def Post (sc : Scope) (e : RExpr G) (t : Ty) : Prop :=
  ∀ scS s, ScopeFits T cx.σ sc scS → Typed.HasTy T (Resolved.Typed T cx.σ) scS e s → Fits T cx.σ t s

/-- The type fits each type inference gives the call's head, as a head's type does (`HeadFits`). -/
def HeadPost (sc : Scope) (e : RExpr G) (t : Ty) : Prop :=
  ∀ scS s, ScopeFits T cx.σ sc scS → Typed.HasTy T (Resolved.Typed T cx.σ) scS e s → HeadFits T cx.σ t s

def toTyAt (t : SurfaceTy) (h : Conv cx t) : {u : Ty // Ty.OkD T g u ∧ toTy T cx.σ t = .ok u} :=
  match ht : toTy T cx.σ t with
  | .ok u => ⟨u, toTy_closed (cx.table.okD_closed g) cx.σOk t ht, rfl⟩
  | .error _ => absurd h fun ⟨_, hu⟩ => by rw [ht] at hu; cases hu

def toTysAt : (ss : List SurfaceTy) → (∀ s ∈ ss, Conv cx s) →
    {us : List Ty // us.length = ss.length ∧ (∀ u ∈ us, Ty.OkD T g u) ∧ ss.mapM (toTy T cx.σ) = .ok us}
  | [], _ => ⟨[], rfl, (fun _ h => by cases h), rfl⟩
  | s :: ss, h =>
    let ⟨u, hu, hs⟩ := toTyAt cx s (h s List.mem_cons_self)
    let ⟨us, hl, hus, hss⟩ := toTysAt ss fun x hx => h x (List.mem_cons_of_mem _ hx)
    ⟨u :: us, by simp [hl], fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hu
      · exact hus x hx, List.mapM_except_cons.2 ⟨u, us, hs, hss, rfl⟩⟩

theorem okD_int : Ty.OkD T g .int := ⟨⟨rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩
theorem okD_str : Ty.OkD T g .str := ⟨⟨rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩
theorem okD_bool : Ty.OkD T g .bool := ⟨⟨rfl, rfl, rfl, fun _ => rfl⟩, rfl⟩

/-- A binary operator on operands that fit the type inference took them at. -/
def elabBin {Γ : List Ty} (pos : At) (op : Surface.Op2) (a : Ty) (l : ExprAt At G Γ a) (hl : l.All (Ty.OkD T g)) (b : Ty)
    (r : ExprAt At G Γ b) (hr : r.All (Ty.OkD T g)) (hab : ∃ aS tS, Fits T cx.σ a aS ∧ Fits T cx.σ b aS ∧ Typed.BinTy op aS tS) :
    E (Out T g G Γ fun c => ∀ aS s, Typed.BinTy op aS s → Fits T cx.σ c s) := do
  let ints (o : BinOp .int .int .int) (hop : ∀ aS s, Typed.BinTy op aS s → aS = .con "Int" [] ∧ s = .con "Int" []) :
      E (Out T g G Γ fun c => ∀ aS s, Typed.BinTy op aS s → Fits T cx.σ c s) :=
    have ⟨ha, hb⟩ : a = .int ∧ b = .int := by
      obtain ⟨aS, tS, hfa, hfb, h⟩ := hab; rw [(hop aS tS h).1] at hfa hfb; exact ⟨Fits.int hfa, Fits.int hfb⟩
    pure ⟨.int, ExprAt.bin o (l.castTy ha) (r.castTy hb) (placeAt cx pos), ⟨okD_int, (ExprAt.all_castTy ha l).2 hl,
      (ExprAt.all_castTy hb r).2 hr⟩, fun aS s h => (hop aS s h).2 ▸ fits_int⟩
  let cmp (o : BinOp .int .int .bool) (hop : ∀ aS s, Typed.BinTy op aS s → aS = .con "Int" [] ∧ s = .con "Bool" []) :
      E (Out T g G Γ fun c => ∀ aS s, Typed.BinTy op aS s → Fits T cx.σ c s) :=
    have ⟨ha, hb⟩ : a = .int ∧ b = .int := by
      obtain ⟨aS, tS, hfa, hfb, h⟩ := hab; rw [(hop aS tS h).1] at hfa hfb; exact ⟨Fits.int hfa, Fits.int hfb⟩
    pure ⟨.bool, ExprAt.bin o (l.castTy ha) (r.castTy hb) (placeAt cx pos), ⟨okD_bool, (ExprAt.all_castTy ha l).2 hl,
      (ExprAt.all_castTy hb r).2 hr⟩, fun aS s h => (hop aS s h).2 ▸ fits_bool⟩
  let logic (o : BinOp .bool .bool .bool) (hop : ∀ aS s, Typed.BinTy op aS s → aS = .con "Bool" [] ∧ s = .con "Bool" []) :
      E (Out T g G Γ fun c => ∀ aS s, Typed.BinTy op aS s → Fits T cx.σ c s) :=
    have ⟨ha, hb⟩ : a = .bool ∧ b = .bool := by
      obtain ⟨aS, tS, hfa, hfb, h⟩ := hab; rw [(hop aS tS h).1] at hfa hfb; exact ⟨Fits.bool hfa, Fits.bool hfb⟩
    pure ⟨.bool, ExprAt.bin o (l.castTy ha) (r.castTy hb) (placeAt cx pos), ⟨okD_bool, (ExprAt.all_castTy ha l).2 hl,
      (ExprAt.all_castTy hb r).2 hr⟩, fun aS s h => (hop aS s h).2 ▸ fits_bool⟩
  match hop : op with
  | .add => ints .add fun _ _ h => by rw [hop] at h; exact h
  | .sub => ints .sub fun _ _ h => by rw [hop] at h; exact h
  | .mul => ints .mul fun _ _ h => by rw [hop] at h; exact h
  | .div => ints .div fun _ _ h => by rw [hop] at h; exact h
  | .mod => ints .mod fun _ _ h => by rw [hop] at h; exact h
  | .lt => cmp .lt fun _ _ h => by rw [hop] at h; exact h
  | .le => cmp .le fun _ _ h => by rw [hop] at h; exact h
  | .gt => cmp .gt fun _ _ h => by rw [hop] at h; exact h
  | .ge => cmp .ge fun _ _ h => by rw [hop] at h; exact h
  | .and => logic .and fun _ _ h => by rw [hop] at h; exact h
  | .or => logic .or fun _ _ h => by rw [hop] at h; exact h
  | .concat =>
    have ⟨ha, hb⟩ : a = .str ∧ b = .str := by
      obtain ⟨aS, tS, hfa, hfb, h⟩ := hab; rw [hop] at h; rw [h.1] at hfa hfb; exact ⟨Fits.str hfa, Fits.str hfb⟩
    return ⟨.str, ExprAt.bin .concat (l.castTy ha) (r.castTy hb) (placeAt cx pos), ⟨okD_str, (ExprAt.all_castTy ha l).2 hl,
      (ExprAt.all_castTy hb r).2 hr⟩, fun aS s h => by
      rw [hop] at h; exact (show s = .con "String" [] from h.2) ▸ fits_str⟩
  | .eq | .ne =>
    if h : a.comparable = true then
      have hb : b = a := by obtain ⟨aS, -, hfa, hfb, -⟩ := hab; exact hfb.eq hfa
      return ⟨.bool, ExprAt.bin (if op = .eq then .eq h else .ne h) l (r.castTy hb) (placeAt cx pos),
        ⟨okD_bool, hl, (ExprAt.all_castTy hb r).2 hr⟩, fun aS s hs => by
        rw [hop] at hs; exact (show s = .con "Bool" [] from hs) ▸ fits_bool⟩
    else refuse .incomparable pos s!"`{op.text}` on {showOk T a hl.1}, which holds functions: Gleam compares functions by \
      reference, which means nothing in a spec"

/-- How inference types the built-in without the literal name it holds: its core type at the type arguments. -/
abbrev CoreTyped (p : Prim) (targs : List SurfaceTy) (s : SurfaceTy) : Prop :=
  targs.length = p.sig.tvars.length ∧ Typed.surfOf? T targs p.ty = some s

/-- A built-in at these type arguments, holding `lit`: its type is a head's, and holds no kept function where the
built-in's type holds none. -/
def elabPrim (sc : Scope) (pos : At) (targs : List SurfaceTy) (p : Prim) (lit : p.Lit)
    (hr : ∃ s, CoreTyped (T := T) p targs s) (hc : ∀ t ∈ targs, Conv cx t) :
    E (Out T g G (ctx sc) fun t => (∀ s, CoreTyped (T := T) p targs s → HeadFits T cx.σ t s) ∧
      (p.ty.keptFree = true → t.keptFree = true)) := do
    let ⟨args, hlen, ha, hargs⟩ := toTysAt cx targs hc
    have hl : args.length = p.sig.tvars.length := by obtain ⟨_, h, -⟩ := hr; rw [hlen, h]
    have hfree : ∀ a ∈ args, a.keptFree = true := fun a h => by
      obtain ⟨x, -, hx⟩ := mapM_except_mem targs hargs a h
      exact toTy_closed (keptFree_closed T) cx.σFree x hx
    if h : p.ok args = true then
      return ⟨_, .prim p args h ⟨placeAt cx pos, lit⟩,
        ⟨⟨⟨Ty.within_inst (fun a h => (ha a h).1.1) p.ty (Ty.within_mono cx.prelude.length_le p.ty (Prim.ty_ok p).1),
          Ty.effectsOk_inst (fun a h => (ha a h).1.2.1) p.ty (Prim.ty_ok p).2.2.1,
          Ty.adtsOk_inst (fun a h => (ha a h).1.2.2.1) p.ty
            (Ty.adtsOk_mono (fun _ => labelIn_of_prefix cx.prelude) p.ty (Prim.ty_ok p).2.2.2.1),
          fun hg => Ty.paramsBelow_inst (fun a h => (ha a h).1.2.2.2 hg) p.ty (hl ▸ (Prim.ty_ok p).2.1)⟩,
          Ty.declOk_inst cx.table.paramsOk (fun a h => (ha a h).2) p.ty
            (Ty.declOk_mono cx.prelude p.ty (Prim.ty_ok p).2.2.2.2)⟩, ha⟩,
        fun s hs => by
          obtain ⟨u, hu, he⟩ := surfFits_lt cx.table cx.σFree hargs rfl _ p.ty (Nat.lt_succ_self _)
            (Ty.within_mono cx.prelude.length_le p.ty (Prim.ty_ok p).1)
            (Ty.declOk_mono cx.prelude p.ty (Prim.ty_ok p).2.2.2.2) (Prim.ty_surfOk p) s hs.2
          exact ⟨u, hu, he, Ty.headFree_inst hfree p.ty (Prim.ty_headFree p)⟩,
        fun hk => Ty.keptFree_inst hfree p.ty hk⟩ else
    let arg (k : Fin p.sig.tvars.length) : Ty := args[k.val]'(by have := k.isLt; omega)
    have harg (k : Fin p.sig.tvars.length) : Ty.OkD T g (arg k) := ha _ (List.getElem_mem _)
    match hk : p.sig.needsEq.find? fun k => !(arg k).comparable with
    | some k =>
      refuse .incomparable pos s!"{p.global} compares values of its type {p.sig.tvars[k]}, here \
        {showOk T (arg k) (harg k)}, which holds functions"
    | none =>
    match ht : args.attach.find? (!·.1.isData) with
    | some ⟨t, htm⟩ =>
      let named := (p.sig.tvars.zip args).attach.map fun ⟨(v, t), hm⟩ =>
        s!"{v} = {showOk T t (ha t (List.of_mem_zip hm).2)}"
      refuse .structureValue pos s!"{p.global} keeps its values as data, but {showOk T t (ha t htm)} holds a \
        structure value, which has no constant ({", ".intercalate named})"
    | none =>
      have h1 := List.find?_eq_none.1 hk
      have h2 := List.find?_eq_none.1 ht
      absurd (Prim.ok_iff.2 ⟨hl, fun k hk => by simpa using h1 k hk,
        fun _ t ht => by simpa using h2 ⟨t, ht⟩ (List.mem_attach _ _)⟩) h

/-- A built-in written where no literal name follows it: refused when it takes one, else `elabPrim`'s. -/
def elabUnnamed (sc : Scope) (pos : At) (targs : List SurfaceTy) (p : Prim)
    (hr : ∃ s, Resolved.Typed T cx.σ (G := G) (.prim p) targs s) (hc : ∀ t ∈ targs, Conv cx t) :
    E (Out T g G (ctx sc) fun t => (∀ s, Resolved.Typed T cx.σ (G := G) (.prim p) targs s → HeadFits T cx.σ t s) ∧
      (p.ty.keptFree = true → t.keptFree = true)) :=
  match hlit : p.literalName with
  | true => throw ⟨some pos, s!"{p.global} takes its name as a string literal, written at the call", .nameNotLiteral (placeAt cx pos) p hlit⟩
  | false => do
    have he := Prim.surfaceTy_eq hlit
    let ⟨t, e, ok, post, free⟩ ← elabPrim cx sc pos targs p (p.noLit hlit)
      (by obtain ⟨s, h1, h2⟩ := hr; exact ⟨s, h1, he ▸ h2⟩) hc
    pure ⟨t, e, ok, fun s hs => post s ⟨hs.1, he ▸ hs.2⟩, free⟩

/-- Inference typed a built-in named by a literal at its type with the name first: the core type without it. -/
theorem coreTyped_of_literal {p : Prim} (hlit : p.literalName = true) {targs : List SurfaceTy} {ps : List SurfaceTy}
    {s : SurfaceTy} (h : Resolved.Typed T cx.σ (G := G) (.prim p) targs (.fn ps s)) :
    ∃ ps', ps = .con "String" [] :: ps' ∧ CoreTyped (T := T) p targs (.fn ps' s) := by
  obtain ⟨hl, h⟩ := h
  have hs : ∃ qs r, p.ty = .fn qs r ∧ p.surfaceTy = .fn (.str :: qs) r := by
    cases p <;> simp [Prim.literalName] at hlit <;> exact ⟨_, _, rfl, rfl⟩
  obtain ⟨qs, r, hty, hsty⟩ := hs
  rw [hsty] at h
  simp only [Typed.surfOf?, Typed.surfOfs?, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨ss, ⟨x, hx, xs, hxs, rfl⟩, rs, hrs, he⟩ := h
  cases he
  cases hx
  refine ⟨xs, rfl, hl, ?_⟩
  rw [hty]
  simp [Typed.surfOf?, hxs, hrs]

/-- The built-in named by a literal that a call's head names, when a string literal is its first argument: the head's
place, the built-in, its type arguments, the literal's place and text, and the other arguments. -/
def namedCall? {G : List Ty} : RExpr G → List (RExpr G) → Option (At × Prim × List SurfaceTy × At × String × List (RExpr G))
  | .mk fpos (.global (.prim p) targs), .mk apos (.str text) :: rest =>
    if p.literalName then some ⟨fpos, p, targs, apos, text, rest⟩ else none
  | _, _ => none

theorem namedCall?_eq {G : List Ty} {f : RExpr G} {args : List (RExpr G)} {fpos apos : At} {p : Prim}
    {targs : List SurfaceTy} {text : String} {rest : List (RExpr G)}
    (h : namedCall? f args = some ⟨fpos, p, targs, apos, text, rest⟩) :
    f = .mk fpos (.global (.prim p) targs) ∧ args = .mk apos (.str text) :: rest ∧ p.literalName = true ∧
      sizeOf rest < sizeOf args := by
  unfold namedCall? at h
  split at h
  · split at h
    · cases h; refine ⟨rfl, rfl, by assumption, by simp; omega⟩
    · cases h
  · cases h

theorem sizeOf_call_lt {G : List Ty} {pos : At} {f : RExpr G} {args : List (RExpr G)} :
    sizeOf f + sizeOf args + 1 < sizeOf (Typed.Expr.mk pos (.call f args)) := by
  simp; omega

section Named
variable {sc : Scope} {pos fpos apos : At} {f : RExpr G} {args rest : List (RExpr G)} {p : Prim}
  {targs : List SurfaceTy} {text : String}

theorem named_targs (hf : f = .mk fpos (.global (.prim p) targs)) (h : (Typed.Expr.mk pos (.call f args)).AllTys (Conv cx)) :
    ∀ t ∈ targs, Conv cx t := by
  subst hf; exact h.call.1.global

theorem named_rest (hf : f = .mk fpos (.global (.prim p) targs)) (ha : args = .mk apos (.str text) :: rest)
    (h : (Typed.Expr.mk pos (.call f args)).AllTys (Conv cx)) : Typed.Expr.AllTyss (Conv cx) rest := by
  subst hf ha; exact h.call.2.2

theorem named_core (hf : f = .mk fpos (.global (.prim p) targs)) (ha : args = .mk apos (.str text) :: rest)
    (hlit : p.literalName = true) (he : InfTy cx sc (.mk pos (.call f args))) : ∃ s, CoreTyped (T := T) p targs s := by
  subst hf ha
  obtain ⟨scS, s, hsf, ps, hf, -⟩ := he
  obtain ⟨_, -, h⟩ := coreTyped_of_literal cx hlit hf
  exact ⟨_, h⟩

theorem named_fn {ft : Ty} (hf : f = .mk fpos (.global (.prim p) targs)) (ha : args = .mk apos (.str text) :: rest)
    (hlit : p.literalName = true) (he : InfTy cx sc (.mk pos (.call f args)))
    (hfp : ∀ s, CoreTyped (T := T) p targs s → HeadFits T cx.σ ft s) (hd : ft.declOk T = true) : ft.fn? ≠ none := by
  subst hf ha
  obtain ⟨scS, s, hsf, ps, hf, -⟩ := he
  obtain ⟨_, -, h⟩ := coreTyped_of_literal cx hlit hf
  obtain ⟨ps, r, rfl, -⟩ := (hfp _ h).fn cx.clean hd
  simp [Ty.fn?]

theorem named_args {ft : Ty} {ps : List Ty} {r : Ty} (hf : f = .mk fpos (.global (.prim p) targs))
    (ha : args = .mk apos (.str text) :: rest) (hlit : p.literalName = true) (he : InfTy cx sc (.mk pos (.call f args)))
    (hfp : ∀ s, CoreTyped (T := T) p targs s → HeadFits T cx.σ ft s) (hft : ft = .fn ps r)
    (hd : (Ty.fn ps r).declOk T = true) :
    ∃ scS ss, ScopeFits T cx.σ sc scS ∧ Typed.HasTys T (Resolved.Typed T cx.σ) scS rest ss ∧ SlotsFit T cx.σ ps ss := by
  subst hf ha
  obtain ⟨scS, s, hsf, ps', hf, ha⟩ := he
  obtain ⟨ps'', rfl, h⟩ := coreTyped_of_literal cx hlit hf
  exact ⟨scS, ps'', hsf, ha.2, (hft ▸ hfp _ h).slots cx.clean hd⟩

theorem named_post {ft : Ty} {ps : List Ty} {r : Ty} (hf : f = .mk fpos (.global (.prim p) targs))
    (hlit : p.literalName = true) (hfp : ∀ s, CoreTyped (T := T) p targs s → HeadFits T cx.σ ft s)
    (hft : ft = .fn ps r) (hd : (Ty.fn ps r).declOk T = true) : Post cx sc (.mk pos (.call f args)) r := by
  subst hf
  intro scS s hsf hty
  obtain ⟨ps', hf', _⟩ := hty
  obtain ⟨_, -, h⟩ := coreTyped_of_literal cx hlit hf'
  obtain ⟨ps'', r', he', -, hr⟩ := (hft ▸ hfp _ h).fn cx.clean hd
  cases he'
  exact hr

end Named

/-- The variables a kept function's body reads, each with its place in the scope. -/
def captured (sc : Scope) (used : List Nat) : List ((String × Ty) × Nat) :=
  sc.zipIdx.filter fun (_, i) => used.contains i

/-- A variable the body reads stands in the captured scope at the place `findIdx` gives it. -/
theorem captured_at {sc : Scope} {used : List Nat} {i : Nat} {t : Ty} (hu : i ∈ used) (hi : (ctx sc)[i]? = some t) :
    (ctx ((captured sc used).map (·.1)))[(captured sc used).findIdx (·.2 == i)]? = some t := by
  obtain ⟨b, hb, rfl⟩ : ∃ b, sc[i]? = some b ∧ b.2 = t := by
    simp only [ctx, List.getElem?_map] at hi
    cases h : sc[i]? with
    | none => rw [h] at hi; cases hi
    | some b => rw [h] at hi; exact ⟨b, rfl, Option.some.inj hi⟩
  have hmem : (b, i) ∈ captured sc used :=
    List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 hb, by simpa using hu⟩
  have hlt : (captured sc used).findIdx (·.2 == i) < (captured sc used).length :=
    List.findIdx_lt_length_of_exists ⟨_, hmem, by simp⟩
  have hp := List.findIdx_getElem (w := hlt)
  have hz := (List.mem_filter.1 (List.getElem_mem hlt)).1
  have he := List.mem_zipIdx_iff_getElem?.1 hz
  simp only [beq_iff_eq] at hp
  rw [hp, hb] at he
  simp [ctx, List.getElem?_map, List.getElem?_eq_getElem hlt, ← Option.some.inj he]

-- The block's well-founded recursion, equations and compilation outgrow the default budget once a call of a built-in
-- named by a literal has its own path (`elabNamed`).
set_option maxHeartbeats 400000 in
mutual
def elabExpr (sc : Scope) (hsc : ScopeWithin T g sc) :
    (e : RExpr G) → Inf cx sc e → E (Out T g G (ctx sc) (Post cx sc e))
  | .mk pos node, ⟨hc, he⟩ => match node, he, hc with
    | .int text, _, _ => do
      let some n := Literal.parseInt text | fail pos s!"not a Gleam Int literal: {text}"
      pure ⟨.int, .int n, ⟨okD_int, trivial⟩, fun _ _ _ h => (show _ = _ from h) ▸ fits_int⟩
    | .str text, _, _ => do
      let s ← strLit pos text
      pure ⟨.str, .str s, ⟨okD_str, trivial⟩, fun _ _ _ h => (show _ = _ from h) ▸ fits_str⟩
    | .var n, he, _ =>
      match hl : lookupVar sc n with
      | some ⟨t, v⟩ => pure ⟨t, .var v, ⟨hsc t v.mem, trivial⟩, fun _ s hf h => hf.1 n t s (lookupVar_lookup sc hl) h⟩
      | none => absurd hl (by
        obtain ⟨scS, s, hf, hs⟩ := he
        obtain ⟨t, ht⟩ := hf.2 n s hs
        exact Option.isSome_iff_ne_none.1 (lookupVar_isSome sc ht))
    | .global (.global ⟨t, v⟩) _, _, _ => pure ⟨t, .global v, ⟨cx.globals t v.mem, trivial⟩, fun _ _ _ h => h⟩
    | .global (.prim p) targs, he, hc => do
      if hk : p.ty.keptFree = true then
        let ⟨t, e, ok, post, free⟩ ← elabUnnamed cx sc pos targs p (by obtain ⟨_, s, -, h⟩ := he; exact ⟨s, h⟩)
          hc.global
        pure ⟨t, e, ok, fun _ s _ h => (post s h).fits cx.clean ok.1.2 (free hk)⟩
      else
        refuse .keepingBuiltinValue pos s!"{p.global} keeps the function it is given, so it is called where it is \
          named; here it is a value, and the function it would be called with is not written at the call"
    | .ctor type variant ty args, he, hc => do
      let ⟨want, hw, hwt⟩ := toTyAt cx ty hc.ctor.1
      have hpost : Post cx sc (.mk pos (.ctor type variant ty args)) want := fun _ _ _ h => by
        obtain ⟨rfl, -⟩ := h; exact Fits.of_toTy hwt
      if hb : type = boolDecl.name then
        have he' : Ty.bool = want := by
          obtain ⟨scS, s, -, rfl, targs, fs, hvo, -⟩ := he
          obtain ⟨rfl, -⟩ := bool_variant hvo hb
          rw [toTy.eq_3] at hwt; cases hwt; rfl
        pure ⟨want, ExprAt.castTy he' (.bool (variant == "True")), (ExprAt.all_castTy he' _).2 ⟨okD_bool, trivial⟩,
          hpost⟩
      else
      have hsome : want.adt? ≠ none := by
        obtain ⟨_, _, _, hs, _, _, ⟨d, _, hfd, _, _, hty, _⟩, _⟩ := he
        obtain ⟨i, hdi, rfl⟩ := found_index hfd hb
        rw [hty] at hwt
        obtain ⟨us, -, -, rfl⟩ := (cx.table.toTy_decl hdi _).1 hwt
        simp [Ty.adt?]
      match hv : want.adt? with
      | none => absurd hv hsome
      | some (j, as, vs) =>
        have hwe := Ty.eq_of_adt? hv
        have hfits : ∃ k, vs.findIdx? (·.name == variant) = some k ∧ ∀ hk : k < vs.length, ∃ scS fs,
            ScopeFits T cx.σ sc scS ∧ Typed.HasTys T (Resolved.Typed T cx.σ) scS args fs ∧ Fitss T cx.σ (vs[k]).tys fs := by
          obtain ⟨scS, s, hf, -, targs, fs, hvo, ha⟩ := he
          obtain ⟨k, hk, hfs⟩ := variant_fits cx.table cx.clean hb (hwe ▸ Fits.of_toTy hwt) hvo
          exact ⟨k, hk, fun hkl => ⟨scS, fs, hf, ha, hfs hkl⟩⟩
        match hk : vs.findIdx? (·.name == variant) with
        | none => absurd hfits fun ⟨_, hk', _⟩ => by rw [hk] at hk'; cases hk'
        | some k => do
          have hkl := (List.findIdx?_eq_some_iff_getElem.1 hk).1
          have hargs : ∃ scS fs, ScopeFits T cx.σ sc scS ∧ Typed.HasTys T (Resolved.Typed T cx.σ) scS args fs ∧
              SlotsFit T cx.σ (vs.get ⟨k, hkl⟩).tys fs := by
            obtain ⟨k', hk', h⟩ := hfits
            rw [hk] at hk'; cases hk'
            obtain ⟨scS, fs, hf, ha, hfs⟩ := h hkl
            exact ⟨scS, fs, hf, ha, hfs.slots⟩
          have hwd : Ty.OkD T g (.adt j as vs) := hwe ▸ hw
          let ⟨es, hes⟩ ← elabSlots sc hsc pos (vs.get ⟨k, hkl⟩).tys (Ty.okD_get cx.table hwd ⟨k, hkl⟩) args
            ⟨hc.ctor.2, hargs⟩
          pure ⟨want, ExprAt.castTy hwe.symm (.ctor ⟨k, hkl⟩ es (placeAt cx pos)), (ExprAt.all_castTy hwe.symm _).2 ⟨hwd, hes⟩, hpost⟩
    | .field record label, he, hc => do
      have hr : InfTy cx sc record := by obtain ⟨scS, s, hf, _, _, _, _, _, hr, -⟩ := he; exact ⟨scS, _, hf, hr⟩
      let ⟨rt, re, hre, hrp⟩ ← elabExpr sc hsc record ⟨hc.field, hr⟩
      have hsome : rt.adt? ≠ none := by
        obtain ⟨scS, _, hf, _, _, _, _, _, hr', hd, _⟩ := he
        obtain ⟨i, hdi, rfl⟩ := find_index hd
        obtain ⟨us, rfl, -⟩ := Fits.decl cx.table hdi (hrp scS _ hf hr')
        simp [Ty.adt?]
      match hv : rt.adt? with
      | none => absurd hv hsome
      | some (j, as, vs) =>
        have hre' := Ty.eq_of_adt? hv
        have hok : Ty.OkD T g (.adt j as vs) := hre' ▸ hre.1
        have hj : j < T.length := (Ty.ok_adt hok.1).1
        have hsome' : (T[j]'hj).accessor label ≠ none := by
          obtain ⟨scS, _, hf, _, _, _, _, _, hr', hd, hacc', _⟩ := he
          obtain ⟨_, hTj, -⟩ := field_fits cx.table cx.clean (hre' ▸ hrp scS _ hf hr') hd
          rw [hTj, hacc']; simp
        match hacc : (T[j]'hj).accessor label with
        | none => absurd hacc hsome'
        | some (k, ft) =>
          have hvs : vs = (T[j]'hj).alts as := by
            obtain ⟨⟨d, hd, -, rfl⟩, -⟩ := Ty.declOk_adt.1 hok.2
            rw [List.getElem?_eq_getElem hj] at hd; cases hd; rfl
          have hk : ∀ a ∈ vs, a.tys[k]? = some (Ty.inst as ft) := hvs ▸ (accessor_alts hacc as).1
          have hft : Ty.OkD T g (Ty.inst as ft) := by
            obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil vs (hvs ▸ (accessor_alts hacc as).2)
            exact Ty.okD_mem cx.table hok a ha _ (List.mem_of_getElem? (hk a ha))
          pure ⟨Ty.inst as ft, .field label k hk (re.castTy hre') (placeAt cx pos), ⟨hft, (ExprAt.all_castTy hre' re).2 hre⟩,
            fun scS s hf ⟨_, _, _, _, _, hr', hd, hacc', _, hs⟩ => by
              obtain ⟨_, hTj, hfit⟩ := field_fits cx.table cx.clean (hre' ▸ hrp scS _ hf hr') hd
              subst hTj
              rw [hacc] at hacc'; cases hacc'
              exact hfit hacc hs⟩
    | .index tuple k, he, hc => do
      have ht : InfTy cx sc tuple := by obtain ⟨scS, s, hf, _, ht, -⟩ := he; exact ⟨scS, _, hf, ht⟩
      let ⟨tt, te, hte, htp⟩ ← elabExpr sc hsc tuple ⟨hc.index, ht⟩
      have hsome : tt.tuple? ≠ none := by
        obtain ⟨scS, _, hf, _, ht', _⟩ := he
        obtain ⟨us, rfl, -⟩ := Fits.tuple (htp scS _ hf ht')
        simp [Ty.tuple?]
      match hv : tt.tuple? with
      | none => absurd hv hsome
      | some us =>
        have htt := Ty.eq_of_tuple? hv
        have hk : k < us.length := by
          obtain ⟨scS, s, hf, ts, ht', hk⟩ := he
          rw [(Fitss.tuple (htt ▸ htp scS _ hf ht')).length]
          exact (List.getElem?_eq_some_iff.1 hk).1
        have hok : Ty.OkD T g (.tuple us) := htt ▸ hte.1
        pure ⟨us.get ⟨k, hk⟩, .index (te.castTy htt) ⟨k, hk⟩ (placeAt cx pos),
          ⟨Ty.okD_tuple.1 hok _ (List.get_mem _ _), (ExprAt.all_castTy htt te).2 hte⟩,
          fun scS s hf ⟨ts, ht', hks⟩ => by
            have hfs := Fitss.tuple (htt ▸ htp scS _ hf ht')
            obtain ⟨hk', e⟩ := hfs.get k hk
            rw [List.getElem?_eq_getElem hk'] at hks
            cases hks
            exact e⟩
    | .update type variant record fields, he, hc => do
      have hr : InfTy cx sc record := by obtain ⟨scS, s, hf, -, hr⟩ := he; exact ⟨scS, _, hf, hr⟩
      let ⟨rt, re, hre, hrp⟩ ← elabExpr sc hsc record ⟨hc.update.1, hr⟩
      -- The record's type is its one-variant declaration's, at the types the update's type arguments read as.
      have hrec : ∃ (i : Nat) (d : TypeDecl) (v : Alt Ty) (as : List Ty), T[i]? = some d ∧ d.variants = [v] ∧
          rt = .adt i as [⟨v.name, Ty.instFields as v.fields⟩] ∧ ∃ scS fs, ScopeFits T cx.σ sc scS ∧
            Typed.OptsTy T (Resolved.Typed T cx.σ) scS fields fs ∧ Fitss T cx.σ (Ty.insts as v.tys) fs := by
        obtain ⟨scS, s, hf, ⟨targs, fs, hro, ho⟩, hr'⟩ := he
        obtain ⟨i, d, v, hdi, hv, rfl, hfs⟩ := record_index hro
        obtain ⟨us, hrt, hus⟩ := Fits.decl cx.table hdi (hrp scS _ hf hr')
        exact ⟨i, d, v, us, hdi, hv, by rw [hrt]; simp [TypeDecl.alts, hv, Ty.instss], scS, fs, hf, ho,
          fields_fit cx.table cx.clean hdi (by rw [hv]; exact List.mem_singleton_self _) hus hfs⟩
      match hv : rt.adt? with
      | none => absurd hv (by obtain ⟨_, _, _, _, _, _, hrt, _⟩ := hrec; rw [hrt]; simp [Ty.adt?])
      | some (j, as, vs) =>
        have hre' := Ty.eq_of_adt? hv
        have hok : Ty.OkD T g (.adt j as vs) := hre' ▸ hre.1
        have hone : ∃ v : Alt Ty, vs = [⟨v.name, Ty.instFields as v.fields⟩] ∧ ∃ scS fs, ScopeFits T cx.σ sc scS ∧
            Typed.OptsTy T (Resolved.Typed T cx.σ) scS fields fs ∧ Fitss T cx.σ (Ty.insts as v.tys) fs := by
          obtain ⟨i, d, v, as', -, -, hrt, rest⟩ := hrec
          have h3 := hre'.symm.trans hrt
          simp only [Ty.adt.injEq] at h3
          obtain ⟨-, has, hvs⟩ := h3
          subst has
          exact ⟨v, hvs, rest⟩
        match hvs : vs with
        | [f0] =>
          have hpatch : ∃ scS fs, ScopeFits T cx.σ sc scS ∧ Typed.OptsTy T (Resolved.Typed T cx.σ) scS fields fs ∧
              SlotsFit T cx.σ f0.tys fs := by
            obtain ⟨v, he1, scS, fs, hf, ho, hfs⟩ := hone
            have h0 : [f0] = [⟨v.name, Ty.instFields as v.fields⟩] := hvs ▸ he1
            simp only [List.cons.injEq, and_true] at h0
            subst h0
            exact ⟨scS, fs, hf, ho, by simpa [Alt.tys, instFields_tys] using hfs.slots⟩
          have hre'' : rt = .adt j as [f0] := by rw [hre']; simp [hvs]
          have hok' : Ty.OkD T g (.adt j as [f0]) := by rw [← hvs]; exact hok
          let ⟨p, hp⟩ ← elabPatch sc hsc pos f0.tys (Ty.okD_get cx.table hok' ⟨0, by simp⟩) fields ⟨hc.update.2, hpatch⟩
          pure ⟨rt, ExprAt.castTy hre''.symm (.update (re.castTy hre'') p (placeAt cx pos)),
            (ExprAt.all_castTy hre''.symm _).2 ⟨hok', (ExprAt.all_castTy hre'' re).2 hre, hp⟩,
            fun scS s hf ⟨_, hr'⟩ => hrp scS s hf hr'⟩
        | [] => absurd hone fun ⟨_, he1, _⟩ => by rw [hvs] at he1; cases he1
        | _ :: _ :: _ => absurd hone fun ⟨_, he1, _⟩ => by rw [hvs] at he1; cases he1
    | .call f args, he, hc => elabCall sc hsc pos f args ⟨hc, he⟩
    | .lam params body, he, hc => do
      let ⟨tys, hl, htys, hmap⟩ := toTysAt cx (params.map (·.2)) fun t ht => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht; exact hc.lam.1 p hp
      let pl : Scope := (params.map (·.1)).zip tys
      have hl' : tys.length = (params.map (·.1)).length := by simpa using hl
      have hpl : ScopeWithin T g pl := fun u hu => by rw [ctx_zip hl'] at hu; exact htys u hu
      have hpf : ScFits T cx.σ pl params := scFits_zip hmap
      have hb : InfTy cx (pl ++ sc) body := by
        obtain ⟨scS, s, hf, r, -, hb⟩ := he; exact ⟨params ++ scS, r, hpf.fits hf, hb⟩
      let ⟨bt, be, hbe, hbp⟩ ← elabExpr (pl ++ sc) (hpl.append hsc) body ⟨hc.lam.2, hb⟩
      have hc : ctx (pl ++ sc) = tys ++ ctx sc := by rw [ctx_append, ctx_zip hl']
      pure ⟨.fn tys bt, .lam (hc ▸ be), ⟨Ty.okD_fn.2 ⟨htys, hbe.1⟩, (ExprAt.all_cast hc be).2 hbe⟩,
        fun scS s hf ⟨r, hs, hb'⟩ => by
          rw [hs]
          exact fits_fn hmap (hbp _ r (hpf.fits hf) hb')⟩
    | .block stmts, he, hc => elabBlock sc hsc pos stmts ⟨hc.block, he⟩
    | .case subjects ty clauses, he, hc => do
      let ⟨want, hw, hwt⟩ := toTyAt cx ty hc.case.2.1
      have hpost : Post cx sc (.mk pos (.case subjects ty clauses)) want := fun _ _ _ h => by
        obtain ⟨rfl, -⟩ := h; exact Fits.of_toTy hwt
      match _h : subjects with
      | [s] =>
        have hs : InfTy cx sc s := by
          subst _h
          obtain ⟨scS, _, hf, -, ts, hts, -⟩ := he
          match ts, hts with
          | [t0], ⟨h0, _⟩ => exact ⟨scS, t0, hf, h0⟩
        let ⟨st, se, hse, hsp⟩ ← elabExpr sc hsc s ⟨by subst _h; exact hc.case.1.cons.1, hs⟩
        have hcl : ∃ scS tsS rS, ScopeFits T cx.σ sc scS ∧ Fitss T cx.σ [st] tsS ∧ Fits T cx.σ want rS ∧
            Typed.ClausesTy T (Resolved.Typed T cx.σ) scS tsS rS clauses := by
          subst _h
          obtain ⟨scS, _, hf, -, ts, hts, hcs⟩ := he
          match ts, hts with
          | [t0], ⟨h0, _⟩ => exact ⟨scS, [t0], ty, hf, ⟨hsp scS t0 hf h0, trivial⟩, hwt, hcs⟩
        let ⟨sh, true, cs, hcs⟩ ← elabClauses sc hsc pos st want hse.1 hw [st] (fun alt halt => match alt with
          | [p] => do
            have hp : ∃ tS Δ, Fits T cx.σ st tS ∧ Typed.PatTy T tS p Δ := by
              obtain ⟨tsS, Δ, hf, h⟩ := halt
              match tsS, hf, h with
              | [tS], hf, ⟨Δ1, _, h1, _, _⟩ => exact ⟨tS, Δ1, hf.1, h1⟩
            let o ← elabPatTop T cx.table cx.σ cx.clean pos st hse.1 p hp
            pure ⟨o.Δ, o.pat, o.ok, fun tsS ΔS hf h => by
              match tsS, hf, h with
              | [tS], hf, ⟨Δ1, Δ2, h1, h2, he⟩ =>
                simp only [Typed.PatsTy] at h2
                rw [he, h2, List.append_nil]
                exact o.fits tS Δ1 hf.1 h1⟩
          | [] => absurd halt fun ⟨tsS, _, hf, h⟩ => by
            match tsS, hf, h with
            | [_], _, h => exact h.elim
          | _ :: _ :: _ => absurd halt fun ⟨tsS, _, hf, h⟩ => by
            match tsS, hf, h with
            | [_], _, ⟨_, _, _, h2, _⟩ => exact (by simp [Typed.PatsTy] at h2 : False)) clauses ⟨hc.case.2.2, hcl⟩
          | fail pos "a case has no clauses"
        let some ⟨hc⟩ := exhaustive? st sh | fail pos "case is not exhaustive"
        pure ⟨want, .case se cs hc (placeAt cx pos), ⟨hw, hse, hcs⟩, hpost⟩
      | _ =>
        have hss : ∃ scS ss, ScopeFits T cx.σ sc scS ∧ Typed.HasTys T (Resolved.Typed T cx.σ) scS subjects ss := by
          obtain ⟨scS, _, hf, -, ts, hts, -⟩ := he; exact ⟨scS, ts, hf, hts⟩
        let ⟨sts, ses, hses, hssp⟩ ← elabExprs sc hsc subjects ⟨hc.case.1, hss⟩
        have hsts := ExprsAt.All.tys hses
        have hcl : ∃ scS tsS rS, ScopeFits T cx.σ sc scS ∧ Fitss T cx.σ sts tsS ∧ Fits T cx.σ want rS ∧
            Typed.ClausesTy T (Resolved.Typed T cx.σ) scS tsS rS clauses := by
          obtain ⟨scS, _, hf, -, ts, hts, hcs⟩ := he; exact ⟨scS, ts, ty, hf, hssp scS ts hf hts, hwt, hcs⟩
        let ⟨sh, true, cs, hcs⟩ ← elabClauses sc hsc pos (.tuple sts) want (Ty.okD_tuple.2 hsts) hw sts
          (fun alt halt => do
            have hl : alt.length = sts.length := by
              obtain ⟨tsS, Δ, hf, h⟩ := halt; rw [PatsTy.length h, hf.length]
            let ⟨Δ, ps, hΔ, hfΔ⟩ ← elabPats T cx.table cx.σ cx.clean sts hsts alt halt hl
            if let some n := nodup (Δ.map (·.1) |>.filter (· != "")) then fail pos s!"pattern binds {n} twice"
            pure ⟨Δ, .tuple ps, hΔ, hfΔ⟩) clauses ⟨hc.case.2.2, hcl⟩
          | fail pos "a case has no clauses"
        let some ⟨hc⟩ := exhaustive? (.tuple sts) sh | fail pos "case is not exhaustive"
        pure ⟨want, .case (.tuple ses (placeAt cx pos)) cs hc (placeAt cx pos), ⟨hw, ⟨Ty.okD_tuple.2 hsts, hses⟩, hcs⟩, hpost⟩
    | .list item items, he, hc => do
      let ⟨t, ht, htt⟩ := toTyAt cx item hc.list.1
      have hitems : ∃ scS sI, ScopeFits T cx.σ sc scS ∧ Typed.EachTy T (Resolved.Typed T cx.σ) scS items sI ∧
          Fits T cx.σ t sI := by
        obtain ⟨scS, s, hf, -, ha⟩ := he; exact ⟨scS, item, hf, ha, htt⟩
      let ⟨xs, hxs⟩ ← elabItems sc hsc t ht items ⟨hc.list.2, hitems⟩
      pure ⟨.list t, .list xs (placeAt cx pos), ⟨Ty.okD_list.2 ht, hxs⟩, fun _ s _ ⟨hs, _⟩ => hs ▸ fits_list htt⟩
    | .tuple items, he, hc => do
      have hitems : ∃ scS ss, ScopeFits T cx.σ sc scS ∧ Typed.HasTys T (Resolved.Typed T cx.σ) scS items ss := by
        obtain ⟨scS, s, hf, ts, -, hts⟩ := he; exact ⟨scS, ts, hf, hts⟩
      let ⟨ts, es, hes, hep⟩ ← elabExprs sc hsc items ⟨hc.tuple, hitems⟩
      pure ⟨.tuple ts, .tuple es (placeAt cx pos), ⟨Ty.okD_tuple.2 (ExprsAt.All.tys hes), hes⟩, fun scS s hf ⟨ss, hs, hss⟩ =>
        hs ▸ fits_tuple (hep scS ss hf hss)⟩
    | .bin op l r, he, hc => do
      have hl : InfTy cx sc l := by obtain ⟨scS, s, hf, a, hl, -, -⟩ := he; exact ⟨scS, a, hf, hl⟩
      have hr : InfTy cx sc r := by obtain ⟨scS, s, hf, a, -, hr, -⟩ := he; exact ⟨scS, a, hf, hr⟩
      let ⟨lt, le, hle, hlp⟩ ← elabExpr sc hsc l ⟨hc.bin.1, hl⟩
      let ⟨rt, re, hre, hrp⟩ ← elabExpr sc hsc r ⟨hc.bin.2, hr⟩
      let ⟨t, e, ok, post⟩ ← elabBin cx pos op lt le hle rt re hre (by
        obtain ⟨scS, s, hf, a, hl, hr, hop⟩ := he; exact ⟨a, s, hlp scS a hf hl, hrp scS a hf hr, hop⟩)
      pure ⟨t, e, ok, fun _ s _ ⟨a, _, _, hop⟩ => post a s hop⟩
    | .un op e, he, hc => do
      have he' : InfTy cx sc e := by obtain ⟨scS, s, hf, ha, -⟩ := he; exact ⟨scS, s, hf, ha⟩
      let ⟨t, e, he'', hep⟩ ← elabExpr sc hsc e ⟨hc.un, he'⟩
      match hop : op with
      | .not =>
        have ht : t = .bool := by
          obtain ⟨scS, s, hf, ha, ho⟩ := he; rw [hop] at ho; exact Fits.bool ((show s = SurfaceTy.con "Bool" [] from ho) ▸ hep scS s hf ha)
        pure ⟨.bool, .not (e.castTy ht), ⟨okD_bool, (ExprAt.all_castTy ht e).2 he''⟩, fun _ s _ ⟨_, ho⟩ => by
          rw [hop] at ho; exact (show s = .con "Bool" [] from ho) ▸ fits_bool⟩
      | .neg =>
        have ht : t = .int := by
          obtain ⟨scS, s, hf, ha, ho⟩ := he; rw [hop] at ho; exact Fits.int ((show s = SurfaceTy.con "Int" [] from ho) ▸ hep scS s hf ha)
        pure ⟨.int, .neg (e.castTy ht), ⟨okD_int, (ExprAt.all_castTy ht e).2 he''⟩, fun _ s _ ⟨_, ho⟩ => by
          rw [hop] at ho; exact (show s = .con "Int" [] from ho) ▸ fits_int⟩
termination_by e _ => (sizeOf e, 0)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; subst_vars; exact sizeOf_call_lt)
    | (apply Prod.Lex.left; subst_vars; simp; try omega)

/-- A call. A built-in named by a literal takes the literal that follows it as the name it holds, and the rest as
its arguments (`elabNamed`). -/
def elabCall (sc : Scope) (hsc : ScopeWithin T g sc) (pos : At) (f : RExpr G) (args : List (RExpr G))
    (h : Inf cx sc (.mk pos (.call f args))) : E (Out T g G (ctx sc) (Post cx sc (.mk pos (.call f args)))) :=
  match hn : namedCall? f args with
  | some ⟨fpos, p, targs, apos, text, rest⟩ =>
    have hs : sizeOf rest < sizeOf args := (namedCall?_eq hn).2.2.2
    elabNamed sc hsc pos f args fpos p targs apos text rest (namedCall?_eq hn).1 (namedCall?_eq hn).2.1
      (namedCall?_eq hn).2.2.1 h
  | none => do
        have hc := h.1
        have he := h.2
        have hf : InfTy cx sc f := by obtain ⟨scS, s, hsf, ps, hf, -⟩ := he; exact ⟨scS, _, hsf, hf⟩
        let ⟨ft, fe, hfe, hfp⟩ ← elabHead sc hsc f ⟨hc.call.1, hf⟩
        have hsome : ft.fn? ≠ none := by
          obtain ⟨scS, _, hsf, _, hf', _⟩ := he
          obtain ⟨ps, r, rfl, -⟩ := (hfp scS _ hsf hf').fn cx.clean hfe.1.2
          simp [Ty.fn?]
        match hv : ft.fn? with
        | none => absurd hv hsome
        | some (ps, r) =>
          have hft := Ty.eq_of_fn? hv
          have hok : Ty.OkD T g (.fn ps r) := hft ▸ hfe.1
          have hargs : ∃ scS ss, ScopeFits T cx.σ sc scS ∧ Typed.HasTys T (Resolved.Typed T cx.σ) scS args ss ∧
              SlotsFit T cx.σ ps ss := by
            obtain ⟨scS, s, hsf, ps', hf', ha⟩ := he
            exact ⟨scS, ps', hsf, ha, (hft ▸ hfp scS _ hsf hf').slots cx.clean hok.2⟩
          have hfo := Ty.okD_fn.1 hok
          let ⟨es, hes⟩ ← elabSlots sc hsc pos ps hfo.1 args ⟨hc.call.2, hargs⟩
          pure ⟨r, .call (fe.castTy hft) es, ⟨hfo.2, (ExprAt.all_castTy hft fe).2 hfe, hes⟩,
            fun scS s hsf ⟨ps', hf', _⟩ => by
              obtain ⟨ps'', r', he', -, hr⟩ := (hft ▸ hfp scS _ hsf hf').fn cx.clean (hft ▸ hfe.1.2)
              cases he'
              exact hr⟩
termination_by (sizeOf f + sizeOf args + 1, 1)
decreasing_by all_goals (apply Prod.Lex.left; omega)

/-- A call of a built-in named by the literal `text`: the built-in holds the name, and takes `rest`. -/
def elabNamed (sc : Scope) (hsc : ScopeWithin T g sc) (pos : At) (f : RExpr G) (args : List (RExpr G)) (fpos : At)
    (p : Prim) (targs : List SurfaceTy) (apos : At) (text : String) (rest : List (RExpr G))
    (hf : f = .mk fpos (.global (.prim p) targs)) (ha : args = .mk apos (.str text) :: rest) (hlit : p.literalName = true)
    (h : Inf cx sc (.mk pos (.call f args))) : E (Out T g G (ctx sc) (Post cx sc (.mk pos (.call f args)))) := do
      let lit ← strLit apos text
      let ⟨ft, fe, hfe, hfp, _⟩ ← elabPrim cx sc fpos targs p (p.litOf hlit lit) (named_core cx hf ha hlit h.2)
        (named_targs cx hf h.1)
      match hv : ft.fn? with
      | none => absurd hv (named_fn cx hf ha hlit h.2 hfp hfe.1.2)
      | some (ps, r) =>
        have hft := Ty.eq_of_fn? hv
        have hok : Ty.OkD T g (.fn ps r) := hft ▸ hfe.1
        have hfo := Ty.okD_fn.1 hok
        let ⟨es, hes⟩ ← elabSlots sc hsc pos ps hfo.1 rest
          ⟨named_rest cx hf ha h.1, named_args cx hf ha hlit h.2 hfp hft hok.2⟩
        pure ⟨r, .call (fe.castTy hft) es, ⟨hfo.2, (ExprAt.all_castTy hft fe).2 hfe, hes⟩,
          named_post cx hf hlit hfp hft (hft ▸ hfe.1.2)⟩
termination_by (sizeOf rest, 4)
decreasing_by all_goals (apply Prod.Lex.right; omega)


/-- A call's head: a built-in as `elabPrim` reads it, so a built-in that keeps a function it is given may stand
there, and any other expression as `elabExpr` does. -/
def elabHead (sc : Scope) (hsc : ScopeWithin T g sc) :
    (f : RExpr G) → Inf cx sc f → E (Out T g G (ctx sc) (HeadPost cx sc f))
  | .mk pos (.global (.prim p) targs), he => do
    let ⟨t, e, ok, post, _⟩ ← elabUnnamed cx sc pos targs p (by obtain ⟨_, s, -, h⟩ := he.2; exact ⟨s, h⟩) he.1.global
    pure ⟨t, e, ok, fun _ s _ h => post s h⟩
  | f, hf => do
    let ⟨t, e, ok, post⟩ ← elabExpr sc hsc f hf
    pure ⟨t, e, ok, fun scS s hs h => (post scS s hs h).head cx.clean⟩
termination_by f _ => (sizeOf f, 1)
decreasing_by all_goals (apply Prod.Lex.right; omega)

/-- A kept function: `close` builds the closure from the data the function captures, its body the elaborated
expression with each variable it reads renamed into a scope of only that data. -/
def elabKept {r : Ty} (sc : Scope) (hsc : ScopeWithin T g sc) (u : Ty) (src : RExpr G)
    (hsrc : src.AllTys (Conv cx) ∧
      ∃ scS s, ScopeFits T cx.σ sc scS ∧ Typed.HasTy T (Resolved.Typed T cx.σ) scS src s ∧ Fits T cx.σ u s)
    (close : {Γ' : List Ty} → At → (env : ExprsAt At G (ctx sc) Γ') → env.All (Ty.OkD T g) →
      Ty.OkD T g (Ty.tuple Γ') → (Ty.tuple Γ').isData = true → (Ty.tuple Γ').holdsFn = false →
      (body : ExprAt At G Γ' u) → body.All (Ty.OkD T g) → E {e : ExprAt At G (ctx sc) r // e.All (Ty.OkD T g)}) :
    E {e : ExprAt At G (ctx sc) r // e.All (Ty.OkD T g)} := do
  let pos := src.pos
  let ⟨u0, x, hx, hxp⟩ ← elabExpr sc hsc src ⟨hsrc.1, by obtain ⟨scS, s, hf, h, -⟩ := hsrc.2; exact ⟨scS, s, hf, h⟩⟩
  have hu0 : u0 = u := by obtain ⟨scS, s, hf, h, hu⟩ := hsrc.2; exact (hxp scS s hf h).eq hu
  have hx := (ExprAt.all_castTy hu0 x).2 hx
  let x := x.castTy hu0
  let used := usesE 0 x
  let bs := captured sc used
  let sc' : Scope := bs.map (·.1)
  have hbs' : ∀ b ∈ bs, b.1.2 ∈ ctx sc := fun b hb => by
    have := List.fst_mem_of_mem_zipIdx (List.mem_filter.1 hb).1
    exact List.mem_map_of_mem this
  have hsc' : ScopeWithin T g sc' := fun t ht => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (by simpa [ctx, sc', List.map_map] using ht :
      t ∈ bs.map (·.1.2))
    exact hsc _ (hbs' b hb)
  let ρ : Ren (ctx sc) (ctx sc') used := fun i _ hi ht => ⟨bs.findIdx (·.2 == i), captured_at hi ht⟩
  let body := x.restrict ρ [] rfl fun _ h => h
  have hbody : body.All (Ty.OkD T g) := ExprAt.all_restrict ρ rfl x _ hx
  have hbs : ∀ b ∈ bs, (ctx sc)[b.2]? = some b.1.2
    | (x, i), hb => by
      have := List.mem_zipIdx_iff_getElem?.1 (List.mem_filter.1 hb).1
      simp [ctx, List.getElem?_map, this]
  have hc : bs.map (·.1.2) = ctx sc' := by simp [ctx, sc']
  let env : ExprsAt At G (ctx sc) (ctx sc') := hc ▸ varsAt bs hbs
  have henv : env.All (Ty.OkD T g) :=
    (ExprsAt.all_cast hc _).2 (varsAt_all bs hbs fun b hb => hsc _ (hbs' b hb))
  if hF : (Ty.tuple (ctx sc')).holdsFn = true then
    if let .mk _ (.var x) := src then
      refuse .keptCapture pos s!"the function kept here is the local function `{x}`, which Lean cannot keep as \
        data: define it at the top level and pass it by name"
    let n := firstHoldingFn sc' (by simpa [Ty.holdsFn] using hF)
    refuse .keptCapture pos s!"a function the spec keeps captures `{n}`, which holds a function Lean cannot keep as \
      data: define the function at the top level and call it by name"
  else if hΓ : (Ty.tuple (ctx sc')).isData = true then
    close pos env henv (Ty.okD_tuple.2 hsc') hΓ (by simpa using hF) body hbody
  else
    let ⟨(n, t), ht⟩ := firstNonData sc' (by simpa [Ty.isData] using hΓ)
    refuse .keptCapture pos s!"a function the spec keeps captures `{n}`, which holds a {showOk T t (hsc' t ht)}, a \
      structure value Lean cannot keep as data: capture only the data the function reads"
termination_by (sizeOf src, 1)
decreasing_by all_goals (apply Prod.Lex.right; omega)

/-- An argument at its parameter's type `t`: a kept function's becomes a closure over the data it captures. -/
def elabSlot (sc : Scope) (hsc : ScopeWithin T g sc) (t : Ty) (ht : Ty.OkD T g t) (src : RExpr G)
    (hsrc' : src.AllTys (Conv cx) ∧
      ∃ scS s, ScopeFits T cx.σ sc scS ∧ Typed.HasTy T (Resolved.Typed T cx.σ) scS src s ∧ SlotFits T cx.σ t s) :
    E {e : ExprAt At G (ctx sc) t // e.All (Ty.OkD T g)} :=
  let pos := src.pos
  have hsrcc := hsrc'.1
  have hsrc := hsrc'.2
  match hk : t.kept? with
  | some (k, u) =>
    have htk := (Ty.eq_of_kept? hk).1
    have hkk := (Ty.eq_of_kept? hk).2
    -- A kept function's argument fits the function it keeps: `toTy` builds no kept function.
    have hsrc' : ∃ scS s, ScopeFits T cx.σ sc scS ∧ Typed.HasTy T (Resolved.Typed T cx.σ) scS src s ∧
        Fits T cx.σ u s := by
      obtain ⟨scS, s, hf, h, w, hw, hrel⟩ := hsrc
      refine ⟨scS, s, hf, h, ?_⟩
      rcases hrel with rfl | ⟨k', -, he⟩
      · have := (toTy_clean cx.clean hw).2
        rw [htk] at this
        simp [Ty.keptFree, hkk] at this
      · rw [htk] at he; cases he; exact hw
    if hc : k = .closure then
      have htk : t = .dsl .closure [u] := hc ▸ htk
      have ht' : Ty.OkD T g (.dsl .closure [u]) := htk ▸ ht
      have hu : Ty.OkD T g u := Ty.okD_dsl ht' u List.mem_cons_self
      elabKept sc hsc u src ⟨hsrcc, hsrc'⟩ fun site env henv hΓw hΓ hF body hbody =>
        if hd : u.isData = true then
          pure ⟨ExprAt.castTy htk.symm (.close site env hΓ hF hd body),
            (ExprAt.all_castTy htk.symm _).2 ⟨ht', hΓw, henv, hbody⟩⟩
        else refuse .structureValue pos s!"a function the spec keeps has the type {showOk T u hu}, which holds a \
          structure value, and a structure value has no constant"
    else if he : k = .effectClosure then
      have htk : t = .dsl .effectClosure [u] := he ▸ htk
      match hf : u.fn? with
      | some (ps, r) =>
        have hfn := Ty.eq_of_fn? hf
        have htk : t = .dsl .effectClosure [.fn ps r] := hfn ▸ htk
        have ht' : Ty.OkD T g (.dsl .effectClosure [.fn ps r]) := htk ▸ ht
        have hu : Ty.OkD T g (Ty.fn ps r) := Ty.okD_dsl ht' _ List.mem_cons_self
        elabKept sc hsc (.fn ps r) src ⟨hsrcc, hfn ▸ hsrc'⟩ fun site env henv hΓw hΓ hF body hbody =>
          if hps : (Ty.tuple ps).isData = true then
            pure ⟨ExprAt.castTy htk.symm (.closeEffect site env hΓ hF hps (Ty.effect_result ht'.1) body),
              (ExprAt.all_castTy htk.symm _).2 ⟨ht', hΓw, henv, hbody⟩⟩
          else refuse .structureValue pos s!"a function the spec keeps takes \
            {showOk T (.tuple ps) (Ty.okD_tuple.2 (Ty.okD_fn.1 hu).1)}, which holds a structure value, and a \
            structure value has no constant"
      | none => absurd hf fun h => by have := Ty.effect_fn (htk ▸ ht).1; rw [h] at this; cases this
    else absurd hkk (by cases k <;> simp_all [Dsl.kept])
  | none => do
    let ⟨u, x, hx, hxp⟩ ← elabExpr sc hsc src ⟨hsrcc, by obtain ⟨scS, s, hf, h, -⟩ := hsrc; exact ⟨scS, s, hf, h⟩⟩
    have hu : u = t := by
      obtain ⟨scS, s, hf, h, w, hw, hrel⟩ := hsrc
      rcases hrel with rfl | ⟨k, hk', rfl⟩
      · exact (hxp scS s hf h).eq hw
      · exact absurd rfl (Ty.kept?_none hk hk')
    pure ⟨x.castTy hu, (ExprAt.all_castTy hu x).2 hx⟩
termination_by (sizeOf src, 2)
decreasing_by all_goals (apply Prod.Lex.right; omega)

def elabSlots (sc : Scope) (hsc : ScopeWithin T g sc) (pos : At) : (ts : List Ty) → (∀ u ∈ ts, Ty.OkD T g u) →
    (es : List (RExpr G)) → (Typed.Expr.AllTyss (Conv cx) es ∧ ∃ scS ss, ScopeFits T cx.σ sc scS ∧
      Typed.HasTys T (Resolved.Typed T cx.σ) scS es ss ∧ SlotsFit T cx.σ ts ss) →
    E {es : ExprsAt At G (ctx sc) ts // es.All (Ty.OkD T g)}
  | [], _, [], _ => pure ⟨.nil, trivial⟩
  | t :: ts, hts, e :: es, ⟨hc, hes⟩ => do
    have he : ∃ scS s, ScopeFits T cx.σ sc scS ∧ Typed.HasTy T (Resolved.Typed T cx.σ) scS e s ∧
        SlotFits T cx.σ t s := by
      obtain ⟨scS, ss, hf, h, hs⟩ := hes
      match ss, h, hs with
      | s :: _, ⟨h1, _⟩, ⟨hs1, _⟩ => exact ⟨scS, s, hf, h1, hs1⟩
    have hrest : ∃ scS ss, ScopeFits T cx.σ sc scS ∧ Typed.HasTys T (Resolved.Typed T cx.σ) scS es ss ∧
        SlotsFit T cx.σ ts ss := by
      obtain ⟨scS, ss, hf, h, hs⟩ := hes
      match ss, h, hs with
      | _ :: ss, ⟨_, h2⟩, ⟨_, hs2⟩ => exact ⟨scS, ss, hf, h2, hs2⟩
    let ⟨x, hx⟩ ← elabSlot sc hsc t (hts t List.mem_cons_self) e ⟨hc.cons.1, he⟩
    let ⟨xs, hxs⟩ ← elabSlots sc hsc pos ts (fun u hu => hts u (List.mem_cons_of_mem _ hu)) es ⟨hc.cons.2, hrest⟩
    pure ⟨.cons x xs, hx, hxs⟩
  | [], _, _ :: _, ⟨_, hes⟩ => absurd hes fun ⟨_, ss, _, h, hs⟩ => by
    match ss, h, hs with
    | [], h, _ => exact h.elim
    | _ :: _, _, hs => exact hs.elim
  | _ :: _, _, [], ⟨_, hes⟩ => absurd hes fun ⟨_, ss, _, h, hs⟩ => by
    match ss, h, hs with
    | [], _, hs => exact hs.elim
    | _ :: _, h, _ => exact h.elim
termination_by _ _ es _ => (sizeOf es, 3)
decreasing_by all_goals (apply Prod.Lex.left; subst_vars; simp; try omega)

def elabPatch (sc : Scope) (hsc : ScopeWithin T g sc) (pos : At) : (ts : List Ty) → (∀ u ∈ ts, Ty.OkD T g u) →
    (fs : List (Option (RExpr G))) → (Typed.Expr.AllTysOpts (Conv cx) fs ∧ ∃ scS ss, ScopeFits T cx.σ sc scS ∧
      Typed.OptsTy T (Resolved.Typed T cx.σ) scS fs ss ∧ SlotsFit T cx.σ ts ss) →
    E {p : PatchAt At G (ctx sc) ts // p.All (Ty.OkD T g)}
  | _ :: ts, hts, none :: fs, ⟨hc, hfs⟩ => do
    have hrest : ∃ scS ss, ScopeFits T cx.σ sc scS ∧ Typed.OptsTy T (Resolved.Typed T cx.σ) scS fs ss ∧
        SlotsFit T cx.σ ts ss := by
      obtain ⟨scS, ss, hf, h, hs⟩ := hfs
      match ss, h, hs with
      | _ :: ss, h2, ⟨_, hs2⟩ => exact ⟨scS, ss, hf, h2, hs2⟩
    let ⟨rest, hrest⟩ ← elabPatch sc hsc pos ts (fun u hu => hts u (List.mem_cons_of_mem _ hu)) fs ⟨hc.none, hrest⟩
    pure ⟨.keep rest, hrest⟩
  | t :: ts, hts, some e :: fs, ⟨hc, hfs⟩ => do
    have he : ∃ scS s, ScopeFits T cx.σ sc scS ∧ Typed.HasTy T (Resolved.Typed T cx.σ) scS e s ∧
        SlotFits T cx.σ t s := by
      obtain ⟨scS, ss, hf, h, hs⟩ := hfs
      match ss, h, hs with
      | s :: _, ⟨h1, _⟩, ⟨hs1, _⟩ => exact ⟨scS, s, hf, h1, hs1⟩
    have hrest : ∃ scS ss, ScopeFits T cx.σ sc scS ∧ Typed.OptsTy T (Resolved.Typed T cx.σ) scS fs ss ∧
        SlotsFit T cx.σ ts ss := by
      obtain ⟨scS, ss, hf, h, hs⟩ := hfs
      match ss, h, hs with
      | _ :: ss, ⟨_, h2⟩, ⟨_, hs2⟩ => exact ⟨scS, ss, hf, h2, hs2⟩
    let ⟨rest, hrest⟩ ← elabPatch sc hsc pos ts (fun u hu => hts u (List.mem_cons_of_mem _ hu)) fs ⟨hc.some.2, hrest⟩
    let ⟨x, hx⟩ ← elabSlot sc hsc t (hts t List.mem_cons_self) e ⟨hc.some.1, he⟩
    pure ⟨.set x rest, hx, hrest⟩
  | [], _, [], _ => pure ⟨.nil, trivial⟩
  | [], _, f :: _, ⟨_, hfs⟩ => absurd hfs fun ⟨_, ss, _, h, hs⟩ => by
    rcases ss with _ | ⟨_, _⟩ <;> rcases f with _ | _ <;> simp_all [Typed.OptsTy, SlotsFit]
  | _ :: _, _, [], ⟨_, hfs⟩ => absurd hfs fun ⟨_, ss, _, h, hs⟩ => by
    rcases ss with _ | ⟨_, _⟩ <;> simp_all [Typed.OptsTy, SlotsFit]
termination_by _ _ fs _ => (sizeOf fs, 3)
decreasing_by all_goals (apply Prod.Lex.left; subst_vars; simp; try omega)

def elabExprs (sc : Scope) (hsc : ScopeWithin T g sc) : (es : List (RExpr G)) →
    (Typed.Expr.AllTyss (Conv cx) es ∧ ∃ scS ss, ScopeFits T cx.σ sc scS ∧
      Typed.HasTys T (Resolved.Typed T cx.σ) scS es ss) → E (Outs T g G (ctx sc) fun ts => ∀ scS ss, ScopeFits T cx.σ sc scS →
      Typed.HasTys T (Resolved.Typed T cx.σ) scS es ss → Fitss T cx.σ ts ss)
  | [], _ => pure ⟨[], .nil, trivial, fun _ ss _ h => by match ss, h with | [], _ => trivial⟩
  | e :: es, ⟨hc, hes⟩ => do
    have he : InfTy cx sc e := by
      obtain ⟨scS, ss, hf, h⟩ := hes
      match ss, h with
      | s :: _, ⟨h1, _⟩ => exact ⟨scS, s, hf, h1⟩
    have hrest : ∃ scS ss, ScopeFits T cx.σ sc scS ∧ Typed.HasTys T (Resolved.Typed T cx.σ) scS es ss := by
      obtain ⟨scS, ss, hf, h⟩ := hes
      match ss, h with
      | _ :: ss, ⟨_, h2⟩ => exact ⟨scS, ss, hf, h2⟩
    let ⟨t, x, hx, hxp⟩ ← elabExpr sc hsc e ⟨hc.cons.1, he⟩
    let ⟨ts, xs, hxs, hxsp⟩ ← elabExprs sc hsc es ⟨hc.cons.2, hrest⟩
    pure ⟨t :: ts, .cons x xs, ⟨hx, hxs⟩, fun scS ss hf h => by
      match ss, h with
      | s :: ss, ⟨h1, h2⟩ => exact ⟨hxp scS s hf h1, hxsp scS ss hf h2⟩⟩
termination_by es _ => (sizeOf es, 3)
decreasing_by all_goals (apply Prod.Lex.left; subst_vars; simp; try omega)

def elabItems (sc : Scope) (hsc : ScopeWithin T g sc) (t : Ty) (ht : Ty.OkD T g t) :
    (es : List (RExpr G)) → (Typed.Expr.AllTyss (Conv cx) es ∧
      ∃ scS sI, ScopeFits T cx.σ sc scS ∧ Typed.EachTy T (Resolved.Typed T cx.σ) scS es sI ∧
      Fits T cx.σ t sI) → E {xs : ItemsAt At G (ctx sc) t // xs.All (Ty.OkD T g)}
  | [], _ => pure ⟨.nil, trivial⟩
  | e :: es, ⟨hc, hes⟩ => do
    have he : InfTy cx sc e := by obtain ⟨scS, sI, hf, ⟨hu, -⟩, -⟩ := hes; exact ⟨scS, sI, hf, hu⟩
    have hrest : ∃ scS sI, ScopeFits T cx.σ sc scS ∧ Typed.EachTy T (Resolved.Typed T cx.σ) scS es sI ∧
        Fits T cx.σ t sI := by
      obtain ⟨scS, sI, hf, ⟨-, h⟩, ht⟩ := hes; exact ⟨scS, sI, hf, h, ht⟩
    let ⟨u, x, hx, hxp⟩ ← elabExpr sc hsc e ⟨hc.cons.1, he⟩
    have hu : u = t := by obtain ⟨scS, sI, hf, ⟨h, -⟩, ht⟩ := hes; exact (hxp scS sI hf h).eq ht
    let ⟨xs, hxs⟩ ← elabItems sc hsc t ht es ⟨hc.cons.2, hrest⟩
    pure ⟨.cons (x.castTy hu) xs, (ExprAt.all_castTy hu x).2 hx, hxs⟩
termination_by es _ => (sizeOf es, 3)
decreasing_by all_goals (apply Prod.Lex.left; subst_vars; simp; try omega)

def elabBlock (sc : Scope) (hsc : ScopeWithin T g sc) (pos : At) : (stmts : List (Typed.Stmt (Resolved G) SurfaceTy)) →
    (Typed.Stmt.AllTyss (Conv cx) stmts ∧
      ∃ scS s, ScopeFits T cx.σ sc scS ∧ Typed.StmtsTy T (Resolved.Typed T cx.σ) scS stmts s) →
    E (Out T g G (ctx sc) fun t => ∀ scS s, ScopeFits T cx.σ sc scS →
      Typed.StmtsTy T (Resolved.Typed T cx.σ) scS stmts s → Fits T cx.σ t s)
  | [], ⟨_, hs⟩ => absurd hs fun ⟨_, _, _, h⟩ => h
  | [.expr e], ⟨hc, hs⟩ => elabExpr sc hsc e ⟨hc.expr.1, hs⟩
  | [.let_ p pat value], ⟨hc, hs⟩ => do
    have hv : InfTy cx sc value := by obtain ⟨scS, s, hf, Δ, hv, -⟩ := hs; exact ⟨scS, s, hf, hv⟩
    let ⟨t, x, hx, hxp⟩ ← elabExpr sc hsc value ⟨hc.let_.1, hv⟩
    have hp : ∃ tS Δ, Fits T cx.σ t tS ∧ Typed.PatTy T tS pat Δ := by
      obtain ⟨scS, s, hf, Δ, hv, hp⟩ := hs; exact ⟨s, Δ, hxp scS s hf hv, hp⟩
    let o ← elabPatTop T cx.table cx.σ cx.clean p t hx.1 pat hp
    let _ ← irrefutable p o.pat
    pure ⟨t, x, hx, fun scS s hf ⟨_, hv, _⟩ => hxp scS s hf hv⟩
  | .expr e :: s0 :: rest, ⟨hc, hs⟩ => do
    have he : InfTy cx sc e := by
      match hs with
      | ⟨scS, _, hf, u, he, _⟩ => exact ⟨scS, u, hf, he⟩
    let ⟨t, x, hx, hxp⟩ ← elabExpr sc hsc e ⟨hc.expr.1, he⟩
    have hrest : ∃ scS s, ScopeFits T cx.σ (("", t) :: sc) scS ∧ Typed.StmtsTy T (Resolved.Typed T cx.σ) scS (s0 :: rest) s := by
      match hs with
      | ⟨scS, s, hf, u, he, hr⟩ =>
        exact ⟨("", u) :: scS, s, ScFits.fits (Δ := [("", t)]) (ΔS := [("", u)]) ⟨rfl, hxp scS u hf he, trivial⟩ hf, hr⟩
    let ⟨r, body, hbody, hbp⟩ ← elabBlock (("", t) :: sc) (ScopeWithin.cons hx.1 hsc) pos (s0 :: rest) ⟨hc.expr.2, hrest⟩
    pure ⟨r, .let_ x body, ⟨hbody.1, hx, hbody⟩, fun scS s hf h => by
      match h with
      | ⟨u, he, hr⟩ =>
        exact hbp _ s (ScFits.fits (Δ := [("", t)]) (ΔS := [("", u)]) ⟨rfl, hxp scS u hf he, trivial⟩ hf) hr⟩
  | .let_ p pat value :: s0 :: rest, ⟨hc, hs⟩ => do
    have hv : InfTy cx sc value := by
      match hs with
      | ⟨scS, _, hf, u, _, hv, _⟩ => exact ⟨scS, u, hf, hv⟩
    let ⟨t, x, hx, hxp⟩ ← elabExpr sc hsc value ⟨hc.let_.1, hv⟩
    have hp : ∃ tS Δ, Fits T cx.σ t tS ∧ Typed.PatTy T tS pat Δ := by
      match hs with
      | ⟨scS, _, hf, u, Δ, hv, hp, _⟩ => exact ⟨u, Δ, hxp scS u hf hv, hp⟩
    match hpat : pat with
    | .mk _ (.var n) =>
      have hrest : ∃ scS s, ScopeFits T cx.σ ((n, t) :: sc) scS ∧
          Typed.StmtsTy T (Resolved.Typed T cx.σ) scS (s0 :: rest) s := by
        subst hpat
        match hs with
        | ⟨scS, s, hf, u, Δ, hv, hp, hr⟩ =>
          simp only [Typed.PatTy, Typed.PatNodeTy] at hp
          subst hp
          exact ⟨_, s, ScFits.fits (Δ := [(n, t)]) (ΔS := [(n, u)]) ⟨rfl, hxp scS u hf hv, trivial⟩ hf, hr⟩
      let ⟨r, body, hbody, hbp⟩ ← elabBlock ((n, t) :: sc) (ScopeWithin.cons hx.1 hsc) pos (s0 :: rest) ⟨hc.let_.2, hrest⟩
      pure ⟨r, .let_ x body, ⟨hbody.1, hx, hbody⟩, fun scS s hf h => by
        subst hpat
        match h with
        | ⟨u, Δ, hv, hp, hr⟩ =>
          simp only [Typed.PatTy, Typed.PatNodeTy] at hp
          subst hp
          exact hbp _ s (ScFits.fits (Δ := [(n, t)]) (ΔS := [(n, u)]) ⟨rfl, hxp scS u hf hv, trivial⟩ hf) hr⟩
    | _ =>
      let o ← elabPatTop T cx.table cx.σ cx.clean p t hx.1 pat hp
      let ⟨hex⟩ ← irrefutable p o.pat
      have hrest : ∃ scS s, ScopeFits T cx.σ (o.Δ ++ sc) scS ∧ Typed.StmtsTy T (Resolved.Typed T cx.σ) scS (s0 :: rest) s := by
        match hs with
        | ⟨scS, s, hf, u, Δ, hv, hp, hr⟩ =>
          exact ⟨Δ ++ scS, s, (o.fits u Δ (hxp scS u hf hv) hp).fits hf, hr⟩
      let ⟨r, body, hbody, hbp⟩ ← elabBlock (o.Δ ++ sc) (o.ok.append hsc) pos (s0 :: rest) ⟨hc.let_.2, hrest⟩
      pure ⟨r, .case x (.cons o.pat (ctx_append o.Δ sc ▸ body) .nil) hex (placeAt cx p),
        ⟨hbody.1, hx, (ExprAt.all_cast (ctx_append o.Δ sc) body).2 hbody, trivial⟩, fun scS s hf h => by
          match h with
          | ⟨u, Δ, hv, hp, hr⟩ => exact hbp _ s ((o.fits u Δ (hxp scS u hf hv) hp).fits hf) hr⟩
termination_by stmts _ => (sizeOf stmts, 3)
decreasing_by all_goals (apply Prod.Lex.left; subst_vars; simp; try omega)

def elabClauses (sc : Scope) (hsc : ScopeWithin T g sc) (pos : At) (st r : Ty) (hst : Ty.OkD T g st)
    (hr : Ty.OkD T g r) (sts : List Ty)
    (pat : (alt : List Typed.Pat) → (∃ tsS Δ, Fitss T cx.σ sts tsS ∧ Typed.PatsTy T tsS alt Δ) →
      E (AltOut T cx.σ g st sts alt)) :
    (cs : List (Typed.Clause (Resolved G) SurfaceTy)) →
    (Typed.Clause.AllTyss (Conv cx) cs ∧ ∃ scS tsS rS, ScopeFits T cx.σ sc scS ∧ Fitss T cx.σ sts tsS ∧
      Fits T cx.σ r rS ∧ Typed.ClausesTy T (Resolved.Typed T cx.σ) scS tsS rS cs) →
    E ((sh : List Shape) × (ne : Bool) × {cs : ClausesAt At G (ctx sc) st r sh ne // cs.All (Ty.OkD T g)})
  | [], _ => pure ⟨[], _, .nil, trivial⟩
  | .mk alts guard body :: rest, ⟨hc, hcs⟩ => do
    have hcb := hc.cons
    have hrest : ∃ scS tsS rS, ScopeFits T cx.σ sc scS ∧ Fitss T cx.σ sts tsS ∧ Fits T cx.σ r rS ∧
        Typed.ClausesTy T (Resolved.Typed T cx.σ) scS tsS rS rest := by
      obtain ⟨scS, tsS, rS, hf, hts, hr, h⟩ := hcs
      cases guard with
      | none => obtain ⟨_, _, _, h⟩ := h; exact ⟨scS, tsS, rS, hf, hts, hr, h⟩
      | some _ => obtain ⟨_, _, _, _, h⟩ := h; exact ⟨scS, tsS, rS, hf, hts, hr, h⟩
    let rest ← elabClauses sc hsc pos st r hst hr sts pat rest ⟨hcb.2.2, hrest⟩
    -- What each alternative binds is typed as the first's: the body is typed in the scope the first binds.
    have hbody : ∀ alt ∈ alts, (∃ tsS Δ, Fitss T cx.σ sts tsS ∧ Typed.PatsTy T tsS alt Δ) ∧
        ∀ alt1 alts', alts = alt1 :: alts' → ∀ (o : AltOut T cx.σ g st sts alt1), ∃ scS' rS,
          ScopeFits T cx.σ (o.Δ ++ sc) scS' ∧ Fits T cx.σ r rS ∧ Typed.HasTy T (Resolved.Typed T cx.σ) scS' body rS ∧
          ∀ g', guard = some g' → Typed.HasTy T (Resolved.Typed T cx.σ) scS' g' (.con "Bool" []) := by
      intro alt halt
      obtain ⟨scS, tsS, rS, hf, hts, hr, h⟩ := hcs
      have hc : ∃ ΔS, Typed.AltsTy T tsS alts ΔS ∧ Typed.HasTy T (Resolved.Typed T cx.σ) (ΔS ++ scS) body rS ∧
          ∀ g', guard = some g' → Typed.HasTy T (Resolved.Typed T cx.σ) (ΔS ++ scS) g' (.con "Bool" []) := by
        cases guard with
        | none => obtain ⟨ΔS, ha, hb, -⟩ := h; exact ⟨ΔS, ha, hb, fun _ h => nomatch h⟩
        | some g => obtain ⟨ΔS, ha, hg, hb, -⟩ := h; exact ⟨ΔS, ha, hb, fun _ h => by cases h; exact hg⟩
      obtain ⟨ΔS, ha, hb, hg⟩ := hc
      refine ⟨?_, fun alt1 alts' he o => ?_⟩
      · cases alts with
        | nil => cases halt
        | cons a as =>
          rcases List.mem_cons.1 halt with rfl | halt
          · exact ⟨tsS, ΔS, hts, ha.1⟩
          · obtain ⟨Δ', h'⟩ := ha.2 alt halt; exact ⟨tsS, Δ', hts, h'⟩
      · subst he
        exact ⟨ΔS ++ scS, rS, (o.fits tsS ΔS hts ha.1).fits hf, hr, hb, hg⟩
    match halts : alts with
    | [] => fail pos "a clause has no pattern"
    | alt1 :: alts' =>
      let o1 ← pat alt1 (hbody alt1 (by rw [halts]; exact List.mem_cons_self)).1
      let outs ← (alt1 :: alts').attach.mapM fun ⟨alt, halt⟩ => do
        let o ← pat alt (hbody alt (halts ▸ halt)).1
        pure (⟨alt, o⟩ : (alt : List Typed.Pat) × AltOut T cx.σ g st sts alt)
      if hsame : outs.all (sameBinds ·.2.Δ o1.Δ) = true then
        have hfit := (hbody alt1 (by rw [halts]; exact List.mem_cons_self)).2 alt1 alts' halts o1
        let elabAlt (o : (alt : List Typed.Pat) × AltOut T cx.σ g st sts alt) (ho : o ∈ outs)
            (rest : (sh : List Shape) × (ne : Bool) × {cs : ClausesAt At G (ctx sc) st r sh ne // cs.All (Ty.OkD T g)}) :
            E ((sh : List Shape) × (ne : Bool) × {cs : ClausesAt At G (ctx sc) st r sh ne // cs.All (Ty.OkD T g)}) := do
          have hf : ∃ scS' rS, ScopeFits T cx.σ (o.2.Δ ++ sc) scS' ∧ Fits T cx.σ r rS ∧
              Typed.HasTy T (Resolved.Typed T cx.σ) scS' body rS ∧
              ∀ g', guard = some g' → Typed.HasTy T (Resolved.Typed T cx.σ) scS' g' (.con "Bool" []) := by
            obtain ⟨scS', rS, hsf, hr, hb, hg⟩ := hfit
            exact ⟨scS', rS, ScopeFits.same (List.all_eq_true.1 hsame o ho) hsf, hr, hb, hg⟩
          have hsc' := o.2.ok.append hsc
          let ⟨bt, be, hbe, hbp⟩ ← elabExpr (o.2.Δ ++ sc) hsc' body
            ⟨hcb.1, by obtain ⟨scS', rS, hsf, -, hb, -⟩ := hf; exact ⟨scS', rS, hsf, hb⟩⟩
          have hbt : bt = r := by obtain ⟨scS', rS, hsf, hr, hb, -⟩ := hf; exact (hbp scS' rS hsf hb).eq hr
          have hbe := (ExprAt.all_castTy hbt be).2 hbe
          let be := be.castTy hbt
          have hbe' := (ExprAt.all_cast (ctx_append o.2.Δ sc) be).2 hbe
          let be := ctx_append o.2.Δ sc ▸ be
          match hg : guard with
          | none => pure ⟨_, _, .cons o.2.pat be rest.2.2.1, hbe', rest.2.2.2⟩
          | some g =>
            let ⟨gt, ge, hge, hgp⟩ ← elabExpr (o.2.Δ ++ sc) hsc' g
              ⟨hcb.2.1 g hg, by obtain ⟨scS', rS, hsf, -, -, hg'⟩ := hf; exact ⟨scS', _, hsf, hg' g hg⟩⟩
            have hgt : gt = .bool := by
              obtain ⟨scS', rS, hsf, -, -, hg'⟩ := hf
              exact Fits.bool (hgp scS' _ hsf (hg' g hg))
            have hge' := (ExprAt.all_cast (ctx_append o.2.Δ sc) (ge.castTy hgt)).2 ((ExprAt.all_castTy hgt ge).2 hge)
            let ge := ctx_append o.2.Δ sc ▸ ge.castTy hgt
            pure ⟨_, _, .guarded o.2.pat ge be rest.2.2.1, hge', hbe', rest.2.2.2⟩
        outs.attach.foldrM (fun ⟨o, ho⟩ r => elabAlt o ho r) rest
      else fail pos "alternatives bind different variables"
termination_by cs _ => (sizeOf cs, 3)
decreasing_by all_goals (apply Prod.Lex.left; subst_vars; simp; try omega)
end

end Exprs

end Tazuna.Ir.Elab
