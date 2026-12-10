import Tazuna.Ir.TyRel

/-! A well-formed source type: every name names a type at as many arguments as it takes, each type variable is one the
reader binds, and a hole stands only where one may. `toTy` reads every such type without failing. -/

namespace Tazuna.Ir.Elab

open Surface (SurfaceTy)

section
variable (T : List TypeDecl)

mutual
/-- The type names only types, each at as many arguments as it takes (`conArity`), only type variables `V` holds, and
holes only where `holes` allows them. -/
def WfTy (V : String → Prop) (holes : Bool) : SurfaceTy → Prop
  | .con n args => conArity T n = some args.length ∧ WfTys V holes args
  | .fn ps r => WfTys V holes ps ∧ WfTy V holes r
  | .tuple ts => WfTys V holes ts
  | .var n => V n
  | .hole _ => holes = true
def WfTys (V : String → Prop) (holes : Bool) : List SurfaceTy → Prop
  | [] => True
  | t :: ts => WfTy V holes t ∧ WfTys V holes ts
end

end

variable {T : List TypeDecl}

theorem wfTys_iff {V : String → Prop} {holes : Bool} : (ts : List SurfaceTy) →
    WfTys T V holes ts ↔ ∀ t ∈ ts, WfTy T V holes t
  | [] => by simp [WfTys]
  | t :: ts => by simp [WfTys, wfTys_iff ts]

mutual
theorem WfTy.mono {V V' : String → Prop} {holes : Bool} (hV : ∀ n, V n → V' n) :
    (s : SurfaceTy) → WfTy T V holes s → WfTy T V' holes s
  | .con _ args, ⟨ha, hs⟩ => ⟨ha, WfTys.mono hV args hs⟩
  | .fn ps r, ⟨hp, hr⟩ => ⟨WfTys.mono hV ps hp, WfTy.mono hV r hr⟩
  | .tuple ts, h => WfTys.mono hV ts h
  | .var n, h => hV n h
  | .hole _, h => h
theorem WfTys.mono {V V' : String → Prop} {holes : Bool} (hV : ∀ n, V n → V' n) :
    (ss : List SurfaceTy) → WfTys T V holes ss → WfTys T V' holes ss
  | [], _ => trivial
  | s :: ss, ⟨h, hs⟩ => ⟨WfTy.mono hV s h, WfTys.mono hV ss hs⟩
end

mutual
/-- A type the IR writes that `writtenTyError` passes is well formed, its type variables aside. -/
theorem writtenTyError_wf {holes : Bool} : (s : SurfaceTy) → writtenTyError T holes s = none →
    WfTy T (fun _ => True) holes s
  | .con n args, h => by
    simp only [writtenTyError] at h
    split at h
    · cases h
    · rename_i k hk
      split at h
      · cases h
      · rename_i hl
        have hk' : k = args.length := by simpa using hl
        exact ⟨hk' ▸ hk, writtenTysError_wf args fun a ha =>
          List.findSome?_eq_none_iff.1 h ⟨a, ha⟩ (List.mem_attach _ _)⟩
  | .fn ps r, h => by
    simp only [writtenTyError, Option.or_eq_none_iff] at h
    exact ⟨writtenTysError_wf ps fun a ha => List.findSome?_eq_none_iff.1 h.1 ⟨a, ha⟩ (List.mem_attach _ _),
      writtenTyError_wf r h.2⟩
  | .tuple ts, h => by
    simp only [writtenTyError] at h
    exact writtenTysError_wf ts fun a ha => List.findSome?_eq_none_iff.1 h ⟨a, ha⟩ (List.mem_attach _ _)
  | .var _, _ => trivial
  | .hole _, h => by
    simp only [writtenTyError] at h
    cases holes
    · cases h
    · rfl
theorem writtenTysError_wf {holes : Bool} : (ss : List SurfaceTy) → (∀ s ∈ ss, writtenTyError T holes s = none) →
    WfTys T (fun _ => True) holes ss
  | [], _ => trivial
  | s :: ss, h => ⟨writtenTyError_wf s (h s List.mem_cons_self),
      writtenTysError_wf ss fun a ha => h a (List.mem_cons_of_mem _ ha)⟩
end

theorem foldl_mem {α : Type} {n : String} {g : List String → α → List String} (hg : ∀ acc x, n ∈ acc → n ∈ g acc x) :
    (l : List α) → (acc : List String) → n ∈ acc → n ∈ l.foldl g acc
  | [], _, h => h
  | x :: l, acc, h => foldl_mem hg l (g acc x) (hg acc x h)

theorem foldl_mem_of {α : Type} {n : String} {g : List String → α → List String} (hg : ∀ acc x, n ∈ acc → n ∈ g acc x)
    {x0 : α} (hx : ∀ acc, n ∈ g acc x0) : (l : List α) → x0 ∈ l → (acc : List String) → n ∈ l.foldl g acc
  | x :: l, hm, acc => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact foldl_mem hg l _ (hx acc)
    · exact foldl_mem_of hg hx l hm (g acc x)

theorem mem_tvarsOf {n : String} : (s : SurfaceTy) → (acc : List String) → n ∈ acc → n ∈ tvarsOf acc s
  | .var m, acc, h => by
    unfold tvarsOf
    split
    · exact h
    · exact List.mem_append_left _ h
  | .con _ args, acc, h => by
    unfold tvarsOf
    exact foldl_mem (fun acc ⟨a, _⟩ h => mem_tvarsOf a acc h) _ _ h
  | .tuple args, acc, h => by
    unfold tvarsOf
    exact foldl_mem (fun acc ⟨a, _⟩ h => mem_tvarsOf a acc h) _ _ h
  | .fn ps r, acc, h => by
    unfold tvarsOf
    exact mem_tvarsOf r _ (foldl_mem (fun acc ⟨a, _⟩ h => mem_tvarsOf a acc h) _ _ h)
  | .hole _, acc, h => by unfold tvarsOf; exact h
termination_by s => sizeOf s
decreasing_by
  all_goals first
    | (have := List.sizeOf_lt_of_mem (by assumption : _ ∈ args); simp; omega)
    | (have := List.sizeOf_lt_of_mem (by assumption : _ ∈ ps); simp; omega)
    | (simp; omega)

/-- Each type variable of a type is one `tvarsOf` collects, whatever it starts from. -/
theorem wfTy_tvarsOf {holes : Bool} : (s : SurfaceTy) → WfTy T (fun _ => True) holes s →
    WfTy T (fun n => ∀ acc, n ∈ tvarsOf acc s) holes s
  | .var m, _ => fun acc => by
    unfold tvarsOf
    split
    · rename_i h; simpa using h
    · simp
  | .con _ args, ⟨ha, hs⟩ => ⟨ha, (wfTys_iff args).2 fun a hm => WfTy.mono (fun n hn acc => by
      unfold tvarsOf
      exact foldl_mem_of (x0 := ⟨a, hm⟩) (fun acc ⟨b, _⟩ h => mem_tvarsOf b acc h) hn _ (List.mem_attach _ _) acc)
      a (wfTy_tvarsOf a ((wfTys_iff args).1 hs a hm))⟩
  | .tuple args, hs => (wfTys_iff args).2 fun a hm => WfTy.mono (fun n hn acc => by
      unfold tvarsOf
      exact foldl_mem_of (x0 := ⟨a, hm⟩) (fun acc ⟨b, _⟩ h => mem_tvarsOf b acc h) hn _ (List.mem_attach _ _) acc)
      a (wfTy_tvarsOf a ((wfTys_iff args).1 hs a hm))
  | .fn ps r, ⟨hp, hr⟩ => ⟨(wfTys_iff ps).2 fun a hm => WfTy.mono (fun n hn acc => by
      unfold tvarsOf
      exact mem_tvarsOf r _ (foldl_mem_of (x0 := ⟨a, hm⟩) (fun acc ⟨b, _⟩ h => mem_tvarsOf b acc h) hn _
        (List.mem_attach _ _) acc))
      a (wfTy_tvarsOf a ((wfTys_iff ps).1 hp a hm)),
    WfTy.mono (fun n hn acc => by unfold tvarsOf; exact hn _) r (wfTy_tvarsOf r hr)⟩
  | .hole _, h => h
termination_by s => sizeOf s
decreasing_by
  all_goals first
    | (have := List.sizeOf_lt_of_mem hm; simp; omega)
    | (simp; omega)

theorem opaque_make {o : OpaqueType} (ho : o ∈ opaqueTypes) {args : List Ty} (hl : args.length = o.params.length) :
    ∃ t, o.make args = some t := by
  simp only [opaqueTypes, List.mem_append, List.mem_map, List.mem_filter] at ho
  rcases ho with ⟨x, -, rfl⟩ | ⟨k, -, rfl⟩
  · cases x <;> rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp_all [Opaque.type]
  · exact ⟨.dsl k args, by simp [hl]⟩

theorem index_of_find {α : Type} {p : α → Bool} {l : List α} {a : α} (h : l.find? p = some a) :
    ∃ i, l.findIdx? p = some i ∧ l[i]? = some a := by
  rw [List.find?_eq_bind_findIdx?_getElem?] at h
  obtain ⟨i, hi, he⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨i, hi, he⟩

/-- A name no built-in type has names the opaque type it finds. -/
theorem conArity_opaque {n : String} (hb : builtinName n = false) {m : Nat}
    (h : (opaqueTypes.find? (·.qualified == n)).map (·.params.length) = some m) : conArity T n = some m := by
  simp only [builtinName, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hb
  have e1 : (n == "Int") = false := by simpa using hb.1.1.1
  have e2 : (n == "String") = false := by simpa using hb.1.1.2
  have e3 : (n == "Bool") = false := by simpa using hb.1.2
  have e4 : (n == "List") = false := by simpa using hb.2
  simp only [conArity, e1, e2, e3, e4, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  cases ho : opaqueTypes.find? (·.qualified == n) with
  | none => rw [ho] at h; cases h
  | some o => rw [ho] at h; exact h

/-- A declaration of a well-formed table names itself at as many arguments as it has parameters. -/
theorem conArity_decl (hT : TableOk T) {i : Nat} {d : TypeDecl} (hd : T[i]? = some d) :
    conArity T d.name = some d.params.length := by
  obtain ⟨hi, hb, ho⟩ := hT.name_decl hd
  have hfind : opaqueTypes.find? (·.qualified == d.name) = none := by
    cases h : opaqueTypes.find? (·.qualified == d.name) with
    | none => rfl
    | some o =>
      obtain ⟨t, ht⟩ := opaque_make (List.mem_of_find?_eq_some h) (args := List.replicate o.params.length .int)
        (by simp)
      have := ho (List.replicate o.params.length .int)
      simp [opaqueTy?, h, ht] at this
  simp only [builtinName, Bool.or_eq_false_iff] at hb
  simp only [conArity, hb.1.1.1, hb.1.1.2, hb.1.2, hb.2, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hfind]
  rw [List.find?_eq_bind_findIdx?_getElem?]
  simp only [typeIndex] at hi
  simp [hi, hd]

/-- `Nil`, the first declaration of a well-formed table, takes no arguments. -/
theorem conArity_nil (hT : TableOk T) : conArity T "Nil" = some 0 := conArity_decl hT hT.nil

theorem opaque_dsl_arity : Dsl.all.all (fun k => k.kept ||
    (opaqueTypes.find? (·.qualified == DslModule.tazuna.name ++ "." ++ k.name)).map (·.params.length) ==
      some k.decl.2.1.length) = true := by decide

/-- The `tazuna` type a kind other than a kept one names takes as many arguments as the kind. -/
theorem conArity_dsl {k : Dsl} (hk : k.kept = false) :
    conArity T (DslModule.tazuna.name ++ "." ++ k.name) = some k.decl.2.1.length := by
  have h := List.all_eq_true.1 opaque_dsl_arity k (Dsl.mem_all k)
  have hb := List.all_eq_true.1 builtin_dsl k (Dsl.mem_all k)
  simp only [hk, Bool.false_or, beq_iff_eq, Bool.not_eq_true'] at h hb
  exact conArity_opaque hb h

section
variable {σ : List (String × Ty)} {V : String → Prop}

mutual
/-- `toTy` reads every well-formed type without a hole whose type variables `σ` binds. -/
theorem toTy_ok (hV : ∀ n, V n → ∃ u, σ.lookup n = some u) : (s : SurfaceTy) → WfTy T V false s →
    ∃ u, toTy T σ s = .ok u
  | .con n args, ⟨ha, hs⟩ => by
    obtain ⟨us, hus⟩ := toTys_ok hV args hs
    have hlen := List.mapM_except_length args hus
    by_cases h1 : n = "Int" ∧ args = []
    · obtain ⟨rfl, rfl⟩ := h1; exact ⟨_, toTy.eq_1 T σ⟩
    by_cases h2 : n = "String" ∧ args = []
    · obtain ⟨rfl, rfl⟩ := h2; exact ⟨_, toTy.eq_2 T σ⟩
    by_cases h3 : n = "Bool" ∧ args = []
    · obtain ⟨rfl, rfl⟩ := h3; exact ⟨_, toTy.eq_3 T σ⟩
    by_cases h4 : ∃ t, n = "List" ∧ args = [t]
    · obtain ⟨t, rfl, rfl⟩ := h4
      obtain ⟨u, hu⟩ := toTy_ok hV t hs.1
      exact ⟨_, by rw [toTy_list, hu]; rfl⟩
    have hInt : n ≠ "Int" := fun e => h1 ⟨e, by
      subst e; simp [conArity] at ha; exact List.eq_nil_of_length_eq_zero ha.symm⟩
    have hStr : n ≠ "String" := fun e => h2 ⟨e, by
      subst e; simp [conArity] at ha; exact List.eq_nil_of_length_eq_zero ha.symm⟩
    have hBool : n ≠ "Bool" := fun e => h3 ⟨e, by
      subst e; simp [conArity] at ha; exact List.eq_nil_of_length_eq_zero ha.symm⟩
    have hList : n ≠ "List" := fun e => h4 (by
      subst e; simp [conArity] at ha
      match args, ha with
      | [t], _ => exact ⟨t, rfl, rfl⟩)
    rw [toTy_con' (fun e _ => hInt e) (fun e _ => hStr e) (fun e _ => hBool e) (fun _ e _ => hList e), hus]
    have e1 : (n == "Int") = false := by simpa using hInt
    have e2 : (n == "String") = false := by simpa using hStr
    have e3 : (n == "Bool") = false := by simpa using hBool
    have e4 : (n == "List") = false := by simpa using hList
    have ha' := ha
    simp only [conArity, e1, e2, e3, e4, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at ha'
    split at ha'
    · rename_i o ho
      obtain ⟨t, ht⟩ := opaque_make (List.mem_of_find?_eq_some ho) (show us.length = o.params.length by
        rw [hlen]; exact (Option.some.inj ha').symm)
      have hop : opaqueTy? n us = some t := by simp [opaqueTy?, ho, ht]
      exact ⟨t, by simp [bind, Except.bind, conTy, hop, pure, Except.pure]⟩
    · rename_i ho
      obtain ⟨d, hd, hdl⟩ := Option.map_eq_some_iff.1 ha'
      obtain ⟨i, hi, hdi⟩ := index_of_find hd
      have hop : opaqueTy? n us = none := by simp [opaqueTy?, ho]
      have hb : builtinName n = false := by simp [builtinName, hInt, hStr, hBool, hList]
      exact ⟨.adt i us (d.alts us), by
        simp [bind, Except.bind, conTy, hop, typeIndex, hi, hdi, hb, hdl, hlen, pure, Except.pure]⟩
  | .fn ps r, ⟨hp, hr⟩ => by
    obtain ⟨us, hus⟩ := toTys_ok hV ps hp
    obtain ⟨u, hu⟩ := toTy_ok hV r hr
    exact ⟨_, by rw [toTy_fn, hus, hu]; rfl⟩
  | .tuple ts, h => by
    obtain ⟨us, hus⟩ := toTys_ok hV ts h
    exact ⟨_, by rw [toTy_tuple, hus]; rfl⟩
  | .var n, h => by
    obtain ⟨u, hu⟩ := hV n h
    exact ⟨u, by simp [toTy, hu]; rfl⟩
  | .hole _, h => nomatch h
theorem toTys_ok (hV : ∀ n, V n → ∃ u, σ.lookup n = some u) : (ss : List SurfaceTy) → WfTys T V false ss →
    ∃ us, ss.mapM (toTy T σ) = .ok us
  | [], _ => ⟨[], rfl⟩
  | s :: ss, ⟨h, hs⟩ => by
    obtain ⟨u, hu⟩ := toTy_ok hV s h
    obtain ⟨us, hus⟩ := toTys_ok hV ss hs
    exact ⟨u :: us, List.mapM_except_cons.2 ⟨u, us, hu, hus, rfl⟩⟩
end

end

end Tazuna.Ir.Elab
