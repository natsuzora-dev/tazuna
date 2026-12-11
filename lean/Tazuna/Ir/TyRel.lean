import Tazuna.Ir.TypedTy
import Tazuna.Ir.TyErase

/-! How a type the elaborator builds stands to the settled type inference gave the same node: `Fits T σ t s` says `s`,
read with the type variables `σ`, is `t`. The elaborator carries it for every node, so a node's parts have the shapes
their inferred types say, and two nodes inference typed alike have one type: nothing about them needs checking.

Only a call's head may differ: a built-in that keeps a function it is given has a kept function (`Closure`,
`EffectClosure`) as a parameter where inference sees the function it keeps (`HeadFits`, by `Ty.erase`). `toTy` builds
no kept function, so equal erasures of types holding none are equal types (`Ty.eq_of_erase`). -/

namespace Tazuna.Ir

open Surface (SurfaceTy)

section
variable {α β ε : Type}

theorem Except.bind_ok {x : Except ε α} {f : α → Except ε β} {b : β} : (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

theorem List.mapM_subtype_except {P : α → Prop} (f : α → Except ε β) : (l : List {x // P x}) →
    (l.mapM fun x => f x.1) = (l.map Subtype.val).mapM f
  | [] => rfl
  | a :: l => by simp only [List.mapM_cons, List.map_cons, List.mapM_subtype_except f l]

theorem List.mapM_attach_except (f : α → Except ε β) (l : List α) : (l.attach.mapM fun x => f x.1) = l.mapM f := by
  rw [List.mapM_subtype_except, List.attach_map_subtype_val]

theorem List.mapM_except_cons {f : α → Except ε β} {a : α} {l : List α} {ys : List β} :
    (a :: l).mapM f = .ok ys ↔ ∃ y ys', f a = .ok y ∧ l.mapM f = .ok ys' ∧ ys = y :: ys' := by
  rw [List.mapM_cons]
  cases hx : f a <;> cases hl : l.mapM f <;> simp [bind, Except.bind, pure, Except.pure, eq_comm]

theorem List.mapM_except_length {f : α → Except ε β} : (l : List α) → {ys : List β} → l.mapM f = .ok ys →
    ys.length = l.length
  | [], ys, h => by simp [pure, Except.pure] at h; subst h; rfl
  | a :: l, ys, h => by
    obtain ⟨y, ys', -, hl, rfl⟩ := List.mapM_except_cons.1 h
    simp [List.mapM_except_length l hl]

theorem List.mapM_except_getElem {f : α → Except ε β} : (l : List α) → {ys : List β} → l.mapM f = .ok ys →
    ∀ (k : Nat) (hk : k < l.length), ∃ hk' : k < ys.length, f l[k] = .ok ys[k]
  | [], _, _, _, hk => absurd hk (by simp)
  | a :: l, ys, h, k, hk => by
    obtain ⟨y, ys', hy, hl, rfl⟩ := List.mapM_except_cons.1 h
    cases k with
    | zero => exact ⟨by simp, by simpa using hy⟩
    | succ k =>
      obtain ⟨hk', e⟩ := List.mapM_except_getElem l hl k (by simpa using hk)
      exact ⟨by simpa using hk', by simpa using e⟩

end

namespace Elab

variable {T : List TypeDecl}

/-- `toTy` at a name other than `Int`, `String`, `Bool` and `List` with its arguments. -/
theorem toTy_con {σ : List (String × Ty)} {n : String} {args : List SurfaceTy} (h : builtinName n = false) :
    toTy T σ (.con n args) = args.mapM (toTy T σ) >>= conTy T n := by
  simp only [builtinName, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at h
  rw [toTy.eq_5 T σ n args (fun h' _ => h.1.1.1 h') (fun h' _ => h.1.1.2 h') (fun h' _ => h.1.2 h')
    (fun _ h' _ => h.2 h')]
  exact congrArg (· >>= conTy T n) (List.mapM_attach_except (toTy T σ) args)

end Elab

/-- Inference can write each built-in's type: its kept functions are parameters. -/
theorem Prim.ty_surfOk (p : Prim) : p.ty.surfOk = true := by cases p <;> decide

theorem Prim.surfaceTy_surfOk (p : Prim) : p.surfaceTy.surfOk = true := by cases p <;> decide

/-- A built-in keeps a function only as a parameter: its type is a call's head type. -/
theorem Prim.ty_headFree (p : Prim) : p.ty.headFree = true := by cases p <;> decide

/-- No opaque type is named as a declaration of a table may be. -/
theorem opaque_owned : opaqueTypes.all (fun o => Elab.ownedByTazuna o.qualified) = true := by decide

theorem prelude_names : prelude.all (fun d => !Elab.builtinName d.name &&
    (opaqueTypes.find? (·.qualified == d.name)).isNone) = true := by decide

/-- A declaration of a well-formed table is found by its name, and its name is no built-in and no opaque type. -/
theorem TableOk.name_decl {T : List TypeDecl} (hT : TableOk T) {i : Nat} {d : TypeDecl} (hd : T[i]? = some d) :
    Elab.typeIndex T d.name = some i ∧ Elab.builtinName d.name = false ∧ ∀ args, opaqueTy? d.name args = none := by
  have hm := List.mem_of_getElem? hd
  have hfind : opaqueTypes.find? (·.qualified == d.name) = none → ∀ args, opaqueTy? d.name args = none :=
    fun h args => by simp [opaqueTy?, h]
  refine ⟨?_, ?_⟩
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hd
    unfold Elab.typeIndex
    refine List.findIdx?_eq_some_iff_getElem.2 ⟨hi, by simp, fun j hj => ?_⟩
    have hne := List.pairwise_iff_getElem.1 (List.nodup_iff_pairwise_ne.1 hT.names) j i (by simp; omega)
      (by simpa using hi) hj
    simpa using hne
  · rcases hT.named d hm with hp | ⟨-, hown, hb⟩
    · have := List.all_eq_true.1 prelude_names d hp
      simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at this
      exact ⟨this.1, hfind this.2⟩
    · refine ⟨hb, hfind (List.find?_eq_none.2 fun o ho he => ?_)⟩
      have := List.all_eq_true.1 opaque_owned o ho
      rw [show o.qualified = d.name by simpa using he] at this
      rw [hown] at this
      cases this

/-- `toTy` at a declaration's name: the declared type at the arguments, when there are as many as its parameters. -/
theorem TableOk.toTy_decl {T : List TypeDecl} (hT : TableOk T) {σ : List (String × Ty)} {i : Nat} {d : TypeDecl}
    (hd : T[i]? = some d) (ss : List SurfaceTy) {w : Ty} :
    Elab.toTy T σ (.con d.name ss) = .ok w ↔
      ∃ us, ss.mapM (Elab.toTy T σ) = .ok us ∧ us.length = d.params.length ∧ w = .adt i us (d.alts us) := by
  obtain ⟨hi, hb, ho⟩ := hT.name_decl hd
  rw [Elab.toTy_con hb, Except.bind_ok]
  refine exists_congr fun us => and_congr_right fun _ => ?_
  simp only [Elab.conTy, ho, hi, hd, hb, Bool.false_or, bne_iff_ne, ne_eq]
  by_cases hl : d.params.length = us.length
  · simp [hl, pure, Except.pure, eq_comm]
  · have hl' : ¬us.length = d.params.length := fun h => hl h.symm
    simp [hl, hl', throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map]

namespace Elab

variable {T : List TypeDecl} {σ : List (String × Ty)}

theorem toTy_list (s : SurfaceTy) : toTy T σ (.con "List" [s]) = (toTy T σ s).map .list := by
  rw [toTy.eq_4]; cases toTy T σ s <;> rfl

theorem toTy_fn (ss : List SurfaceTy) (s : SurfaceTy) :
    toTy T σ (.fn ss s) = (do let us ← ss.mapM (toTy T σ); let u ← toTy T σ s; pure (.fn us u)) := by
  rw [toTy.eq_6]
  exact congrArg (· >>= _) (List.mapM_attach_except (toTy T σ) ss)

theorem toTy_tuple (ss : List SurfaceTy) : toTy T σ (.tuple ss) = (ss.mapM (toTy T σ)).map .tuple := by
  rw [toTy.eq_7, List.mapM_attach_except (toTy T σ) ss]
  cases ss.mapM (toTy T σ) <;> rfl

theorem toTy_opaque {n : String} (hb : builtinName n = false) {ss : List SurfaceTy} {us : List Ty}
    (hs : ss.mapM (toTy T σ) = .ok us) {t : Ty} (ho : opaqueTy? n us = some t) : toTy T σ (.con n ss) = .ok t := by
  rw [toTy_con hb, hs]
  simp [bind, Except.bind, conTy, ho, pure, Except.pure]

end Elab

theorem opaque_dsl_idx : Dsl.all.all (fun k => k.kept ||
    (opaqueTypes.findIdx? (·.qualified == DslModule.tazuna.name ++ "." ++ k.name)) ==
      some (6 + (Dsl.all.filter (!·.kept)).idxOf k)) = true := by decide

theorem builtin_dsl : Dsl.all.all (fun k => k.kept || !Elab.builtinName (DslModule.tazuna.name ++ "." ++ k.name)) = true := by
  decide

/-- The `tazuna` type a kind other than a kept one names is the kind at as many arguments as it takes. -/
theorem opaqueTy_dsl {k : Dsl} (hk : k.kept = false) {us : List Ty} (hl : us.length = k.decl.2.1.length) :
    opaqueTy? (DslModule.tazuna.name ++ "." ++ k.name) us = some (.dsl k us) := by
  have hmem : k ∈ Dsl.all.filter (!·.kept) := List.mem_filter.2 ⟨Dsl.mem_all k, by simp [hk]⟩
  have hidx := List.all_eq_true.1 opaque_dsl_idx k (Dsl.mem_all k)
  simp only [hk, Bool.false_or, beq_iff_eq] at hidx
  obtain ⟨hlt, hp, hbefore⟩ := List.findIdx?_eq_some_iff_getElem.1 hidx
  have hfind := (List.find?_eq_some_iff_getElem (p := (·.qualified == DslModule.tazuna.name ++ "." ++ k.name))
    (b := opaqueTypes[6 + (Dsl.all.filter (!·.kept)).idxOf k])).2
    ⟨hp, _, hlt, rfl, fun j hj => by simpa using hbefore j hj⟩
  unfold opaqueTy?
  rw [hfind]
  have hi := List.idxOf_lt_length_iff.2 hmem
  have hget : opaqueTypes[6 + (Dsl.all.filter (!·.kept)).idxOf k] = ⟨.tazuna, k.name, k.decl.2.1, k.decl.2.2,
      fun args => if args.length == k.decl.2.1.length then some (.dsl k args) else none⟩ := by
    simp only [opaqueTypes]
    rw [List.getElem_append_right (by simp)]
    simp [List.getElem_idxOf hi]
  simp [hget, hl]

theorem opaqueTy_keptFree {name : String} {args : List Ty} {t : Ty} (h : opaqueTy? name args = some t)
    (ha : ∀ a ∈ args, a.keptFree = true) : t.keptFree = true := by
  unfold opaqueTy? at h
  obtain ⟨o, ho, hm⟩ := Option.bind_eq_some_iff.1 h
  have hmem := List.mem_of_find?_eq_some ho
  simp only [opaqueTypes, List.mem_append, List.mem_map, List.mem_filter] at hmem
  rcases hmem with ⟨x, -, rfl⟩ | ⟨k, ⟨-, hk⟩, rfl⟩
  · cases x <;> simp only [Opaque.type] at hm <;> (try split at hm) <;> simp only [Option.some.injEq, reduceCtorEq] at hm <;> (try subst hm) <;> simp_all [Ty.keptFree]
  · simp only at hm
    split at hm
    · cases hm
      simp only [Bool.not_eq_true'] at hk
      simpa [Ty.keptFree, hk] using ha
    · cases hm

/-- `toTy` writes no kept function where the type variables hold none. -/
theorem keptFree_closed (T : List TypeDecl) : ToTyClosed T (·.keptFree = true) where
  int := rfl
  str := rfl
  bool := rfl
  list _ h := by simpa [Ty.keptFree] using h
  opaqueTy _ _ _ hu hw := opaqueTy_keptFree hu hw
  adt _ _ _ _ _ _ _ hw := by simpa [Ty.keptFree] using hw
  fn _ _ hp hr := by simp only [Ty.keptFree, Bool.and_eq_true, Ty.keptFrees_iff]; exact ⟨hp, hr⟩
  tuple _ h := by simpa [Ty.keptFree] using h

namespace Ty
variable {T : List TypeDecl}

theorem erases_keptFree_params {ps : List Ty} (h : ∀ p ∈ ps, keptFree p = true) : eraseParams ps = erases ps := by
  rw [eraseParams_eq, erases_eq]
  exact List.map_congr_left fun p hp => eraseParam_of_keptFree (h p hp)

mutual
/-- Types that hold no kept function and are their declarations' where they name one are equal where inference sees
them alike. -/
theorem eq_of_erase : {t u : Ty} → declOk T t = true → declOk T u = true → keptFree t = true → keptFree u = true →
    erase t = erase u → t = u
  | .int, u, _, _, _, _, h | .str, u, _, _, _, _, h | .bool, u, _, _, _, _, h | .span, u, _, _, _, _, h
  | .id, u, _, _, _, _, h | .param _, u, _, _, _, _, h | .point _, u, _, _, _, _, h => by
    cases u <;> simp_all [erase]
  | .list a, u, ht, hu, kt, ku, h => by
    cases u <;> simp only [erase, reduceCtorEq] at h
    rename_i b
    simp only [list.injEq, declOk, keptFree] at h ht hu kt ku
    rw [eq_of_erase ht hu kt ku h]
  | .bag a, u, ht, hu, kt, ku, h => by
    cases u <;> simp only [erase, reduceCtorEq] at h
    simp only [bag.injEq, declOk, keptFree] at h ht hu kt ku
    rw [eq_of_erase ht hu kt ku h]
  | .table a c, u, ht, hu, kt, ku, h => by
    cases u <;> simp only [erase, reduceCtorEq] at h
    simp only [table.injEq, declOk, keptFree, Bool.and_eq_true] at h ht hu kt ku
    rw [eq_of_erase ht.1 hu.1 kt.1 ku.1 h.1, eq_of_erase ht.2 hu.2 kt.2 ku.2 h.2]
  | .tuple as, u, ht, hu, kt, ku, h => by
    cases u <;> simp only [erase, reduceCtorEq] at h
    simp only [tuple.injEq, declOk, keptFree] at h ht hu kt ku
    rw [erases_eq_of ht hu kt ku h]
  | .dsl k as, u, ht, hu, kt, ku, h => by
    cases u <;> simp only [erase, reduceCtorEq] at h
    simp only [dsl.injEq, declOk, keptFree, Bool.and_eq_true] at h ht hu kt ku
    rw [h.1, erases_eq_of ht hu kt.2 ku.2 h.2]
  | .fn ps r, u, ht, hu, kt, ku, h => by
    cases u <;> simp only [erase, reduceCtorEq] at h
    simp only [fn.injEq, declOk, keptFree, Bool.and_eq_true] at h ht hu kt ku
    rw [erases_keptFree_params (keptFrees_iff.1 kt.1), erases_keptFree_params (keptFrees_iff.1 ku.1)] at h
    rw [erases_eq_of ht.1 hu.1 kt.1 ku.1 h.1, eq_of_erase ht.2 hu.2 kt.2 ku.2 h.2]
  | .adt i as vs, u, ht, hu, kt, ku, h => by
    cases u <;> simp only [erase, reduceCtorEq] at h
    rename_i j bs ws
    simp only [adt.injEq, keptFree] at h kt ku
    obtain ⟨rfl, h, -⟩ := h
    obtain ⟨⟨d, hd, -, rfl⟩, ha⟩ := declOk_adt.1 ht
    obtain ⟨⟨d', hd', -, rfl⟩, hb⟩ := declOk_adt.1 hu
    rw [hd] at hd'; cases hd'
    rw [erases_eq_of (declOks_iff.2 ha) (declOks_iff.2 hb) kt ku h]
theorem erases_eq_of : {ts us : List Ty} → declOks T ts = true → declOks T us = true → keptFrees ts = true →
    keptFrees us = true → erases ts = erases us → ts = us
  | [], [], _, _, _, _, _ => rfl
  | t :: ts, u :: us, ht, hu, kt, ku, h => by
    simp only [erases, List.cons.injEq, declOks, keptFrees, Bool.and_eq_true] at h ht hu kt ku
    rw [eq_of_erase ht.1 hu.1 kt.1 ku.1 h.1, erases_eq_of ht.2 hu.2 kt.2 ku.2 h.2]
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by simp [erases] at h
end

end Ty

/-- `toTy` builds types that are their declarations' and hold no kept function, where the type variables' are such. -/
theorem toTy_clean {T : List TypeDecl} {σ : List (String × Ty)} (hσ : ∀ p ∈ σ, p.2.declOk T = true ∧ p.2.keptFree = true)
    {s : SurfaceTy} {u : Ty} (h : Elab.toTy T σ s = .ok u) : u.declOk T = true ∧ u.keptFree = true :=
  ⟨toTy_closed (decl_closed T) (fun p hp => (hσ p hp).1) s h, toTy_closed (keptFree_closed T) (fun p hp => (hσ p hp).2) s h⟩

namespace Elab

/-- The settled type `s`, read with the type variables `σ`, is `t`. -/
def Fits (T : List TypeDecl) (σ : List (String × Ty)) (t : Ty) (s : SurfaceTy) : Prop :=
  toTy T σ s = .ok t

/-- Each type fits the settled type at its place. -/
def Fitss (T : List TypeDecl) (σ : List (String × Ty)) : List Ty → List SurfaceTy → Prop
  | [], [] => True
  | t :: ts, s :: ss => Fits T σ t s ∧ Fitss T σ ts ss
  | [], _ :: _ | _ :: _, [] => False

/-- The settled type `s`, read with the type variables `σ`, is `t` as inference sees it (`Ty.erase`), and `t` holds
kept functions only as parameters, as a call's head may: a built-in that keeps a function it is given. -/
def HeadFits (T : List TypeDecl) (σ : List (String × Ty)) (t : Ty) (s : SurfaceTy) : Prop :=
  ∃ u, toTy T σ s = .ok u ∧ u.erase = t.erase ∧ t.headFree = true

variable {T : List TypeDecl} {σ : List (String × Ty)}

theorem Fits.of_toTy {s : SurfaceTy} {u : Ty} (h : toTy T σ s = .ok u) : Fits T σ u s := h

theorem Fits.eq {t u : Ty} {s : SurfaceTy} (ht : Fits T σ t s) (hu : Fits T σ u s) : t = u := by
  unfold Fits at ht hu; rw [ht] at hu; cases hu; rfl

theorem fitss_of : {ss : List SurfaceTy} → {ts : List Ty} → ss.mapM (toTy T σ) = .ok ts → Fitss T σ ts ss
  | [], ts, h => by simp [pure, Except.pure] at h; subst h; trivial
  | s :: ss, ts, h => by
    obtain ⟨u, us', hu, hus, rfl⟩ := List.mapM_except_cons.1 h
    exact ⟨hu, fitss_of hus⟩

theorem Fitss.mapM : {ts : List Ty} → {ss : List SurfaceTy} → Fitss T σ ts ss → ss.mapM (toTy T σ) = .ok ts
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h, hs⟩ => List.mapM_except_cons.2 ⟨_, _, h, Fitss.mapM hs, rfl⟩

theorem Fitss.length : {ts : List Ty} → {ss : List SurfaceTy} → Fitss T σ ts ss → ts.length = ss.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [Fitss.length h.2]

theorem Fitss.get : {ts : List Ty} → {ss : List SurfaceTy} → Fitss T σ ts ss → ∀ (k : Nat) (hk : k < ts.length),
    ∃ hk' : k < ss.length, Fits T σ ts[k] ss[k]
  | t :: ts, s :: ss, h, 0, _ => ⟨by simp, h.1⟩
  | t :: ts, s :: ss, h, k + 1, hk => by
    obtain ⟨hk', e⟩ := Fitss.get h.2 k (by simpa using hk)
    exact ⟨by simpa using hk', by simpa using e⟩

theorem Fitss.eq : {ts us : List Ty} → {ss : List SurfaceTy} → Fitss T σ ts ss → Fitss T σ us ss → ts = us
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, ⟨h, hs⟩, ⟨h', hs'⟩ => by rw [Fits.eq h h', Fitss.eq hs hs']
  | [], _ :: _, [], _, h | _ :: _, [], [], h, _ | [], _, _ :: _, h, _ | _ :: _, _, [], h, _ => h.elim

theorem Fits.int {t : Ty} (h : Fits T σ t (.con "Int" [])) : t = .int := by
  unfold Fits at h; rw [toTy.eq_1] at h; cases h; rfl

theorem Fits.str {t : Ty} (h : Fits T σ t (.con "String" [])) : t = .str := by
  unfold Fits at h; rw [toTy.eq_2] at h; cases h; rfl

theorem Fits.bool {t : Ty} (h : Fits T σ t (.con "Bool" [])) : t = .bool := by
  unfold Fits at h; rw [toTy.eq_3] at h; cases h; rfl

theorem Fits.tuple {t : Ty} {ss : List SurfaceTy} (h : Fits T σ t (.tuple ss)) : ∃ ts, t = .tuple ts ∧ Fitss T σ ts ss := by
  unfold Fits at h
  rw [toTy_tuple] at h
  cases hus : ss.mapM (toTy T σ) with
  | error => rw [hus] at h; cases h
  | ok us => rw [hus] at h; cases h; exact ⟨us, rfl, fitss_of hus⟩

/-- A type that fits a declared type at some arguments is that type at the types its arguments read as. -/
theorem Fits.decl (hT : TableOk T) {i : Nat} {d : TypeDecl} (hd : T[i]? = some d) {t : Ty} {ss : List SurfaceTy}
    (h : Fits T σ t (.con d.name ss)) : ∃ us, t = .adt i us (d.alts us) ∧ ss.mapM (toTy T σ) = .ok us := by
  obtain ⟨us, hus, -, rfl⟩ := (hT.toTy_decl hd ss).1 h
  exact ⟨us, rfl, hus⟩

section Head
variable (hσ : ∀ p ∈ σ, p.2.declOk T = true ∧ p.2.keptFree = true)
include hσ

/-- A head that holds no kept function fits as any type does. -/
theorem HeadFits.fits {t : Ty} {s : SurfaceTy} (h : HeadFits T σ t s) (hd : t.declOk T = true)
    (hk : t.keptFree = true) : Fits T σ t s := by
  obtain ⟨u, hu, he, -⟩ := h
  have hc := toTy_clean hσ hu
  rw [Ty.eq_of_erase hd hc.1 hk hc.2 he.symm]
  exact hu

theorem Fits.head {t : Ty} {s : SurfaceTy} (h : Fits T σ t s) : HeadFits T σ t s :=
  ⟨t, h, rfl, Ty.headFree_of_keptFree (toTy_clean hσ h).2⟩

/-- A function's head fits a function type: it is a function, its result fitting inference's. -/
theorem HeadFits.fn {t : Ty} {ss : List SurfaceTy} {s : SurfaceTy} (h : HeadFits T σ t (.fn ss s)) (hd : t.declOk T = true) :
    ∃ ps r, t = .fn ps r ∧ ps.length = ss.length ∧ Fits T σ r s := by
  obtain ⟨u, hu, he, hf⟩ := h
  rw [toTy_fn] at hu
  obtain ⟨us, hus, hu⟩ := Except.bind_ok.1 hu
  obtain ⟨ur, hur, hu⟩ := Except.bind_ok.1 hu
  cases hu
  obtain ⟨ps, r, rfl, hps, hr⟩ := Ty.erase_eq_fn he.symm
  simp only [Ty.headFree, Bool.and_eq_true, Ty.declOk] at hf hd
  have hc := toTy_clean hσ hur
  refine ⟨ps, r, rfl, ?_, by rw [Ty.eq_of_erase hd.2 hc.1 hf.2 hc.2 hr]; exact hur⟩
  have := congrArg List.length hps
  simp only [Ty.eraseParams_eq, List.length_map] at this
  rw [this, List.mapM_except_length ss hus]

end Head

end Elab

/-- A parameter type a head holds, seen by inference as a type `toTy` builds, is that type, or a kept function of it. -/
theorem Ty.slot_of_eraseParam {T : List TypeDecl} {w p : Ty} (hwd : w.declOk T = true) (hwk : w.keptFree = true)
    (hpd : p.declOk T = true) (hp : p.paramFree = true) (h : Ty.eraseParam w = Ty.eraseParam p) :
    p = w ∨ ∃ k, k.kept = true ∧ p = .dsl k [w] := by
  rw [Ty.eraseParam_of_keptFree hwk] at h
  match p with
  | .dsl k [u] =>
    simp only [Ty.paramFree, Ty.eraseParam] at hp h
    by_cases hk : k.kept = true
    · simp only [hk, ite_true] at hp h
      have hud : u.declOk T = true := by simpa [Ty.declOk, Ty.declOks] using hpd
      exact .inr ⟨k, hk, by rw [Ty.eq_of_erase hud hwd hp hwk h.symm]⟩
    · simp only [hk, Bool.false_eq_true, ite_false] at hp h
      exact .inl (Ty.eq_of_erase hpd hwd hp hwk h.symm)
  | .int | .str | .bool | .point _ | .span | .id | .param _ | .list _ | .bag _ | .table _ _ | .tuple _ | .adt .. | .fn _ _
  | .dsl _ [] | .dsl _ (_ :: _ :: _) =>
    simp only [Ty.paramFree, Ty.eraseParam] at hp h
    exact .inl (Ty.eq_of_erase hpd hwd hp hwk h.symm)

namespace Elab
variable {T : List TypeDecl} {σ : List (String × Ty)}

/-- A parameter's type `t` fits the type `s` inference gives its argument: `s` reads as `t`, or as the function a kept
function `t` keeps. -/
def SlotFits (T : List TypeDecl) (σ : List (String × Ty)) (t : Ty) (s : SurfaceTy) : Prop :=
  ∃ w, Fits T σ w s ∧ (t = w ∨ ∃ k, k.kept = true ∧ t = .dsl k [w])

def SlotsFit (T : List TypeDecl) (σ : List (String × Ty)) : List Ty → List SurfaceTy → Prop
  | [], [] => True
  | t :: ts, s :: ss => SlotFits T σ t s ∧ SlotsFit T σ ts ss
  | [], _ :: _ | _ :: _, [] => False

theorem Fitss.slots : {ts : List Ty} → {ss : List SurfaceTy} → Fitss T σ ts ss → SlotsFit T σ ts ss
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h, hs⟩ => ⟨⟨_, h, .inl rfl⟩, Fitss.slots hs⟩

theorem slots_of_eraseParams (hσ : ∀ p ∈ σ, p.2.declOk T = true ∧ p.2.keptFree = true) :
    {ps : List Ty} → {ss : List SurfaceTy} → {us : List Ty} → ss.mapM (toTy T σ) = .ok us →
    (∀ p ∈ ps, p.paramFree = true) → (∀ p ∈ ps, p.declOk T = true) →
    us.map Ty.eraseParam = ps.map Ty.eraseParam → SlotsFit T σ ps ss
  | [], [], _, _, _, _, _ => trivial
  | p :: _, _ :: _, _, hus, hf, hd, hp => by
    obtain ⟨w, ws, hw, hws, rfl⟩ := List.mapM_except_cons.1 hus
    simp only [List.map_cons, List.cons.injEq] at hp
    have hc := toTy_clean hσ hw
    exact ⟨⟨w, hw, Ty.slot_of_eraseParam hc.1 hc.2 (hd p List.mem_cons_self) (hf p List.mem_cons_self) hp.1⟩,
      slots_of_eraseParams hσ hws (fun q hq => hf q (List.mem_cons_of_mem _ hq))
        (fun q hq => hd q (List.mem_cons_of_mem _ hq)) hp.2⟩
  | [], _ :: _, _, hus, _, _, hp => by
    obtain ⟨w, ws, -, -, rfl⟩ := List.mapM_except_cons.1 hus; simp at hp
  | _ :: _, [], _, hus, _, _, hp => by
    simp [pure, Except.pure] at hus; subst hus; simp at hp

/-- The parameters of a head that fits a function type fit inference's. -/
theorem HeadFits.slots (hσ : ∀ p ∈ σ, p.2.declOk T = true ∧ p.2.keptFree = true) {ps : List Ty} {r : Ty}
    {ss : List SurfaceTy} {s : SurfaceTy} (h : HeadFits T σ (.fn ps r) (.fn ss s)) (hd : (Ty.fn ps r).declOk T = true) :
    SlotsFit T σ ps ss := by
  obtain ⟨u, hu, he, hf⟩ := h
  rw [toTy_fn] at hu
  obtain ⟨us, hus, hu⟩ := Except.bind_ok.1 hu
  obtain ⟨ur, -, hu⟩ := Except.bind_ok.1 hu
  cases hu
  simp only [Ty.erase, Ty.fn.injEq] at he
  simp only [Ty.headFree, Bool.and_eq_true, List.all_eq_true] at hf
  simp only [Ty.declOk, Bool.and_eq_true, Ty.declOks_iff] at hd
  have hp := he.1
  rw [Ty.eraseParams_eq, Ty.eraseParams_eq] at hp
  exact slots_of_eraseParams hσ hus hf.1 hd.1 hp

end Elab

theorem List.mapM_except_ok_of_mem {α β ε : Type} {f : α → Except ε β} : (l : List α) → {ys : List β} →
    l.mapM f = .ok ys → ∀ x ∈ l, ∃ y, f x = .ok y
  | [], _, _, _, hx => by cases hx
  | a :: l, _, h, x, hx => by
    obtain ⟨y, ys', hy, hl, rfl⟩ := List.mapM_except_cons.1 h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨y, hy⟩
    · exact List.mapM_except_ok_of_mem l hl x hx

namespace Elab

variable {T : List TypeDecl} {σ : List (String × Ty)}

theorem surfOf?_dsl {a : List SurfaceTy} {k : Dsl} (hk : k.kept = false) (ts : List Ty) :
    Typed.surfOf? T a (.dsl k ts) = (Typed.surfOfs? T a ts).map (.con (DslModule.tazuna.name ++ "." ++ k.name)) := by
  cases k <;> simp_all [Dsl.kept, Typed.surfOf?] <;> cases Typed.surfOfs? T a ts <;> rfl

theorem surfOf?_kept {a : List SurfaceTy} {k : Dsl} (hk : k.kept = true) (u : Ty) :
    Typed.surfOf? T a (.dsl k [u]) = Typed.surfOf? T a u := by
  cases k <;> simp_all [Dsl.kept, Typed.surfOf?]

theorem surfOfs?_cons {a : List SurfaceTy} {t : Ty} {ts : List Ty} {ss : List SurfaceTy} :
    Typed.surfOfs? T a (t :: ts) = some ss ↔
      ∃ s ss', Typed.surfOf? T a t = some s ∧ Typed.surfOfs? T a ts = some ss' ∧ ss = s :: ss' := by
  simp only [Typed.surfOfs?]
  cases Typed.surfOf? T a t <;> cases Typed.surfOfs? T a ts <;> simp [eq_comm]

theorem surfOfs?_length {a : List SurfaceTy} : {ts : List Ty} → {ss : List SurfaceTy} → Typed.surfOfs? T a ts = some ss →
    ss.length = ts.length
  | [], ss, h => by simp [Typed.surfOfs?] at h; subst h; rfl
  | t :: ts, ss, h => by
    obtain ⟨s, ss', -, h', rfl⟩ := surfOfs?_cons.1 h
    simp [surfOfs?_length h']

/-- `toTy` of what inference writes of `t`, its parameters at `targs`, is `t` at `as` as inference sees it. -/
def SurfFits (T : List TypeDecl) (σ : List (String × Ty)) (targs : List SurfaceTy) (as : List Ty) (t : Ty) : Prop :=
  ∀ s, Typed.surfOf? T targs t = some s → ∃ u, toTy T σ s = .ok u ∧ u.erase = (Ty.inst as t).erase

variable {targs : List SurfaceTy} {as : List Ty}

theorem surfFits_list : {ts : List Ty} → (∀ t ∈ ts, SurfFits T σ targs as t) → ∀ ss, Typed.surfOfs? T targs ts = some ss →
    ∃ us, ss.mapM (toTy T σ) = .ok us ∧ Ty.erases us = Ty.erases (Ty.insts as ts)
  | [], _, ss, h => by simp [Typed.surfOfs?] at h; subst h; exact ⟨[], rfl, rfl⟩
  | t :: ts, ih, ss, h => by
    obtain ⟨s, ss', hs, hss, rfl⟩ := surfOfs?_cons.1 h
    obtain ⟨u, hu, he⟩ := ih t List.mem_cons_self s hs
    obtain ⟨us, hus, hes⟩ := surfFits_list (fun t' ht' => ih t' (List.mem_cons_of_mem _ ht')) ss' hss
    exact ⟨u :: us, List.mapM_except_cons.2 ⟨u, us, hu, hus, rfl⟩, by simp [Ty.erases, Ty.insts, he, hes]⟩

theorem surfFits_params (hσ : ∀ p ∈ σ, p.2.keptFree = true) : {ps : List Ty} →
    (∀ p ∈ ps, (p.surfOk = true → SurfFits T σ targs as p) ∧
      ∀ k u, p = .dsl k [u] → k.kept = true → u.surfOk = true → SurfFits T σ targs as u) →
    Ty.paramsSurfOk ps = true → ∀ ss, Typed.surfOfs? T targs ps = some ss →
    ∃ us, ss.mapM (toTy T σ) = .ok us ∧ Ty.eraseParams us = Ty.eraseParams (Ty.insts as ps)
  | [], _, _, ss, h => by simp [Typed.surfOfs?] at h; subst h; exact ⟨[], rfl, rfl⟩
  | p :: ps, ih, hp, ss, h => by
    obtain ⟨s, ss', hs, hss, rfl⟩ := surfOfs?_cons.1 h
    have hall := Ty.paramsSurfOk_iff.1 hp
    obtain ⟨us, hus, hes⟩ := surfFits_params hσ (fun p' hp' => ih p' (List.mem_cons_of_mem _ hp'))
      (Ty.paramsSurfOk_iff.2 fun p' hp' => hall p' (List.mem_cons_of_mem _ hp')) ss' hss
    have hhead : ∃ u, toTy T σ s = .ok u ∧ Ty.eraseParam u = Ty.eraseParam (Ty.inst as p) := by
      rcases hall p List.mem_cons_self with hok | ⟨k, w, rfl, hk, hw⟩
      · obtain ⟨u, hu, he⟩ := (ih p List.mem_cons_self).1 hok s hs
        exact ⟨u, hu, Ty.eraseParam_of_erase he⟩
      · rw [surfOf?_kept hk] at hs
        obtain ⟨u, hu, he⟩ := (ih _ List.mem_cons_self).2 k w rfl hk hw s hs
        refine ⟨u, hu, ?_⟩
        rw [Ty.eraseParam_of_keptFree (toTy_closed (keptFree_closed T) hσ s hu), he]
        simp [Ty.inst, Ty.insts, Ty.eraseParam, hk]
    obtain ⟨u, hu, he⟩ := hhead
    exact ⟨u :: us, List.mapM_except_cons.2 ⟨u, us, hu, hus, rfl⟩, by
      simp only [Ty.eraseParams_eq, Ty.insts, List.map_cons] at hes ⊢; rw [he, hes]⟩

theorem builtin_opaque_names : [Opaque.bag, .table, .date, .duration, .instant, .id].all
    (fun o => !builtinName o.type.qualified) = true := by decide

theorem surfFits_lt (hT : TableOk T) (hσ : ∀ p ∈ σ, p.2.keptFree = true) {args : List Ty}
    (hargs : targs.mapM (toTy T σ) = .ok args) (has : Ty.erases args = Ty.erases as) :
    ∀ n (t : Ty), sizeOf t < n → t.within T.length = true → t.declOk T = true → t.surfOk = true →
      SurfFits T σ targs as t
  | 0, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, t, hn, hw, hd, hs => by
    have ih := surfFits_lt hT hσ hargs has n
    have hb := List.all_eq_true.1 builtin_opaque_names
    have opq : ∀ {o : Opaque} {ss : List SurfaceTy} {us : List Ty} {t' : Ty}, o ∈ [Opaque.bag, .table, .date, .duration, .instant, .id] →
        ss.mapM (toTy T σ) = .ok us → opaqueTy? o.type.qualified us = some t' → toTy T σ (.con o.type.qualified ss) = .ok t' :=
      fun ho hs ht => toTy_opaque (by simpa using hb _ ho) hs ht
    intro s h
    cases t with
    | int => simp [Typed.surfOf?] at h; subst h; exact ⟨.int, toTy.eq_1 T σ, rfl⟩
    | str => simp [Typed.surfOf?] at h; subst h; exact ⟨.str, toTy.eq_2 T σ, rfl⟩
    | bool => simp [Typed.surfOf?] at h; subst h; exact ⟨.bool, toTy.eq_3 T σ, rfl⟩
    | list t =>
      simp only [Typed.surfOf?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨s', hs', rfl⟩ := h
      obtain ⟨u, hu, he⟩ := ih t (by simp at hn; omega) hw (by simpa [Ty.declOk] using hd) (by simpa [Ty.surfOk] using hs) s' hs'
      exact ⟨.list u, by rw [toTy_list, hu]; rfl, by simp [Ty.erase, Ty.inst, he]⟩
    | tuple ts =>
      simp only [Typed.surfOf?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨ss, hss, rfl⟩ := h
      have hw' := Ty.withins_iff.1 (by simpa [Ty.within] using hw)
      have hd' := Ty.declOks_iff.1 (by simpa [Ty.declOk] using hd)
      have hs' := Ty.surfOks_iff.1 (by simpa [Ty.surfOk] using hs)
      obtain ⟨us, hus, he⟩ := surfFits_list (fun t ht => ih t (by have := List.sizeOf_lt_of_mem ht; simp at hn; omega)
        (hw' t ht) (hd' t ht) (hs' t ht)) ss hss
      exact ⟨.tuple us, by rw [toTy_tuple, hus]; rfl, by simp [Ty.erase, Ty.inst, he]⟩
    | fn ps r =>
      simp only [Typed.surfOf?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨ss, hss, sr, hsr, rfl⟩ := h
      simp only [Ty.within, Ty.declOk, Ty.surfOk, Bool.and_eq_true, Ty.withins_iff, Ty.declOks_iff] at hw hd hs
      obtain ⟨u, hu, he⟩ := ih r (by simp at hn; omega) hw.2 hd.2 hs.2 sr hsr
      obtain ⟨us, hus, hes⟩ := surfFits_params hσ (ps := ps) (fun p hp => ⟨fun hok =>
          ih p (by have := List.sizeOf_lt_of_mem hp; simp at hn; omega) (hw.1 p hp) (hd.1 p hp) hok,
        fun k w he hk hok => by
          subst he
          have hpw : (Ty.dsl k [w]).within T.length = true := hw.1 _ hp
          have hpd : (Ty.dsl k [w]).declOk T = true := hd.1 _ hp
          exact ih w (by have := List.sizeOf_lt_of_mem hp; simp at hn this; omega)
            (by simpa [Ty.within] using hpw) (by simpa [Ty.declOk] using hpd) hok⟩) hs.1 ss hss
      exact ⟨.fn us u, by rw [toTy_fn, hus, hu]; rfl, by simp [Ty.erase, Ty.inst, he, hes]⟩
    | adt i as0 vs =>
      simp only [Typed.surfOf?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨d, hdi, ss, hss, rfl⟩ := h
      obtain ⟨⟨d', hd', hl, -⟩, hda⟩ := Ty.declOk_adt.1 hd
      rw [hdi] at hd'; cases hd'
      have hw' := Ty.within_adt.1 hw
      have hs' := Ty.surfOks_iff.1 (by simpa [Ty.surfOk] using hs)
      obtain ⟨us, hus, he⟩ := surfFits_list (fun t ht => ih t (by have := List.sizeOf_lt_of_mem ht; simp at hn; omega)
        (hw'.2.1 t ht) (hda t ht) (hs' t ht)) ss hss
      refine ⟨_, (hT.toTy_decl hdi ss).2 ⟨us, hus, ?_, rfl⟩, by simp [Ty.erase, Ty.inst, he]⟩
      rw [List.mapM_except_length ss hus, surfOfs?_length hss, hl]
    | param k =>
      simp only [Typed.surfOf?] at h
      have hk := (List.getElem?_eq_some_iff.1 h).1
      obtain ⟨hk', hu⟩ := List.mapM_except_getElem targs hargs k hk
      have hl : args.length = as.length := by simpa [Ty.erases_eq] using congrArg List.length has
      have hka : k < as.length := hl ▸ hk'
      refine ⟨args[k], by rw [← (List.getElem?_eq_some_iff.1 h).2]; exact hu, ?_⟩
      simp only [Ty.inst, List.getElem?_eq_getElem hka, Option.getD_some]
      have := congrArg (·[k]?) has
      simp only [Ty.erases_eq, List.getElem?_map, List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hka,
        Option.map_some, Option.some.injEq] at this
      exact this
    | bag t =>
      rw [Typed.surfOf?.eq_9] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨s', hs', rfl⟩ := h
      obtain ⟨u, hu, he⟩ := ih t (by simp at hn; omega) (by simpa [Ty.within] using hw) (by simpa [Ty.declOk] using hd)
        (by simpa [Ty.surfOk] using hs) s' hs'
      exact ⟨.bag u, opq (by simp) (List.mapM_except_cons.2 ⟨u, [], hu, rfl, rfl⟩) rfl, by simp [Ty.erase, Ty.inst, he]⟩
    | table k v =>
      rw [Typed.surfOf?.eq_10] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨sk, hsk, sv, hsv, rfl⟩ := h
      simp only [Ty.within, Ty.declOk, Ty.surfOk, Bool.and_eq_true] at hw hd hs
      obtain ⟨uk, huk, hek⟩ := ih k (by simp at hn; omega) hw.1 hd.1 hs.1 sk hsk
      obtain ⟨uv, huv, hev⟩ := ih v (by simp at hn; omega) hw.2 hd.2 hs.2 sv hsv
      exact ⟨.table uk uv, opq (by simp)
        (List.mapM_except_cons.2 ⟨uk, [uv], huk, List.mapM_except_cons.2 ⟨uv, [], huv, rfl, rfl⟩, rfl⟩) rfl,
        by simp [Ty.erase, Ty.inst, hek, hev]⟩
    | point u =>
      cases u <;> simp [Typed.surfOf?] at h <;> subst h
      · exact ⟨.point .day, opq (o := .date) (by simp) rfl rfl, rfl⟩
      · exact ⟨.point .ms, opq (o := .instant) (by simp) rfl rfl, rfl⟩
    | span => simp [Typed.surfOf?] at h; subst h; exact ⟨.span, opq (o := .duration) (by simp) rfl rfl, rfl⟩
    | id => simp [Typed.surfOf?] at h; subst h; exact ⟨.id, opq (o := .id) (by simp) rfl rfl, rfl⟩
    | dsl k ts =>
      simp only [Ty.surfOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hs
      rw [surfOf?_dsl hs.1.1, Option.map_eq_some_iff] at h
      obtain ⟨ss, hss, rfl⟩ := h
      have hw' := Ty.withins_iff.1 (by simpa [Ty.within] using hw)
      have hd' := Ty.declOks_iff.1 (by simpa [Ty.declOk] using hd)
      obtain ⟨us, hus, he⟩ := surfFits_list (fun t ht => ih t (by have := List.sizeOf_lt_of_mem ht; simp at hn; omega)
        (hw' t ht) (hd' t ht) (Ty.surfOks_iff.1 hs.2 t ht)) ss hss
      have hbk := List.all_eq_true.1 builtin_dsl k (Dsl.mem_all k)
      simp only [hs.1.1, Bool.false_or, Bool.not_eq_true'] at hbk
      refine ⟨.dsl k us, toTy_opaque hbk hus (opaqueTy_dsl hs.1.1 ?_), by simp [Ty.erase, Ty.inst, he]⟩
      rw [List.mapM_except_length ss hus, surfOfs?_length hss, hs.1.2]

/-- `toTy` of what inference writes of a type the table keeps, its parameters at `targs`, is that type at the types
`targs` read as. -/
theorem surfFits_eq (hT : TableOk T) (hσ : ∀ p ∈ σ, p.2.declOk T = true ∧ p.2.keptFree = true) {args : List Ty}
    (hargs : targs.mapM (toTy T σ) = .ok args) {t : Ty} (hw : t.within T.length = true) (hd : t.declOk T = true)
    (hs : t.surfOk = true) (hk : t.keptFree = true) {s : SurfaceTy} (h : Typed.surfOf? T targs t = some s) :
    toTy T σ s = .ok (Ty.inst args t) := by
  obtain ⟨u, hu, he⟩ := surfFits_lt hT (fun p hp => (hσ p hp).2) hargs rfl _ t (Nat.lt_succ_self _) hw hd hs s h
  have hc := toTy_clean hσ hu
  have ha : ∀ a ∈ args, a.declOk T = true ∧ a.keptFree = true := fun a ha => by
    obtain ⟨x, -, hx⟩ := mapM_except_mem targs hargs a ha
    exact toTy_clean hσ hx
  rw [Ty.eq_of_erase (Ty.declOk_inst hT.paramsOk (fun a h => (ha a h).1) t hd) hc.1
    (Ty.keptFree_inst (fun a h => (ha a h).2) t hk) hc.2 he.symm]
  exact hu

theorem surfFitss_eq (hT : TableOk T) (hσ : ∀ p ∈ σ, p.2.declOk T = true ∧ p.2.keptFree = true) {args : List Ty}
    (hargs : targs.mapM (toTy T σ) = .ok args) : {ts : List Ty} → (∀ t ∈ ts, t.within T.length = true ∧
      t.declOk T = true ∧ t.surfOk = true ∧ t.keptFree = true) → {ss : List SurfaceTy} →
    Typed.surfOfs? T targs ts = some ss → Fitss T σ (Ty.insts args ts) ss
  | [], _, ss, h => by simp [Typed.surfOfs?] at h; subst h; trivial
  | t :: ts, ht, ss, h => by
    obtain ⟨s, ss', hs, hss, rfl⟩ := surfOfs?_cons.1 h
    obtain ⟨h1, h2, h3, h4⟩ := ht t List.mem_cons_self
    exact ⟨surfFits_eq hT hσ hargs h1 h2 h3 h4 hs, surfFitss_eq hT hσ hargs (fun t' h' => ht t' (List.mem_cons_of_mem _ h')) hss⟩

/-- `toTy` at a name with its arguments, outside the cases it writes itself. -/
theorem toTy_con' {n : String} {args : List SurfaceTy} (h1 : n = "Int" → args = [] → False)
    (h2 : n = "String" → args = [] → False) (h3 : n = "Bool" → args = [] → False)
    (h4 : ∀ t, n = "List" → args = [t] → False) :
    toTy T σ (.con n args) = args.mapM (toTy T σ) >>= conTy T n := by
  rw [toTy.eq_5 T σ n args h1 h2 h3 h4]
  exact congrArg (· >>= conTy T n) (List.mapM_attach_except (toTy T σ) args)

theorem lookup_zip_mapM {β γ ε : Type} {f : β → Except ε γ} : (names : List String) → {xs : List β} → {ys : List γ} →
    xs.mapM f = .ok ys → ∀ {n : String} {y : γ}, (names.zip ys).lookup n = some y →
    ∃ x, (names.zip xs).lookup n = some x ∧ f x = .ok y
  | [], _, _, _, _, _, h => by simp at h
  | _ :: _, [], ys, hm, _, _, h => by simp [pure, Except.pure] at hm; subst hm; simp at h
  | m :: names, x :: xs, ys, hm, n, y, h => by
    obtain ⟨y', ys', hy, hys, rfl⟩ := List.mapM_except_cons.1 hm
    by_cases hn : n = m
    · subst hn; simp at h; subst h; exact ⟨x, by simp, hy⟩
    · simp [List.lookup, show (n == m) = false from by simpa using hn] at h ⊢
      exact lookup_zip_mapM names hys h

theorem instOfs_length {by_ : List (String × SurfaceTy)} : {as us : List SurfaceTy} → Typed.InstOfs by_ as us →
    us.length = as.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [instOfs_length h.2]

/-- `toTy` of a signature's type at type arguments is `toTy` of any type that instantiates it at them. -/
theorem toTy_instOf {tvars : List String} {targs : List SurfaceTy} {args : List Ty}
    (hargs : targs.mapM (toTy T σ) = .ok args) (ty : SurfaceTy) :
    ∀ {s : SurfaceTy} {t : Ty}, Typed.InstOf (tvars.zip targs) ty s → toTy T (tvars.zip args) ty = .ok t →
      toTy T σ s = .ok t := by
  have lists : ∀ {as us : List SurfaceTy} {ts : List Ty}, Typed.InstOfs (tvars.zip targs) as us →
      (∀ a ∈ as, ∀ {s : SurfaceTy} {t : Ty}, Typed.InstOf (tvars.zip targs) a s →
        toTy T (tvars.zip args) a = .ok t → toTy T σ s = .ok t) →
      as.mapM (toTy T (tvars.zip args)) = .ok ts → us.mapM (toTy T σ) = .ok ts := by
    intro as
    induction as with
    | nil => intro us ts hi _ hm; cases us with
      | nil => exact hm
      | cons => exact hi.elim
    | cons a as ih =>
      intro us ts hi hall hm
      cases us with
      | nil => exact hi.elim
      | cons u us =>
        obtain ⟨t', ts', ht', hts', rfl⟩ := List.mapM_except_cons.1 hm
        exact List.mapM_except_cons.2 ⟨t', ts', hall a List.mem_cons_self hi.1 ht',
          ih hi.2 (fun a' ha' => hall a' (List.mem_cons_of_mem _ ha')) hts', rfl⟩
  induction ty using toTy.induct (tvars.zip args) with
  | case1 | case2 | case3 =>
    intro s t hi ht
    obtain ⟨us, rfl, hus⟩ := hi
    cases us with
    | nil => first | (rw [toTy.eq_1] at ht ⊢; exact ht) | (rw [toTy.eq_2] at ht ⊢; exact ht) | (rw [toTy.eq_3] at ht ⊢; exact ht)
    | cons => exact hus.elim
  | case4 a ih =>
    intro s t hi ht
    obtain ⟨us, rfl, hus⟩ := hi
    match us, hus with
    | [u], hus =>
      rw [toTy_list] at ht ⊢
      cases ha : toTy T (tvars.zip args) a with
      | error => rw [ha] at ht; cases ht
      | ok t' => rw [ha] at ht; cases ht; rw [ih hus.1 ha]; rfl
  | case5 n as h1 h2 h3 h4 ih =>
    intro s t hi ht
    obtain ⟨us, rfl, hus⟩ := hi
    have hl := instOfs_length hus
    rw [toTy_con' h1 h2 h3 h4] at ht
    have g1 : n = "Int" → us = [] → False := fun h h' => h1 h (List.length_eq_zero_iff.1 (by rw [← hl, h']; rfl))
    have g2 : n = "String" → us = [] → False := fun h h' => h2 h (List.length_eq_zero_iff.1 (by rw [← hl, h']; rfl))
    have g3 : n = "Bool" → us = [] → False := fun h h' => h3 h (List.length_eq_zero_iff.1 (by rw [← hl, h']; rfl))
    have g4 : ∀ t, n = "List" → us = [t] → False := fun t h h' => by
      subst h'
      match as, hl with
      | [a], _ => exact h4 a h rfl
    rw [toTy_con' g1 g2 g3 g4]
    obtain ⟨ts, hts, hc⟩ := Except.bind_ok.1 ht
    rw [lists hus ih hts]
    exact hc
  | case6 ps r ihp ihr =>
    intro s t hi ht
    obtain ⟨us, u, rfl, hus, hu⟩ := hi
    rw [toTy_fn] at ht ⊢
    obtain ⟨ts, hts, ht⟩ := Except.bind_ok.1 ht
    obtain ⟨tr, htr, ht⟩ := Except.bind_ok.1 ht
    rw [lists hus ihp hts, ihr hu htr]
    exact ht
  | case7 ts ih =>
    intro s t hi ht
    obtain ⟨us, rfl, hus⟩ := hi
    rw [toTy_tuple] at ht ⊢
    cases hts : ts.mapM (toTy T (tvars.zip args)) with
    | error => rw [hts] at ht; cases ht
    | ok ts' => rw [hts] at ht; rw [lists hus ih hts]; exact ht
  | case8 n t0 hl =>
    intro s t hi ht
    rw [toTy.eq_8, hl] at ht
    cases ht
    obtain ⟨x, hx, hfx⟩ := lookup_zip_mapM tvars hargs hl
    simp only [Typed.InstOf, hx] at hi
    subst hi
    exact hfx
  | case9 n hl =>
    intro s t _ ht
    rw [toTy.eq_8, hl] at ht
    cases ht
  | case10 =>
    intro s t _ ht
    rw [toTy.eq_9] at ht
    cases ht

theorem holeFrees_iff : {ts : List SurfaceTy} → SurfaceTy.holeFrees ts = true ↔ ∀ t ∈ ts, t.holeFree = true
  | [] => by simp [SurfaceTy.holeFrees]
  | t :: ts => by simp [SurfaceTy.holeFrees, holeFrees_iff]

/-- `toTy` reads only a type without holes. -/
theorem toTy_holeFree (s : SurfaceTy) : ∀ {t : Ty}, toTy T σ s = .ok t → s.holeFree = true := by
  induction s using toTy.induct σ with
  | case1 | case2 | case3 => intro _ _; rfl
  | case4 a ih =>
    intro t ht
    rw [toTy_list] at ht
    cases ha : toTy T σ a with
    | error => rw [ha] at ht; cases ht
    | ok t' => simpa [SurfaceTy.holeFree, SurfaceTy.holeFrees] using ih ha
  | case5 n as h1 h2 h3 h4 ih =>
    intro t ht
    rw [toTy_con' h1 h2 h3 h4] at ht
    obtain ⟨ts, hts, -⟩ := Except.bind_ok.1 ht
    simp only [SurfaceTy.holeFree, holeFrees_iff]
    intro a ha
    obtain ⟨y, hy⟩ := List.mapM_except_ok_of_mem as hts a ha
    exact ih a ha hy
  | case6 ps r ihp ihr =>
    intro t ht
    rw [toTy_fn] at ht
    obtain ⟨ts, hts, ht⟩ := Except.bind_ok.1 ht
    obtain ⟨tr, htr, -⟩ := Except.bind_ok.1 ht
    simp only [SurfaceTy.holeFree, Bool.and_eq_true, holeFrees_iff]
    exact ⟨fun a ha => by obtain ⟨y, hy⟩ := List.mapM_except_ok_of_mem ps hts a ha; exact ihp a ha hy, ihr htr⟩
  | case7 ts ih =>
    intro t ht
    rw [toTy_tuple] at ht
    cases hts : ts.mapM (toTy T σ) with
    | error => rw [hts] at ht; cases ht
    | ok ts' =>
      simp only [SurfaceTy.holeFree, holeFrees_iff]
      intro a ha
      obtain ⟨y, hy⟩ := List.mapM_except_ok_of_mem ts hts a ha
      exact ih a ha hy
  | case8 => intro _ _; rfl
  | case9 n hl => intro t ht; rw [toTy.eq_8, hl] at ht; cases ht
  | case10 => intro t ht; rw [toTy.eq_9] at ht; cases ht

end Elab

end Tazuna.Ir
