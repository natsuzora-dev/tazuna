import Tazuna.Ir.Elab
import Tazuna.Ir.Globals
import Tazuna.Ir.Lower
import Tazuna.Ir.Program

/-! A program's definitions: each global a root reaches, at the type arguments it is named with, and each function its body
keeps. -/

namespace Tazuna.Ir.Load

open Surface (SurfaceTy)
open Elab

variable {W : NodeRef → Prop} {c : LoadContext W} {g : Bool}

/-- A global at type arguments. -/
structure Instance (c : LoadContext W) (g : Bool) where
  global : Nat
  defined : global < c.n
  args : List Ty
  ok : ∀ a ∈ args, Ty.Ok c.types g a ∧ a.keptFree = true
  length : args.length = (c.globals.get global defined).sig.tvars.length

namespace Instance

def source (a : Instance c g) : Global W c.types a.global := c.globals.get a.global a.defined

def name (a : Instance c g) : GlobalName := ⟨a.source.name, a.args⟩

def σ (a : Instance c g) : List (String × Ty) := a.source.sig.tvars.zip a.args

def TypeAt (a : Instance c g) (t : Ty) : Prop := toTy c.types a.σ a.source.sig.ty = .ok t

theorem name_inj {a b : Instance c g} (h : a.name = b.name) : a = b := by
  obtain ⟨i, hi, as, _, _⟩ := a
  obtain ⟨j, hj, bs, _, _⟩ := b
  obtain ⟨hn, rfl⟩ := GlobalName.mk.inj h
  have e1 := c.globals.get_name i hi
  have e2 := c.globals.get_name j hj
  rw [← show (c.globals.get i hi).name = (c.globals.get j hj).name from hn] at e2
  obtain rfl : i = j := (List.Nodup.getElem?_inj (by rw [Globals.length_names]; exact hi) c.names).1 (e1.trans e2.symm)
  rfl

theorem type_eq {a b : Instance c g} (h : a.name = b.name) {t u : Ty} (ht : a.TypeAt t) (hu : b.TypeAt u) : t = u := by
  obtain rfl := name_inj h
  exact Except.ok.inj (ht.symm.trans hu)

theorem conv (a : Instance c g) (t : SurfaceTy) (h : WfTy c.types (· ∈ a.source.sig.tvars) false t) :
    ∃ u, toTy c.types a.σ t = .ok u :=
  toTy_ok (fun _ hn => let ⟨u, _, h⟩ := Infer.lookup_zip_mem _ _ hn a.length.symm; ⟨u, h⟩) t h

/-- A name an instance's body writes: a global before its own, with the type it has there. -/
abbrev Below (a : Instance c g) (t : Ty) : Type := {b : Instance c g // b.global < a.global ∧ b.TypeAt t}

end Instance

def toTysOk {T : TypeTable} {σ : List (String × Ty)} (hσ : ∀ p ∈ σ, Ty.Ok T g p.2 ∧ p.2.keptFree = true) : (ss : List SurfaceTy) →
    (∀ s ∈ ss, ∃ u, toTy T σ s = .ok u) → {us : List Ty // (∀ u ∈ us, Ty.Ok T g u ∧ u.keptFree = true) ∧ ss.mapM (toTy T σ) = .ok us}
  | [], _ => ⟨[], (fun _ h => by cases h), rfl⟩
  | s :: ss, hcs =>
    let p : {u : Ty // (Ty.Ok T g u ∧ u.keptFree = true) ∧ toTy T σ s = .ok u} :=
      match h : toTy T σ s with
      | .ok u => ⟨u, ⟨toTy_closed (ok_closed T g) (fun p hp => (hσ p hp).1) s h,
          toTy_closed (keptFree_closed T) (fun p hp => (hσ p hp).2) s h⟩, rfl⟩
      | .error _ => absurd (hcs s List.mem_cons_self) fun ⟨_, hu⟩ => by rw [h] at hu; cases hu
    let ⟨u, hu, hs⟩ := p
    let ⟨us, hus, hss⟩ := toTysOk hσ ss fun x hx => hcs x (List.mem_cons_of_mem _ hx)
    ⟨u :: us, fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hu
      · exact hus x hx, List.mapM_except_cons.2 ⟨u, us, hs, hss, rfl⟩⟩

theorem scFits_written {T : TypeTable} {σ : List (String × Ty)} : {ps : List (String × SurfaceTy)} →
    {tys : List Ty} → {sc : Typed.Sc} → (ps.map (·.2)).mapM (toTy T σ) = .ok tys → Infer.Written sc ps →
    ScFits T σ ((ps.map (·.1)).zip tys) sc
  | [], tys, [], h, _ => by simp [pure, Except.pure] at h; subst h; trivial
  | (n, ty) :: ps, tys, (m, s) :: sc, h, ⟨hnm, hs, hw⟩ => by
    obtain ⟨u, us, hu, hus, rfl⟩ := List.mapM_except_cons.1 h
    exact ⟨hnm.symm, by rw [hs (toTy_holeFree ty hu)]; exact Fits.of_toTy hu, scFits_written hus hw⟩

namespace Instance

abbrev Kept (a : Instance c g) := Lower.PieceIndex W c.types g a.Below

def context (a : Instance c g) : ElabContext W c.types g a.global a.Below a.Kept :=
  have hσ : ∀ p ∈ a.σ, Ty.Ok c.types g p.2 ∧ p.2.keptFree = true := fun p hp => a.ok p.2 (List.of_mem_zip hp).2
  { σ := a.σ
    table := c.typesOk
    σOk := fun p hp => (hσ p hp).1
    σFree := fun p hp => (hσ p hp).2
    sigAt := a.source.sigAt
    global := fun j targs hconv hs =>
      let ⟨args, hargs, hmap⟩ := toTysOk hσ targs hconv
      have hj : a.source.sigAt j = some (c.globals.get j (Nat.lt_trans j.isLt a.defined)).sig := c.aligned a.global a.defined j
      let b : Instance c g := ⟨j, Nat.lt_trans j.isLt a.defined, args, hargs, by
        obtain ⟨_, sig, hsig, hl, -⟩ := hs
        rw [hj] at hsig
        cases hsig
        rw [List.mapM_except_length targs hmap, hl]⟩
      match ht : toTy c.types b.σ b.source.sig.ty with
      | .ok t => ⟨t, ⟨b, j.isLt, ht⟩, toTy_closed (ok_closed _ g) (fun p hp => (hargs p.2 (List.of_mem_zip hp).2).1) _ ht,
          fun s ⟨sig, hsig, _, hinst⟩ => by
            rw [hj] at hsig
            cases hsig
            exact Fits.of_toTy (toTy_instOf hmap _ hinst ht)⟩
      | .error _ => absurd (b.conv _ b.source.sigWf) fun ⟨_, hu⟩ => by rw [ht] at hu; cases hu
    keep := Lower.keep }

def inGlobal {α : Type} (a : Instance c g) (e : E W α) : Except (LoadError W) α := e.mapError (·.inGlobal a.source.name)

def elaborate (a : Instance c g) : E W (Out W c.types g a.Below a.Kept [] a.TypeAt) :=
  let cx := a.context
  have hconvs {e : Typed.Expr (RefIn W) (Elab.Ref a.global) SurfaceTy}
      (h : e.AllTys (WfTy c.types (· ∈ a.source.sig.tvars) false)) : e.AllTys (Conv cx) :=
    Typed.Expr.allTys_mono (fun t ht => a.conv t ht) e h
  match hb : a.source.body with
  | .fn params ret body => do
    have htyped : ∃ sc t, Infer.Written sc (params.map (·.2)) ∧ Typed.HasTy c.types (Typed.refO a.source.sigAt) sc body t ∧
        (ret.holeFree = true → t = ret) := by have := a.source.typed; rw [hb] at this; exact this
    have hwf : (∀ ty ∈ ret :: params.map (·.2.2), WfTy c.types (· ∈ a.source.sig.tvars) false ty) ∧
        body.AllTys (WfTy c.types (· ∈ a.source.sig.tvars) false) := by have := a.source.wf; rw [hb] at this; exact this
    let ⟨tys, hl, htys, hmap⟩ := toTysAt cx (params.map (·.2.2)) fun t ht => a.conv t (hwf.1 t (List.mem_cons_of_mem _ ht))
    let ⟨rt, hrt, hrtt⟩ := toTyAt cx ret (a.conv ret (hwf.1 ret List.mem_cons_self))
    let pl : Locals := (params.map (·.2.1)).zip tys
    have hl' : tys.length = (params.map (·.2.1)).length := by simpa using hl
    have hpl : ScopeWithin c.types g pl := fun u hu => by rw [ctx_zip hl'] at hu; exact htys u hu
    have hfit : ∃ sc, ScopeFits c.types cx.σ pl sc ∧ Typed.HasTy c.types (Typed.refO cx.sigAt) sc body ret := by
      obtain ⟨sc, t, hw, h, hret⟩ := htyped
      rw [hret (toTy_holeFree ret hrtt)] at h
      have hmap' : ((params.map (·.2)).map (·.2)).mapM (toTy c.types cx.σ) = .ok tys := by rw [List.map_map]; exact hmap
      have := (scFits_written hmap' hw).fits (ScopeFits.nil (T := c.types) (σ := cx.σ))
      rw [List.append_nil, List.append_nil, List.map_map] at this
      exact ⟨sc, this, h⟩
    let handle : Option HandleName := if params.isEmpty then handleName? a.source.name else none
    let ⟨bt, be, hbe, hbp⟩ ← elabBody cx handle pl hpl body ⟨hconvs hwf.2, let ⟨sc, h⟩ := hfit; ⟨sc, ret, h⟩⟩
    have hbt : bt = rt := by obtain ⟨sc, hf, h⟩ := hfit; exact (hbp sc ret hf h).eq hrtt
    have hc : ctx pl = tys ++ [] := by rw [ctx_zip hl', List.append_nil]
    pure ⟨.fn tys rt, .lam (hc ▸ be.castTy hbt), ⟨Ty.ok_fn.2 ⟨htys, hrt⟩, (ExprAt.all_cast hc _).2 ((ExprAt.all_castTy hbt be).2 hbe)⟩, by
      have := a.source.sigTy
      rw [hb] at this
      rw [TypeAt, show a.source.sig.ty = _ from this, toTy_fn, show List.mapM (toTy c.types a.σ) _ = _ from hmap,
        show toTy c.types a.σ ret = _ from hrtt]; rfl⟩
  | .const s value => do
    have htyped : ∃ sc, Infer.Written sc [] ∧ Typed.HasTy c.types (Typed.refO a.source.sigAt) sc value s := by
      have := a.source.typed; rw [hb] at this; exact this
    have hwf : WfTy c.types (· ∈ a.source.sig.tvars) false s ∧ value.AllTys (WfTy c.types (· ∈ a.source.sig.tvars) false) := by
      have := a.source.wf; rw [hb] at this; exact this
    let ⟨want, _, hwt⟩ := toTyAt cx s (a.conv s hwf.1)
    have hfit : Typed.HasTy c.types (Typed.refO cx.sigAt) [] value s := by
      obtain ⟨sc, hw, h⟩ := htyped
      match sc, hw with
      | [], _ => exact h
    let ⟨vt, ve, hve, hvp⟩ ← elabExpr cx [] (fun _ h => by cases h) value ⟨hconvs hwf.2, [], s, ScopeFits.nil, hfit⟩
    have hvt : vt = want := (hvp [] s ScopeFits.nil hfit).eq hwt
    pure ⟨want, ve.castTy hvt, (ExprAt.all_castTy hvt ve).2 hve, by
      have := a.source.sigTy
      rw [hb] at this
      rw [TypeAt, show a.source.sig.ty = s from this]; exact hwt⟩

end Instance

/-- A definition by its signature, naming others by name. -/
abbrev Def (W : NodeRef → Prop) (T : TypeTable) : Type :=
  (s : Signature) × s.DefAt T (fun _ => GlobalName) (fun _ _ => SiteName) (RefIn W)

/-- Each name the expression writes is of a definition before the `n`-th. -/
def Names {T : TypeTable} (D : SignatureTable T) (n : Nat) {Γ : List Ty} {t : Ty}
    (e : ExprAt T (fun _ => GlobalName) (fun _ _ => SiteName) (RefIn W) Γ t) : Prop :=
  e.Refs (fun t a => Signatures.At ⟨T, D⟩ n (.global a t)) fun Γ t s => Signatures.At ⟨T, D⟩ n (.site s Γ t)

/-- The definitions made so far, each after those it names. -/
structure State (c : LoadContext W) (g : Bool) where
  table : SignatureTable c.types
  defs : List (Def W c.types)
  signatures : defs.map (·.1) = table.signatures.toList
  names : ∀ (k : Nat) (h : k < defs.length), Names table k defs[k].2.body
  ok : ∀ d ∈ defs, Ty.Ok c.types g (.tuple d.1.captured) ∧ d.2.body.All (Ty.Ok c.types g)
  instances : ∀ n t, .global n t ∈ table.signatures → ∃ a : Instance c g, a.name = n ∧ a.TypeAt t
  owned : ∀ s Γ t, .site s Γ t ∈ table.signatures → ∃ u, .global s.global u ∈ table.signatures

namespace State

def empty : State c g :=
  ⟨.empty, [], rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => (nomatch h), fun _ _ h => by simp [SignatureTable.empty] at h,
    fun _ _ _ h => by simp [SignatureTable.empty] at h⟩

/-- `s` is the signature of a definition made. -/
abbrev Has (st : State c g) (s : Signature) : Prop := s ∈ st.table.signatures

/-- `st'` has the definitions of `st`, and other globals only from before the `n`-th. -/
structure Grown (n : Nat) (st st' : State c g) : Prop where
  has : ∀ s, st.Has s → st'.Has s
  new : ∀ a t, st'.Has (.global a t) → st.Has (.global a t) ∨ ∃ b : Instance c g, b.name = a ∧ b.global < n

theorem Grown.refl (n : Nat) (st : State c g) : Grown n st st := ⟨fun _ h => h, fun _ _ h => .inl h⟩

theorem Grown.trans {n : Nat} {a b d : State c g} (h1 : Grown n a b) (h2 : Grown n b d) : Grown n a d :=
  ⟨fun s h => h2.has s (h1.has s h), fun x t h => (h2.new x t h).elim (h1.new x t) .inr⟩

theorem Grown.mono {n m : Nat} (hn : n ≤ m) {a b : State c g} (h : Grown n a b) : Grown m a b :=
  ⟨h.has, fun x t hx => (h.new x t hx).imp_right fun ⟨b, hb, hl⟩ => ⟨b, hb, Nat.lt_of_lt_of_le hl hn⟩⟩

theorem has_type {st : State c g} {a : Instance c g} {t u : Ty} (h : st.Has (.global a.name t)) (hu : a.TypeAt u) :
    st.Has (.global a.name u) := by
  obtain ⟨b, hb, ht⟩ := st.instances _ _ h
  rwa [← Instance.type_eq hb ht hu]

end State

/-- The positions in `ps`, in the order the source writes the constructs; two of one construct keep their order. -/
def siteRanks (ps : List (RefIn W)) : List Nat :=
  ((ps.map (·.ref.node.index)).zipIdx.mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)).map (·.2)

theorem mem_siteRanks {ps : List (RefIn W)} {i : Nat} (h : i < ps.length) : i ∈ siteRanks ps := by
  have hp : (siteRanks ps).Perm (List.range' 0 ps.length) := by
    unfold siteRanks
    refine ((List.mergeSort_perm _ _).map _).trans ?_
    rw [List.zipIdx_map_snd, List.length_map]
  exact hp.mem_iff.2 (by simpa [List.mem_range'] using h)

theorem idxOf_inj {xs : List Nat} {i j : Nat} (hi : i ∈ xs) (hj : j ∈ xs) (h : xs.idxOf i = xs.idxOf j) : i = j := by
  have e1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hi)
  have e2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hj)
  simp only [h] at e1
  exact e1.symm.trans e2

section
variable (a : Instance c g) (ps : Lower.Pieces W c.types g a.Below)

/-- A function `a`'s body keeps is named by `a` and its rank among them in the source. -/
def siteName (i : Nat) : SiteName := ⟨a.name, (siteRanks (ps.pieces.toList.map (·.ref))).idxOf i + 1⟩

theorem siteName_inj {i j : Nat} (hi : i < ps.size) (hj : j < ps.size) (h : siteName a ps i = siteName a ps j) : i = j := by
  simp only [siteName, SiteName.mk.injEq, Nat.add_right_cancel_iff, true_and] at h
  exact idxOf_inj (mem_siteRanks (by simpa using hi)) (mem_siteRanks (by simpa using hj)) h

def named {Γ : List Ty} {t : Ty} (e : ExprAt c.types a.Below Lower.Place (RefIn W) Γ t) :
    ExprAt c.types (fun _ => GlobalName) (fun _ _ => SiteName) (RefIn W) Γ t :=
  e.map (fun _ _ => True) (fun _ _ _ => True) (fun b _ => b.1.name) (fun i _ => siteName a ps i) id
    (e.refs_iff.2 ⟨fun _ _ => trivial, fun _ _ => trivial⟩)

def pieceDef (i : Fin ps.size) : Def W c.types :=
  let p := ps.pieces[i]
  ⟨.site (siteName a ps i) p.captured p.ty, ⟨p.ref, named a ps p.body⟩⟩

def newDefs {t : Ty} (body : ExprAt c.types a.Below Lower.Place (RefIn W) [] t) : List (Def W c.types) :=
  (List.finRange ps.size).map (pieceDef a ps) ++ [⟨.global a.name t, named a ps body⟩]

variable {a ps}

theorem named_ok {Γ : List Ty} {t : Ty} {e : ExprAt c.types a.Below Lower.Place (RefIn W) Γ t} (h : e.All (Ty.Ok c.types g)) :
    (named a ps e).All (Ty.Ok c.types g) := ExprAt.all_map e _ h

end

/-- The definitions of the instance `a`, whose body `ps` and `body` are, after those of `st`. -/
def State.define (st : State c g) (a : Instance c g) (hnew : ∀ t, ¬ st.Has (.global a.name t)) {t : Ty} (ht : a.TypeAt t)
    (ps : Lower.Pieces W c.types g a.Below) (body : ExprAt c.types a.Below Lower.Place (RefIn W) [] t)
    (hbody : Lower.Within ps.pieces ps.size body) (ok : body.All (Ty.Ok c.types g))
    (hglobals : ∀ x ∈ ps.pieces.toList.flatMap (·.body.globals) ++ body.globals, st.Has (.global x.2.1.name x.1)) :
    {st' : State c g // (∀ s, st.Has s → st'.Has s) ∧ st'.Has (.global a.name t) ∧
      ∀ b u, st'.Has (.global b u) → st.Has (.global b u) ∨ b = a.name} :=
  let ds := newDefs a ps body
  have hsig : ds.map (·.1) = (List.finRange ps.size).map (fun i => (pieceDef a ps i).1) ++ [.global a.name t] := by
    simp [ds, newDefs, Function.comp_def]
  have hnodup : ((st.table.signatures.toList ++ ds.map (·.1)).map (·.name)).Nodup := by
    rw [hsig, List.map_append, List.map_append, List.nodup_append]
    refine ⟨st.table.nodup, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨?_, by simp, ?_⟩
      · rw [List.map_map]
        refine List.Pairwise.map _ (S := (· ≠ ·)) (fun i j hij h => hij ?_) (List.nodup_finRange _)
        exact Fin.ext (siteName_inj a ps i.isLt j.isLt (DefName.site.inj h))
      · intro x hx y hy
        simp only [List.map_map, List.mem_map] at hx
        obtain ⟨i, -, rfl⟩ := hx
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
        subst hy
        exact fun h => nomatch h
    · intro x hx y hy hxy
      subst hxy
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      have hs := Array.mem_toList_iff.1 hs
      rcases List.mem_append.1 hy with hy | hy
      · simp only [List.map_map, List.mem_map] at hy
        obtain ⟨i, -, hi⟩ := hy
        cases s with
        | global => cases hi
        | site n Γ u =>
          have hn : siteName a ps i = n := DefName.site.inj hi
          obtain ⟨u, hu⟩ := st.owned _ _ _ hs
          exact hnew u (by rw [← hn] at hu; exact hu)
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
        cases s with
        | global n u => exact hnew u (by rw [← DefName.global.inj hy]; exact hs)
        | site => cases hy
  have hok : ∀ d ∈ ds, (Ty.Ok c.types g (.tuple d.1.captured) ∧ d.2.body.All (Ty.Ok c.types g)) ∧ d.1.Captures c.types := fun d hd => by
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hd
      let p := ps.pieces[i]
      exact ⟨⟨p.okCaptured, named_ok p.ok⟩, p.okCaptured.within, p.structureFree, p.noFn⟩
    · obtain rfl := List.mem_singleton.1 hd
      exact ⟨⟨⟨rfl, rfl, fun _ => rfl⟩, named_ok ok⟩, trivial⟩
  let ⟨table, htable⟩ := st.table.append (ds.map (·.1)) hnodup fun s hs => by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hs; exact (hok d hd).2
  have hsize : st.table.signatures.size = st.defs.length := by
    rw [← Array.length_toList, ← st.signatures, List.length_map]
  have hmem (s : Signature) : s ∈ table.signatures ↔ st.Has s ∨ s ∈ ds.map (·.1) := by
    rw [← Array.mem_toList_iff, htable, List.mem_append, Array.mem_toList_iff]
  have hold (n : Nat) (hn : n ≤ st.defs.length) {s : Signature} (h : Signatures.At ⟨c.types, st.table⟩ n s) :
      Signatures.At ⟨c.types, table⟩ n s := by
    obtain ⟨k, hk, hs⟩ := h
    refine ⟨k, hk, ?_⟩
    rw [← Array.getElem?_toList, htable, List.getElem?_append_left (by rw [Array.length_toList, hsize]; omega), Array.getElem?_toList]
    exact hs
  have hglobal (n : Nat) (hn : st.defs.length ≤ n) {s : Signature} (h : st.Has s) : Signatures.At ⟨c.types, table⟩ n s := by
    obtain ⟨k, hk, hs⟩ := Array.getElem_of_mem h
    obtain ⟨k', hk', hs'⟩ := hold _ (Nat.le_refl _) (s := s) ⟨k, hsize ▸ hk, Array.getElem?_eq_some_iff.2 ⟨hk, hs⟩⟩
    exact ⟨k', Nat.lt_of_lt_of_le hk' hn, hs'⟩
  have hnames (j : Nat) {Γ : List Ty} {u : Ty} (e : ExprAt c.types a.Below Lower.Place (RefIn W) Γ u)
      (hj : j ≤ ps.size) (he : Lower.Within ps.pieces j e) (hs : ∀ x ∈ e.globals, st.Has (.global x.2.1.name x.1)) :
      Names table (st.defs.length + j) (named a ps e) := by
    have hsite (Γ : List Ty) (t : Ty) (i : Lower.Place Γ t) : Lower.At ps.pieces j Γ t i →
        Signatures.At ⟨c.types, table⟩ (st.defs.length + j) (.site (siteName a ps i) Γ t) := fun ⟨hi, p, hp, hΓ, ht⟩ =>
      ⟨st.defs.length + i, Nat.add_lt_add_left hi _, by
        have hi' : i < ps.size := Nat.lt_of_lt_of_le hi hj
        show table.signatures[st.defs.length + i]? = _
        rw [← Array.getElem?_toList, htable, List.getElem?_append_right (by rw [Array.length_toList, hsize]; omega),
          Array.length_toList, hsize, Nat.add_sub_cancel_left, hsig, List.getElem?_append_left (by simpa using hi')]
        obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.1 hp
        simp [pieceDef, hi', hΓ, ht]⟩
    unfold named Names
    exact ExprAt.refs_map (qg := fun t b => st.Has (.global b.1.name t)) (qs := Lower.At ps.pieces j)
      (pg' := fun t n => Signatures.At ⟨c.types, table⟩ (st.defs.length + j) (.global n t))
      (ps' := fun Γ t n => Signatures.At ⟨c.types, table⟩ (st.defs.length + j) (.site n Γ t))
      (fun _ _ _ h => hglobal _ (Nat.le_add_right _ _) h) (fun Γ t i _ h => hsite Γ t i h) e _
      (e.refs_iff.2 ⟨hs, (e.refs_iff.1 he).2⟩)
  ⟨{  table
      defs := st.defs ++ ds
      signatures := by rw [List.map_append, st.signatures, htable]
      names := fun k hk => by
        by_cases hlt : k < st.defs.length
        · rw [List.getElem_append_left hlt]
          exact ExprAt.refs_mono (fun _ _ h => hold k (Nat.le_of_lt hlt) h) (fun _ _ _ h => hold k (Nat.le_of_lt hlt) h) _ (st.names k hlt)
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
          have hj : j < ds.length := by rw [List.length_append] at hk; omega
          have hds : ds.length = ps.size + 1 := by simp [ds, newDefs]
          rw [show (st.defs ++ ds)[st.defs.length + j] = ds[j] by simp]
          by_cases hjn : j < ps.size
          · have e : ds[j]'(by simp [ds, newDefs]; omega) = pieceDef a ps ⟨j, hjn⟩ := by
              simp only [ds, newDefs]
              rw [List.getElem_append_left (by simpa using hjn)]; simp
            rw [e]
            exact hnames j _ (Nat.le_of_lt hjn) (ps.ordered j hjn) fun x hx => hglobals x
              (List.mem_append_left _ (List.mem_flatMap.2 ⟨ps.pieces[j], by simp, hx⟩))
          · have hje : j = ps.size := by omega
            subst hje
            have e : ds[ps.size]'(by simp [ds, newDefs]) = ⟨.global a.name t, named a ps body⟩ := by
              simp only [ds, newDefs]
              rw [List.getElem_append_right (by simp)]; simp
            rw [e]
            exact hnames _ _ (Nat.le_refl _) hbody fun x hx => hglobals x (List.mem_append_right _ hx)
      ok := fun d hd => (List.mem_append.1 hd).elim (st.ok d) fun hd => (hok d hd).1
      instances := fun n u h => by
        rcases (hmem _).1 h with h | h
        · exact st.instances n u h
        · rw [hsig] at h
          rcases List.mem_append.1 h with h | h
          · obtain ⟨i, -, hi⟩ := List.mem_map.1 h; cases hi
          · obtain ⟨rfl, rfl⟩ := Signature.global.inj (List.mem_singleton.1 h); exact ⟨a, rfl, ht⟩
      owned := fun s Γ u h => by
        rcases (hmem _).1 h with h | h
        · obtain ⟨u, hu⟩ := st.owned s Γ u h; exact ⟨u, (hmem _).2 (.inl hu)⟩
        · rw [hsig] at h
          rcases List.mem_append.1 h with h | h
          · obtain ⟨i, -, hi⟩ := List.mem_map.1 h
            obtain ⟨rfl, -, -⟩ := Signature.site.inj hi
            exact ⟨t, (hmem _).2 (.inr (by rw [hsig]; exact List.mem_append_right _ List.mem_cons_self))⟩
          · cases List.mem_singleton.1 h },
    fun s h => (hmem s).2 (.inl h), (hmem _).2 (.inr (by rw [hsig]; exact List.mem_append_right _ List.mem_cons_self)),
    fun b u h => ((hmem _).1 h).imp_right fun h => by
      rw [hsig] at h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨i, -, hi⟩ := List.mem_map.1 h; cases hi
      · exact (Signature.global.inj (List.mem_singleton.1 h)).1⟩

section
variable {n : Nat} (dem : (b : Instance c g) → b.global < n → (st : State c g) →
  Except (LoadError W) {st' : State c g // State.Grown n st st' ∧ ∃ t, st'.Has (.global b.name t)})

/-- Demands each instance of the list, in order. -/
def demandAll : (bs : List ((t : Ty) × {b : Instance c g // b.global < n ∧ b.TypeAt t})) → (st : State c g) →
    Except (LoadError W) {st' : State c g // State.Grown n st st' ∧ ∀ x ∈ bs, st'.Has (.global x.2.1.name x.1)}
  | [], st => pure ⟨st, .refl n st, fun _ h => nomatch h⟩
  | ⟨t, b⟩ :: bs, st => do
    let ⟨st1, g1, h1⟩ ← dem b.1 b.2.1 st
    let ⟨st2, g2, h2⟩ ← demandAll bs st1
    pure ⟨st2, g1.trans g2, fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · obtain ⟨u, hu⟩ := h1; exact g2.has _ (State.has_type hu b.2.2)
      · exact h2 x hx⟩

end

/-- The state with the instance `a` and all it reaches. -/
def demand (a : Instance c g) (st : State c g) :
    Except (LoadError W) {st' : State c g // State.Grown (a.global + 1) st st' ∧ ∃ t, st'.Has (.global a.name t)} :=
  match hp : st.table.places[DefName.global a.name]? with
  | some k => pure ⟨st, .refl _ st, by
      obtain ⟨s, hs, hn⟩ := st.table.of_place hp
      cases s with
      | global n t => obtain rfl := DefName.global.inj hn; exact ⟨t, hs⟩
      | site => cases hn⟩
  | none => do
    let ⟨t, e, ok, ht⟩ ← a.inGlobal a.elaborate
    let ⟨ps, _, body, u, q⟩ := Lower.expr .empty e
    let ⟨st1, g1, h1⟩ ← demandAll (fun b _ st => do
      let ⟨st', gr, h⟩ ← demand b st
      pure ⟨st', gr.mono (by omega), h⟩) (ps.pieces.toList.flatMap (·.body.globals) ++ body.globals) st
    have hnew : ∀ t, ¬ st1.Has (.global a.name t) := fun t h => (g1.new _ t h).elim
      (fun h => st.table.not_mem_of_place hp _ h rfl)
      fun ⟨b, hb, hl⟩ => by rw [Instance.name_inj hb] at hl; exact Nat.lt_irrefl _ hl
    let ⟨st2, h2, ha, hn⟩ := st1.define a hnew ht ps body u ⟨ok.1, q ok.2⟩ h1
    pure ⟨st2, ⟨fun s h => h2 s (g1.has s h), fun b t h => (hn b t h).elim
      (fun h => ((g1.mono (Nat.le_succ _)).new b t h)) fun h => .inr ⟨a, h.symm, Nat.lt_succ_self _⟩⟩, t, ha⟩
termination_by a.global

end Tazuna.Ir.Load
