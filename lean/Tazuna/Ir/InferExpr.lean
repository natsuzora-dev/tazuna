import Tazuna.Ir.Infer
import Std.Data.String.ToNat

/-! Inference of expressions, blocks and calls, each returning its typing (`Typing`) in every refinement of the
substitution it ends with. -/

namespace Tazuna.Ir.Infer

open Surface (SurfaceTy At)
open Elab (E Failure Placed Sig)
open Unify (ITy Head Subst Ext)
open Typed (Sc surfOf? surfOfs?)

variable {k : Nat}

theorem sizeOf_at_pos (p : At) : 0 < sizeOf p := by cases p; simp; omega

theorem sizeOf_list_pos {α : Type} [SizeOf α] (l : List α) : 0 < sizeOf l := by
  cases l
  · simp
  · simp; omega

inductive Pass where
  | plain | lambda | callback
deriving BEq

/-- The node or block a call's arguments come from, which bounds what inferring them recurses on. -/
abbrev Parent := Surface.Node ⊕ List Surface.Stmt

/-- What fills one parameter of a call; `P` is what a piped value is. -/
inductive Slot (parent : Parent) (P : Type) where
  | written (e : Surface.Expr) (h : sizeOf e < sizeOf parent)
  | shorthand (pos : At) (label : String)
  | piped (v : P)
  | callback (pos : At) (pats : List (Surface.Pat × Option SurfaceTy)) (rest : List Surface.Stmt)
      (h : sizeOf rest + 3 < sizeOf parent)

def Slot.pass {parent : Parent} {P : Type} : Slot parent P → Pass
  | .written (.mk _ (.lam ..)) _ => .lambda
  | .callback .. => .callback
  | _ => .plain

/-- What a call applies: a function with its labels, as many as its function type's parameters, or a constructor. -/
inductive Callee (cx : Cx k) (sc : Scope) (s : St) where
  | fn (r : ExprRes cx sc s) (what : String) (labels : Option (List (Option String)))
      (arity : ∀ ls, labels = some ls → ∃ ys, r.t = .app .fn ys ∧ ys.length = ls.length + 1)
  | ctor (type variant : String) (pos : At)

def argSlots {parent : Parent} {P : Type} (args : List Surface.Arg) (h : sizeOf args < sizeOf parent) :
    List (Placed (Slot parent P)) :=
  args.attach.map fun ⟨a, ha⟩ => match a with
    | .value label v => { pos := v.pos, label, value := .written v (by
        have := List.sizeOf_lt_of_mem ha; simp at this; omega) }
    | .shorthand pos label => { pos, label := some label, value := .shorthand pos label }

/-- Where a capture's hole sits: after the last argument before it. -/
def holePos (pos : At) (before : List Surface.Arg) : At :=
  match before.getLast? with
  | some a => ⟨a.pos.line, a.pos.col + 1⟩
  | none => pos

/-- An argument typed at the type `want` of the parameter it fills, in every refinement of `s`. -/
abbrev Arg (cx : Cx k) (sc : Scope) (s : St) (want : ITy) :=
  {x : TE k // Holds s.sub fun σ => Typing cx σ sc x want}

def Arg.lift {cx : Cx k} {sc : Scope} {a b : St} {want : ITy} (h : Ext a.sub b.sub) (x : Arg cx sc a want) :
    Arg cx sc b want :=
  ⟨x.1, x.2.mono h⟩

/-- One parameter of a call: what fills it, the type it wants, and the argument once a pass checked it. -/
structure Pos (cx : Cx k) (sc : Scope) (parent : Parent) (P : Type) (s : St) where
  slot : Option (Slot parent P)
  want : ITy
  arg : Option (Arg cx sc s want)

def Pos.lift {cx : Cx k} {sc : Scope} {parent : Parent} {P : Type} {a b : St} (h : Ext a.sub b.sub)
    (p : Pos cx sc parent P a) : Pos cx sc parent P b :=
  ⟨p.slot, p.want, p.arg.map (Arg.lift h)⟩

/-- What a callee is applied as: its labels and parameter types, and the node its arguments make, typed at `r`. -/
structure Head (cx : Cx k) (sc : Scope) (s : St) where
  what : String
  labels : List (Option String)
  ps : List ITy
  r : ITy
  len : labels.length = ps.length
  build : List (TE k) → TE k
  typed : Holds s.sub fun σ => ∀ as : List (TE k),
    Typed.HasTys cx.T (refTy cx) (scS σ sc) (Typed.Expr.maps (Sg σ) as) (ps.map (Sg σ)) → Typing cx σ sc (build as) r

def Head.lift {cx : Cx k} {sc : Scope} {a b : St} (h : Ext a.sub b.sub) (x : Head cx sc a) : Head cx sc b :=
  { x with typed := x.typed.mono h }

/-- What a call's callee is applied as, given how many arguments fill it. -/
def callHead (cx : Cx k) (sc : Scope) (pos : At) (s : St) (c : Callee cx sc s) (nargs : Nat) (refused : Bool) :
    IM s (Head cx sc) :=
  match c with
  | .ctor type variant cpos => do
    if refused then fail cpos s!"{variant} called through a pipe or use: the converter refuses this"
    let ⟨s1, e1, r⟩ ← variantType cx cpos type variant s
    pure ⟨s1, e1, ⟨s!"constructor {variant}", r.fields.map (·.1), r.fields.map (·.2), r.ty, by simp,
      fun as => .mk pos (.ctor type variant r.ty as),
      fun s' _ as hall => ⟨rfl, r.targs.map (Sg s'.pairs), r.fields.map fun f => Sg s'.pairs f.2,
        r.variantOf s'.pairs, by simpa [List.map_map, Function.comp_def] using hall⟩⟩⟩
  | .fn r what labels arity =>
    match hp : r.t.apply s.sub.pairs with
    | .app .fn (rt :: ps) =>
      pure ⟨s, Unify.Ext.refl _, ⟨what, labels.elim (ps.map fun _ => none) id, ps, rt,
        (by
          cases hl : labels with
          | none => simp
          | some ls =>
            obtain ⟨ys, hys, hlen⟩ := arity ls hl
            rw [hys] at hp
            simp only [ITy.apply, ITy.app.injEq] at hp
            have := congrArg List.length hp.2
            rw [applys_eq, List.length_map, hlen, List.length_cons] at this
            show ls.length = ps.length
            omega),
        fun as => .mk pos (.call r.x as),
        fun s' e as hall => ⟨ps.map (Sg s'.pairs), by
          have h1 := r.typed s' e
          have h2 := holds_prune s.sub r.t s' e
          rw [hp] at h2
          simp only [Typing] at h1
          rw [← h2, show ITy.app .fn (rt :: ps) = fnT ps rt from rfl, Sg_fnT] at h1
          exact h1, hall⟩⟩⟩
    | _ => do
      let f := freshMany nargs s
      let g := fresh f.st
      let ⟨s3, e3, ⟨h⟩⟩ ← unifyAt pos (fnT f.val.1 g.val) r.t g.st
      pure ⟨s3, f.ext.trans (g.ext.trans e3), ⟨what, f.val.1.map fun _ => none, f.val.1, g.val,
        by simp, fun as => .mk pos (.call r.x as),
        fun s' e as hall => ⟨f.val.1.map (Sg s'.pairs), by
          have h1 := r.typed s' (f.ext.trans (g.ext.trans (e3.trans e)))
          simp only [Typing] at h1
          rw [← h s' e, Sg_fnT] at h1
          exact h1, hall⟩⟩⟩

theorem lookup_mid {β : Type} {n : String} {v : β} : (A : List (String × β)) → (B : List (String × β)) →
    n ∉ A.map Prod.fst → (A ++ (n, v) :: B).lookup n = some v
  | [], _, _ => by simp
  | (m, w) :: A, B, h => by
    have hm : (n == m) = false := by
      simp only [List.map_cons, List.mem_cons, not_or] at h; simpa using h.1
    simp only [List.cons_append, List.lookup, hm]
    exact lookup_mid A B (by simp at h; simpa using h.2)

/-- A lambda's parameters: each at its annotation, else at the type the hint gives it, else fresh. -/
def lamParams (cx : Cx k) (pos : At) (s : St) : List (Surface.Param × Option ITy) → IM s fun _ => List (String × ITy)
  | [] => pure ⟨s, Unify.Ext.refl _, []⟩
  | (p, h) :: rest => do
    let ⟨s1, e1, q⟩ ← (match p with
      | .mk n (some a) => do
        let ⟨_⟩ ← checkWritten cx.T true pos a
        let o := annotation cx.rigid a s
        match h with
        | some h => do
          let ⟨s2, e2, _⟩ ← unifyAt pos h o.val o.st
          pure ⟨s2, o.ext.trans e2, (n, o.val)⟩
        | none => pure ⟨o.st, o.ext, (n, o.val)⟩
      | .mk n none => match h with
        | some h => pure ⟨s, Unify.Ext.refl _, (n, h)⟩
        | none => let f := fresh s; pure ⟨f.st, f.ext, (n, f.val)⟩ : IM s fun _ => String × ITy)
    let ⟨s2, e2, qs⟩ ← lamParams cx pos s1 rest
    pure ⟨s2, e1.trans e2, q :: qs⟩

/-- A `use` callback's parameters from `k` on, after the parameters `P` and the patterns' bindings `D` before: the
parameters, the `let`s binding each pattern that is not a variable, those `let`s' bindings, and that the statements the
callback runs, typed in the scope after the `let`s, are typed after the parameters. -/
structure UseRes (cx : Cx k) (sc : Scope) (P : List (String × ITy)) (D : Scope) (ts : List ITy) (s : St) where
  params : List (String × ITy)
  lets : List (Typed.Stmt (Elab.Ref k) ITy)
  binds : Scope
  types : params.map (·.2) = ts
  typed : Holds s.sub fun σ => ∀ (rest : List (Typed.Stmt (Elab.Ref k) ITy)) t, rest ≠ [] →
    Typed.StmtsTy cx.T (refTy cx) (scS σ (binds ++ D ++ (P ++ params) ++ sc)) (Typed.Stmt.maps (Sg σ) rest) t →
    Typed.StmtsTy cx.T (refTy cx) (scS σ (D ++ (P ++ params) ++ sc)) (Typed.Stmt.maps (Sg σ) (lets ++ rest)) t



theorem stmts_maps_ne {γ τ σ : Type} (f : τ → σ) : {a : List (Typed.Stmt γ τ)} → a ≠ [] → Typed.Stmt.maps f a ≠ []
  | .let_ _ _ _ :: _, _ | .expr _ :: _, _ => by simp [Typed.Stmt.maps]

theorem le_sum_of_mem' : {l : List Nat} → {x : Nat} → x ∈ l → x ≤ l.sum
  | _ :: l, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · have := le_sum_of_mem' h; simp; omega

/-- `base`, or, where `names` holds it, `base` with primes longer than every name there: a callback parameter no pattern
of the same `use` binds, so the `let` that reads it finds it. -/
def freshName (base : String) (names : List String) : {n : String // n ∉ names} :=
  if h : base ∈ names then
    ⟨base ++ String.ofList (List.replicate ((names.map String.length).sum + 1) '\''), fun hm => by
      have h1 := le_sum_of_mem' (List.mem_map_of_mem (f := String.length) hm)
      simp [String.length_append] at h1
      omega⟩
  else ⟨base, h⟩

def useParams (cx : Cx k) (sc : Scope) (pos : At) (s : St) (P : List (String × ITy)) (D : Scope)
    (names : List String) (hnames : ∀ x ∈ P.map (·.1) ++ D.map (·.1), x ∈ names) :
    (items : List (((Surface.Pat × Option SurfaceTy) × ITy) × Nat)) →
      IM s (UseRes cx sc P D (items.map (·.1.2)))
  | [] => pure ⟨s, Unify.Ext.refl _, ⟨[], [], [], rfl, fun _ _ rest t _ h => by simpa using h⟩⟩
  | (((p, ann), t), j) :: items => do
    let ⟨s1, e1, _⟩ ← (match ann with
      | some a => do
        let ⟨_⟩ ← checkWritten cx.T true pos a
        let o := annotation cx.rigid a s
        let ⟨s2, e2, _⟩ ← unifyAt pos o.val t o.st
        pure ⟨s2, o.ext.trans e2, ()⟩
      | none => pure ⟨s, Unify.Ext.refl _, ()⟩ : IM s fun _ => Unit)
    let ⟨s2, e2, q⟩ ← inferPat cx t s1 p
    match hq : q.p with
    | .mk _ (.var n) =>
      let ⟨s3, e3, r⟩ ← useParams cx sc pos s2 (P ++ [(n, t)]) D (names ++ [n]) (fun x hx => by
        simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hx ⊢
        rcases hx with (hx | hx) | hx
        · exact .inl (hnames x (by simp [hx]))
        · exact .inr hx
        · exact .inl (hnames x (by simp [hx]))) items
      pure ⟨s3, e1.trans (e2.trans e3), ⟨(n, t) :: r.params, r.lets, r.binds, by simp [r.types],
        fun s' e rest u hne h => by
          have := r.typed s' e rest u hne (by simpa using h)
          simpa using this⟩⟩
    | .mk _ .discard =>
      let ⟨s3, e3, r⟩ ← useParams cx sc pos s2 (P ++ [("", t)]) D (names ++ [""]) (fun x hx => by
        simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hx ⊢
        rcases hx with (hx | hx) | hx
        · exact .inl (hnames x (by simp [hx]))
        · exact .inr hx
        · exact .inl (hnames x (by simp [hx]))) items
      pure ⟨s3, e1.trans (e2.trans e3), ⟨("", t) :: r.params, r.lets, r.binds, by simp [r.types],
        fun s' e rest u hne h => by
          have := r.typed s' e rest u hne (by simpa using h)
          simpa using this⟩⟩
    | _ =>
      let ⟨n, hn⟩ := freshName s!"use pattern {j}" names
      let ⟨s3, e3, r⟩ ← useParams cx sc pos s2 (P ++ [(n, t)]) (q.bs ++ D) (names ++ [n] ++ q.bs.map (·.1))
        (fun x hx => by
          simp only [List.map_append, List.mem_append, List.map_cons, List.map_nil, List.mem_singleton] at hx ⊢
          rcases hx with (hx | hx) | hx | hx
          · exact .inl (.inl (hnames x (by simp [hx])))
          · exact .inl (.inr hx)
          · exact .inr hx
          · exact .inl (.inl (hnames x (by simp [hx])))) items
      pure ⟨s3, e1.trans (e2.trans e3), ⟨(n, t) :: r.params, .let_ pos q.p (.mk pos (.var n)) :: r.lets,
        r.binds ++ q.bs, by simp [r.types], fun s' e rest u hne h => by
          have hr := r.typed s' e rest u hne (by simpa using h)
          have hne' : Typed.Stmt.maps (Sg s'.pairs) (r.lets ++ rest) ≠ [] :=
            stmts_maps_ne _ (by simp [hne])
          obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne'
          simp only [List.cons_append, Typed.Stmt.maps]
          rw [hx]
          refine ⟨Sg s'.pairs t, scS s'.pairs q.bs, ?_, q.typed s' (e3.trans e), ?_⟩
          · show (scS s'.pairs (D ++ (P ++ (n, t) :: r.params) ++ sc)).lookup n = some (Sg s'.pairs t)
            rw [lookup_scS]
            have : n ∉ (D ++ P).map (·.1) := fun hm => hn (hnames n (by
              simp only [List.map_append, List.mem_append] at hm ⊢; exact hm.symm))
            have e' : D ++ (P ++ (n, t) :: r.params) ++ sc = (D ++ P) ++ (n, t) :: (r.params ++ sc) := by simp
            rw [e', lookup_mid _ _ this]; rfl
          · rw [← hx]; simpa using hr⟩⟩

end Tazuna.Ir.Infer

namespace Tazuna.Ir.Infer

open Surface (SurfaceTy At)
open Elab (E Failure Placed Sig)
open Unify (ITy Head Subst Ext)
open Typed (Sc surfOf? surfOfs?)

variable {k : Nat}

structure BlockRes (cx : Cx k) (sc : Scope) (s : St) where
  ss : List (Typed.Stmt (Elab.Ref k) ITy)
  t : ITy
  ne : ss ≠ []
  typed : Holds s.sub fun σ => Typed.StmtsTy cx.T (refTy cx) (scS σ sc) (Typed.Stmt.maps (Sg σ) ss) (Sg σ t)

structure ExprsRes (cx : Cx k) (sc : Scope) (s : St) where
  xs : List (TE k)
  ts : List ITy
  typed : Holds s.sub fun σ => Typed.HasTys cx.T (refTy cx) (scS σ sc) (Typed.Expr.maps (Sg σ) xs) (ts.map (Sg σ))

structure ClausesRes (cx : Cx k) (sc : Scope) (subjects : List ITy) (res : ITy) (s : St) where
  cs : List (Typed.Clause (Elab.Ref k) ITy)
  typed : Holds s.sub fun σ =>
    Typed.ClausesTy cx.T (refTy cx) (scS σ sc) (subjects.map (Sg σ)) (Sg σ res) (Typed.Clause.maps (Sg σ) cs)

/-- A clause's alternatives, each a pattern per subject; the body sees what the first binds. -/
structure AltsRes (cx : Cx k) (subjects : List ITy) (s : St) where
  alts : List (List Typed.Pat)
  bound : Scope
  typed : Holds s.sub fun σ => Typed.AltsTy cx.T (subjects.map (Sg σ)) alts (scS σ bound)

theorem altsTy_all {T : List TypeDecl} {ts : List SurfaceTy} : {alts : List (List Typed.Pat)} → {Δ : Sc} →
    Typed.AltsTy T ts alts Δ → ∀ alt ∈ alts, ∃ Δ', Typed.PatsTy T ts alt Δ'
  | [], _, _, _, h => nomatch h
  | _ :: _, Δ, h, alt, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨Δ, h.1⟩
    · exact h.2 alt ha

def inferAlts (cx : Cx k) (pos : At) (subjects : List ITy) (s : St) :
    List (List Surface.Pat) → IM s (AltsRes cx subjects)
  | [] => pure ⟨s, Unify.Ext.refl _, ⟨[], [], Holds.all _ fun _ => rfl⟩⟩
  | alt :: alts => do
    if alt.length == subjects.length then
      let ⟨s1, e1, r⟩ ← inferPats cx pos s subjects alt
      let ⟨s2, e2, rs⟩ ← inferAlts cx pos subjects s1 alts
      have hrest : Holds s2.sub fun σ => ∀ alt' ∈ rs.alts, ∃ Δ', Typed.PatsTy cx.T (subjects.map (Sg σ)) alt' Δ' :=
        fun s' e => altsTy_all (rs.typed s' e)
      pure ⟨s2, e1.trans e2, ⟨r.ps :: rs.alts, r.bs, fun s' e => ⟨r.typed s' (e2.trans e), hrest s' e⟩⟩⟩
    else fail pos "a clause alternative has a pattern per subject"

/-- Variables of distinct names, read where they are bound after `pre`, which binds none of them, have the types they
are bound at. -/
theorem hasTys_vars {cx : Cx k} {σ : List (Nat × ITy)} (pos : At) (sc : Sc) : (pre : Sc) → (names : List String) →
    (tys : List SurfaceTy) → (j : Nat) → names.Nodup → names.length = tys.length →
    (∀ n ∈ names, n ∉ pre.map Prod.fst) →
    Typed.HasTys cx.T (refTy cx) (pre ++ names.zip tys ++ sc) (Typed.Expr.maps (Sg σ)
      ((names.zipIdx j).map fun p => (.mk ⟨pos.line, pos.col + p.2⟩ (.var p.1) : TE k))) tys
  | _, [], [], _, _, _, _ => trivial
  | pre, n :: names, t :: tys, j, hn, hl, hpre => by
    simp only [List.zipIdx_cons, List.map_cons, Typed.Expr.maps]
    refine ⟨?_, ?_⟩
    · show (pre ++ (n :: names).zip (t :: tys) ++ sc).lookup n = some t
      rw [List.zip_cons_cons, List.append_assoc, List.cons_append]
      exact lookup_mid pre _ (hpre n List.mem_cons_self)
    · have := hasTys_vars (cx := cx) (σ := σ) pos sc (pre ++ [(n, t)]) names tys (j + 1) (List.nodup_cons.1 hn).2
        (by simpa using hl) (fun m hm => by
          simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton, not_or]
          exact ⟨hpre m (List.mem_cons_of_mem _ hm), fun h => (List.nodup_cons.1 hn).1 (h ▸ hm)⟩)
      simpa [List.zip_cons_cons] using this
  | _, [], _ :: _, _, _, hl, _ | _, _ :: _, [], _, _, hl, _ => by simp at hl

/-- Fields set or kept, each set one at its field's type. -/
theorem optsTy_ofFn {cx : Cx k} {σ : List (Nat × ITy)} {sc : Sc} : {n : Nat} → (F : Fin n → Option (TE k)) →
    (G : Fin n → SurfaceTy) → (∀ i x, F i = some x → Typed.HasTy cx.T (refTy cx) sc (x.map (Sg σ)) (G i)) →
    Typed.OptsTy cx.T (refTy cx) sc (Typed.Expr.mapOpts (Sg σ) (List.ofFn F)) (List.ofFn G)
  | 0, _, _, _ => by simp [Typed.Expr.mapOpts, Typed.OptsTy]
  | _ + 1, F, G, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    have ih := optsTy_ofFn (cx := cx) (σ := σ) (sc := sc) (fun i => F i.succ) (fun i => G i.succ)
      fun i x hx => h i.succ x hx
    cases hF : F 0 with
    | none => simpa [Typed.Expr.mapOpts, Typed.OptsTy] using ih
    | some x => exact ⟨h 0 x hF, ih⟩

/-- The arguments every pass checked, each typed at its parameter's type; a parameter no slot fills fails. -/
def collectArgs {cx : Cx k} {sc : Scope} {parent : Parent} {P : Type} {s : St} (pos : At) :
    (items : List (Pos cx sc parent P s)) → Except Failure {args : List (TE k) // Holds s.sub fun σ =>
      Typed.HasTys cx.T (refTy cx) (scS σ sc) (Typed.Expr.maps (Sg σ) args) (items.map fun it => Sg σ it.want)}
  | [] => pure ⟨[], fun _ _ => trivial⟩
  | it :: items => match it.arg with
    | some a => do
      let ⟨as, h⟩ ← collectArgs pos items
      pure ⟨a.1 :: as, fun s' e => ⟨a.2 s' e, h s' e⟩⟩
    | none => fail pos "an argument is missing"

theorem typing_at {cx : Cx k} {σ : List (Nat × ITy)} {sc : Scope} {x : TE k} {a : ITy} {u : SurfaceTy}
    (h : Typing cx σ sc x a) (e : Sg σ a = u) :
    Typed.HasTy cx.T (refTy cx) (scS σ sc) (x.map (Sg σ)) u := by
  simp only [Typing] at h; rw [← e]; exact h

theorem map_pairs_snd (f : ITy → SurfaceTy) : (l : List (String × ITy)) →
    (l.map fun (n, t) => (n, f t)).map (·.2) = l.map fun p => f p.2
  | [] => rfl
  | (_, _) :: l => by simp [map_pairs_snd f l]

theorem fst_zipIdx {α : Type} : (l : List α) → (n : Nat) → (l.zipIdx n).map Prod.fst = l
  | [], _ => rfl
  | a :: l, n => by simp [List.zipIdx_cons, fst_zipIdx l (n + 1)]

theorem typing_of_eq {cx : Cx k} {σ : List (Nat × ITy)} {sc : Scope} {x : TE k} {a b : ITy}
    (h : Typing cx σ sc x a) (e : Sg σ a = Sg σ b) : Typing cx σ sc x b := by
  simp only [Typing] at h ⊢; rw [← e]; exact h

/-- A field a record update sets: its label, the first field of that label, and the value at that field's type. -/
abbrev Given (cx : Cx k) (sc : Scope) (fieldTys : List (Option String × ITy)) (s : St) :=
  String × (j : Fin fieldTys.length) × Arg cx sc s (fieldTys.get j).2

def Given.lift {cx : Cx k} {sc : Scope} {fieldTys : List (Option String × ITy)} {a b : St} (h : Ext a.sub b.sub)
    (x : Given cx sc fieldTys a) : Given cx sc fieldTys b :=
  ⟨x.1, x.2.1, x.2.2.lift h⟩

mutual
def inferExpr (cx : Cx k) (sc : Scope) (hint : Option ITy) (s : St) : Surface.Expr → IM s (ExprRes cx sc)
  | .mk pos node => match node with
    | .int text => pure ⟨s, Unify.Ext.refl _, ⟨.mk pos (.int text), intT, fun _ _ => by
        show Sg _ intT = _; simp [intT]⟩⟩
    | .str text => pure ⟨s, Unify.Ext.refl _, ⟨.mk pos (.str text), strT, fun _ _ => by
        show Sg _ strT = _; simp [strT]⟩⟩
    | .var n => do
      let ⟨t, ht⟩ ← lookupScope sc pos n
      pure ⟨s, Unify.Ext.refl _, ⟨.mk pos (.var n), t, fun s' _ => by
        show (scS s'.pairs sc).lookup n = some (Sg s'.pairs t)
        rw [lookup_scS, ht]; rfl⟩⟩
    | .ref n => do
      let ⟨s1, e1, g⟩ ← globalValue cx sc pos n s
      pure ⟨s1, e1, g.res⟩
    | .ctor type variant [] => do
      let ⟨s1, e1, r⟩ ← variantType cx pos type variant s
      if hf : r.fields = [] then
        pure ⟨s1, e1, ⟨.mk pos (.ctor type variant r.ty []), r.ty, fun s' _ =>
          ⟨rfl, _, _, r.variantOf s'.pairs, by simp [hf, Typed.Expr.maps, Typed.HasTys]⟩⟩⟩
      else
      let names := r.fields.mapIdx fun k _ => s!"${k}"
      let args : List (TE k) := names.zipIdx.map fun p => .mk ⟨pos.line, pos.col + p.2⟩ (.var p.1)
      have hlen : names.length = r.fields.length := by simp [names]
      have hsnd : (names.zip (r.fields.map (·.2))).map (·.2) = r.fields.map (·.2) := List.map_snd_zip (by simp [hlen])
      have hfst : (names.zip (r.fields.map (·.2))).map (·.1) = names := List.map_fst_zip (by simp [hlen])
      have hnodup : names.Nodup := by
        refine List.pairwise_iff_getElem.2 fun i j _ _ hij h => ?_
        simp only [names, List.getElem_mapIdx] at h
        have := Nat.repr_injective (show toString i = toString j by simpa using h)
        omega
      pure ⟨s1, e1, ⟨.mk pos (.lam (names.zip (r.fields.map (·.2))) (.mk pos (.ctor type variant r.ty args))),
        fnT (r.fields.map (·.2)) r.ty, fun s' _ => ⟨Sg s'.pairs r.ty, by
          rw [Sg_fnT]
          congr 1
          have := congrArg (List.map (Sg s'.pairs)) hsnd
          rw [map_pairs_snd, ← this, List.map_map]; rfl, rfl,
          r.targs.map (Sg s'.pairs), r.fields.map fun f => Sg s'.pairs f.2, r.variantOf s'.pairs, by
            have := hasTys_vars (cx := cx) (σ := s'.pairs) pos (scS s'.pairs sc) [] names
              (r.fields.map fun f => Sg s'.pairs f.2) 0 hnodup (by simp [hlen]) (fun _ _ h => by cases h)
            have hps : (names.zip (r.fields.map (·.2))).map (fun (n, t) => (n, Sg s'.pairs t)) =
                names.zip (r.fields.map fun f => Sg s'.pairs f.2) := by
              rw [List.zip_map_right, List.zip_map_right, List.map_map]; rfl
            rw [List.nil_append, ← hps] at this
            exact this⟩⟩⟩
    | .ctor type variant (a :: as) =>
      inferApply cx sc pos (.inl (.ctor type variant (a :: as))) s (.ctor type variant pos)
        (argSlots (a :: as) (by simp; omega)) none false
    | .field record label => do
      let ⟨s1, e1, rr⟩ ← inferExpr cx sc none s record
      match hp : rr.t.apply s1.sub.pairs with
      | .app (.con n) targs =>
        match tableDecl cx n with
        | none => fail pos s!"field {label} of {n}"
        | some ⟨d, hdok, hfind⟩ =>
          match hacc : d.accessor label with
          | none =>
            if d.variants.any (·.fields.any (·.label == some label)) then
              refuse .variantField pos s!"{label} is not a field every variant of {d.name} has at the same place; \
                match the variant with case"
            else fail pos s!"{d.name} has no field labelled {label}"
          | some (kk, ft) =>
            if hl : targs.length = d.params.length then
              have ok : ft.within cx.T.length = true ∧ ft.paramsBelow targs.length = true := by
                obtain ⟨v, hv, f, hf, rfl⟩ := TypeDecl.accessor_mem hacc
                exact ⟨(hdok v hv f hf).1, hl ▸ (hdok v hv f hf).2.1⟩
              pure ⟨s1, e1, ⟨.mk pos (.field rr.x label), ofTy cx.T targs ft ok.1 ok.2, fun s' e =>
                ⟨n, targs.map (Sg s'.pairs), d, kk, ft, by
                  have h2 := holds_prune s1.sub rr.t s' e
                  rw [hp, show ITy.app (.con n) targs = con n targs from rfl, Sg_con] at h2
                  exact typing_at (rr.typed s' e) h2.symm, hfind, hacc, by simp [hl],
                  surfOf_ofTy cx.T targs s'.pairs ft ok.1 ok.2⟩⟩⟩
            else fail pos s!"field {label} of {shown s1 rr.t}: type {d.name} takes {d.params.length} arguments, given \
              {targs.length}"
      | _ => fail pos s!"field {label} of {shown s1 rr.t}"
    | .index tuple kk => do
      let ⟨s1, e1, rr⟩ ← inferExpr cx sc none s tuple
      match hp : rr.t.apply s1.sub.pairs with
      | .app .tuple ts =>
        match ht : ts[kk]? with
        | some t =>
          pure ⟨s1, e1, ⟨.mk pos (.index rr.x kk), t, fun s' e => ⟨ts.map (Sg s'.pairs), by
            have h2 := holds_prune s1.sub rr.t s' e
            rw [hp, Sg_tuple] at h2
            exact typing_at (rr.typed s' e) h2.symm, by simp [ht]⟩⟩⟩
        | none => fail pos s!"index {kk} of a tuple of {ts.length}"
      | _ => fail pos s!"index {kk} of {shown s1 rr.t}"
    | .update type variant record fields => do
      let ⟨s1, e1, r⟩ ← variantType cx pos type variant s
      if hone : r.decl.variants.length = 1 then
        let ⟨s2, e2, rr⟩ ← inferExpr cx sc (some r.ty) s1 record
        let ⟨s3, e3, ⟨hu⟩⟩ ← unifyAt record.pos r.ty rr.t s2
        let ⟨s4, e4, given⟩ ← inferUpdate cx sc pos variant r.fields s3 fields
        if let some l := Elab.nodup (given.map (·.1)) then fail pos s!"record update sets {l} twice"
        let fs := List.ofFn fun i : Fin r.fields.length => (given.find? (·.2.1 == i)).map (·.2.2.1)
        have hopts : Holds s4.sub fun σ => Typed.OptsTy cx.T (refTy cx) (scS σ sc) (Typed.Expr.mapOpts (Sg σ) fs)
            (r.fields.map fun f => Sg σ f.2) := fun s' e => by
          have hof : r.fields.map (fun f => Sg s'.pairs f.2) = List.ofFn fun i : Fin r.fields.length =>
              Sg s'.pairs (r.fields.get i).2 := by
            exact List.ext_getElem (by simp) fun i _ _ => by simp
          show Typed.OptsTy cx.T (refTy cx) (scS s'.pairs sc) (Typed.Expr.mapOpts (Sg s'.pairs) fs)
            (r.fields.map fun f => Sg s'.pairs f.2)
          rw [hof]
          refine optsTy_ofFn _ _ fun i x hx => ?_
          obtain ⟨⟨l, j, a, ha⟩, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
          have hi : j = i := by simpa using List.find?_some hy
          subst hi
          simpa using ha s' e
        pure ⟨s4, e1.trans (e2.trans (e3.trans e4)), ⟨.mk pos (.update type variant rr.x fs), r.ty, fun s' e =>
            ⟨⟨r.targs.map (Sg s'.pairs), r.fields.map fun f => Sg s'.pairs f.2, r.recordOf hone s'.pairs, hopts s' e⟩,
              typing_of_eq (rr.typed s' (e3.trans (e4.trans e))) (hu s' (e4.trans e)).symm⟩⟩⟩
      else fail pos s!"record update on {type}, which has several variants"
    | .call f args => do
      let ⟨s1, e1, c⟩ ← inferCallee cx sc s f
      let ⟨s2, e2, r⟩ ← inferApply cx sc pos (.inl (.call f args)) s1 c (argSlots args (by simp; omega)) none false
      pure ⟨s2, e1.trans e2, r⟩
    | .capture label f before after => do
      let h := fresh s
      let sc' := ("$", h.val) :: sc
      let ⟨s1, e1, c⟩ ← (match f with
        | .mk fpos (.ctor type variant []) => pure ⟨h.st, Unify.Ext.refl _, Callee.ctor type variant fpos⟩
        | f => inferCallee cx sc' h.st f : IM h.st (Callee cx sc'))
      let hp := holePos pos before
      let parent : Parent := .inl (.capture label f before after)
      let slots := argSlots before (by simp [parent]; omega) ++
        [{ pos := hp, label, value := .shorthand hp "$" }] ++ argSlots after (by simp [parent]; omega)
      let ⟨s2, e2, call⟩ ← inferApply cx sc' pos parent s1 c slots none false
      pure ⟨s2, h.ext.trans (e1.trans e2), ⟨.mk pos (.lam [("$", h.val)] call.x), fnT [h.val] call.t,
        fun s' e => ⟨Sg s'.pairs call.t, by simp, call.typed s' e⟩⟩⟩
    | .pipe left right => do
      let ⟨s1, e1, lx⟩ ← inferExpr cx sc none s left
      let applyTo (s2 : St) (e12 : Ext s1.sub s2.sub) (x : ExprRes cx sc s2) : IM s2 (ExprRes cx sc) := do
        let g := fresh s2
        let ⟨s3, e3, ⟨hu⟩⟩ ← unifyAt pos (fnT [lx.t] g.val) x.t g.st
        pure ⟨s3, g.ext.trans e3, ⟨.mk pos (.call x.x [lx.x]), g.val, fun s' e =>
          ⟨[Sg s'.pairs lx.t], typing_at (x.typed s' (g.ext.trans (e3.trans e))) (by rw [← hu s' e, Sg_fnT]; rfl),
            lx.typed s' (e12.trans (g.ext.trans (e3.trans e))), trivial⟩⟩⟩
      match right with
      | .mk rpos (.call f args) => do
        let ⟨s2, e2, c⟩ ← inferCallee cx sc s1 f
        let inserted := match c with
          | .fn r .. => (match r.t.apply s2.sub.pairs with
            | .app .fn (_ :: ps) => ps.length == args.length + 1
            | _ => false)
          | .ctor .. => true
        let slots := argSlots args (by simp; omega)
        if inserted then
          let ⟨s3, e3, r⟩ ← inferApply cx sc rpos (.inl (.call f args)) s2 c slots (some (lx.lift e2)) false
          pure ⟨s3, e1.trans (e2.trans e3), r⟩
        else
          let ⟨s3, e3, call⟩ ← inferApply cx sc rpos (.inl (.call f args)) s2 c slots none false
          let ⟨s4, e4, r⟩ ← applyTo s3 (e2.trans e3) call
          pure ⟨s4, e1.trans (e2.trans (e3.trans e4)), r⟩
      | right => do
        let ⟨s2, e2, rx⟩ ← inferExpr cx sc none s1 right
        let ⟨s3, e3, r⟩ ← applyTo s2 e2 rx
        pure ⟨s3, e1.trans (e2.trans e3), r⟩
    | .lam params ret body => do
      let hinted : List (Option ITy) := match hint with
        | some h => (match h.apply s.sub.pairs with
          | .app .fn (_ :: ps) => if ps.length == params.length then ps.map some else params.map fun _ => none
          | _ => params.map fun _ => none)
        | none => params.map fun _ => none
      let ⟨s1, e1, ps⟩ ← lamParams cx pos s (params.zip hinted)
      let ⟨s2, e2, rb⟩ ← inferExpr cx (ps ++ sc) none s1 body
      let ⟨s3, e3, _⟩ ← (match ret with
        | some a => do
          let ⟨_⟩ ← checkWritten cx.T true pos a
          let o := annotation cx.rigid a s2
          let ⟨s3, e3, _⟩ ← unifyAt pos o.val rb.t o.st
          pure ⟨s3, o.ext.trans e3, ()⟩
        | none => pure ⟨s2, Unify.Ext.refl _, ()⟩ : IM s2 fun _ => Unit)
      pure ⟨s3, e1.trans (e2.trans e3), ⟨.mk pos (.lam ps rb.x), fnT (ps.map (·.2)) rb.t, fun s' e =>
        ⟨Sg s'.pairs rb.t, by rw [Sg_fnT, map_pairs_snd, List.map_map]; rfl, by
          have := rb.typed s' (e3.trans e)
          simp only [Typing, scS_append] at this
          exact this⟩⟩⟩
    | .block stmts => do
      let ⟨s1, e1, rb⟩ ← inferBlock cx sc pos s stmts
      pure ⟨s1, e1, ⟨.mk pos (.block rb.ss), rb.t, rb.typed⟩⟩
    | .case subjects clauses => do
      let ⟨s1, e1, subs⟩ ← inferExprs cx sc s subjects
      let g := fresh s1
      let ⟨s2, e2, cs⟩ ← inferClauses cx sc pos subs.ts g.val g.st clauses
      pure ⟨s2, e1.trans (g.ext.trans e2), ⟨.mk pos (.case subs.xs g.val cs.cs), g.val,
        fun s' e => ⟨rfl, subs.ts.map (Sg s'.pairs), subs.typed s' (g.ext.trans (e2.trans e)), cs.typed s' e⟩⟩⟩
    | .list items => do
      let g := fresh s
      let ⟨s1, e1, ⟨es, hes⟩⟩ ← checkItems cx sc g.val g.st items
      pure ⟨s1, g.ext.trans e1, ⟨.mk pos (.list g.val es), con "List" [g.val],
        fun s' e => ⟨by simp, hes s' e⟩⟩⟩
    | .tuple items => do
      let ⟨s1, e1, xs⟩ ← inferExprs cx sc s items
      pure ⟨s1, e1, ⟨.mk pos (.tuple xs.xs), .app .tuple xs.ts, fun s' e =>
        ⟨xs.ts.map (Sg s'.pairs), by simp, xs.typed s' e⟩⟩⟩
    | .bin op l r => do
      let both (operand result : ITy) (hb : ∀ σ, Typed.BinTy op (Sg σ operand) (Sg σ result)) :
          IM s (ExprRes cx sc) := do
        let ⟨s1, e1, lx⟩ ← inferExpr cx sc (some operand) s l
        let ⟨s2, e2, ⟨hl⟩⟩ ← unifyAt l.pos operand lx.t s1
        let ⟨s3, e3, rx⟩ ← inferExpr cx sc (some operand) s2 r
        let ⟨s4, e4, ⟨hr⟩⟩ ← unifyAt r.pos operand rx.t s3
        pure ⟨s4, e1.trans (e2.trans (e3.trans e4)), ⟨.mk pos (.bin op lx.x rx.x), result,
          fun s' e => ⟨_, typing_at (lx.typed s' (e2.trans (e3.trans (e4.trans e)))) (hl s' (e3.trans (e4.trans e))).symm,
            typing_at (rx.typed s' (e4.trans e)) (hr s' e).symm, hb _⟩⟩⟩
      match hop : op with
      | .and | .or => both boolT boolT fun _ => by rw [hop]; simp [Typed.BinTy, boolT]
      | .lt | .le | .gt | .ge => both intT boolT fun _ => by rw [hop]; simp [Typed.BinTy, intT, boolT]
      | .add | .sub | .mul | .div | .mod => both intT intT fun _ => by rw [hop]; simp [Typed.BinTy, intT]
      | .concat => both strT strT fun _ => by rw [hop]; simp [Typed.BinTy, strT]
      | .eq | .ne => do
        let ⟨s1, e1, lx⟩ ← inferExpr cx sc none s l
        let ⟨s2, e2, rx⟩ ← inferExpr cx sc (some lx.t) s1 r
        let ⟨s3, e3, ⟨hu⟩⟩ ← unifyAt r.pos lx.t rx.t s2
        pure ⟨s3, e1.trans (e2.trans e3), ⟨.mk pos (.bin op lx.x rx.x), boolT,
          fun s' e => ⟨_, lx.typed s' (e2.trans (e3.trans e)), typing_at (rx.typed s' (e3.trans e)) (hu s' e).symm, by
            rw [hop]; simp [Typed.BinTy, boolT]⟩⟩⟩
    | .un op e => do
      let unary (operand : ITy) (hu : ∀ σ, Typed.UnTy op (Sg σ operand)) : IM s (ExprRes cx sc) := do
        let ⟨s1, e1, x⟩ ← inferExpr cx sc (some operand) s e
        let ⟨s2, e2, ⟨hx⟩⟩ ← unifyAt e.pos operand x.t s1
        pure ⟨s2, e1.trans e2, ⟨.mk pos (.un op x.x), operand, fun s' e' =>
          ⟨typing_at (x.typed s' (e2.trans e')) (hx s' e').symm, hu _⟩⟩⟩
      match hop : op with
      | .not => unary boolT fun _ => by rw [hop]; simp [Typed.UnTy, boolT]
      | .neg => unary intT fun _ => by rw [hop]; simp [Typed.UnTy, intT]
termination_by e => (sizeOf e, 3, 0)
decreasing_by all_goals (apply Prod.Lex.left; have := sizeOf_at_pos pos; simp_all; try omega)

def inferCallee (cx : Cx k) (sc : Scope) (s : St) (f : Surface.Expr) : IM s (Callee cx sc) :=
  match f with
  | .mk pos (.ref n) => do
    let ⟨s1, e1, g⟩ ← globalValue cx sc pos n s
    pure ⟨s1, e1, .fn g.res n g.labels g.arity⟩
  | f => do
    let ⟨s1, e1, r⟩ ← inferExpr cx sc none s f
    pure ⟨s1, e1, .fn r "the function" none (fun _ h => nomatch h)⟩
termination_by (sizeOf f, 4, 0)
decreasing_by all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)

/-- A call or constructor of `c` with these slots, each placed at its parameter and checked against it in Gleam's three
passes. -/
def inferApply (cx : Cx k) (sc : Scope) (pos : At) (parent : Parent) (s : St) (c : Callee cx sc s)
    (slots : List (Placed (Slot parent (ExprRes cx sc s)))) (piped : Option (ExprRes cx sc s)) (through : Bool) :
    IM s (ExprRes cx sc) := do
  let first : List (Slot parent (ExprRes cx sc s)) := match piped with
    | some x => [.piped x]
    | none => []
  let ⟨s1, e1, hd⟩ ← callHead cx sc pos s c (first.length + slots.length) (piped.isSome || through)
  let (callbacks, written) := slots.partition fun sl => sl.value.pass == .callback
  let ⟨placed, hpl⟩ ← Elab.place pos hd.what hd.labels first written (callbacks.map (·.value)) false
  let items : List (Pos cx sc parent (ExprRes cx sc s) s1) := (placed.zip hd.ps).map fun (sl, want) => ⟨sl, want, none⟩
  have hitems : items.map (·.want) = hd.ps := by
    simp only [items, List.map_map]
    exact List.map_snd_zip (by rw [hpl, hd.len]; exact Nat.le_refl _)
  let ⟨s2, e2, ⟨i2, h2⟩⟩ ← checkPass cx sc pos parent s .plain s1 e1 items
  let ⟨s3, e3, ⟨i3, h3⟩⟩ ← checkPass cx sc pos parent s .lambda s2 (e1.trans e2) i2
  let ⟨s4, e4, ⟨i4, h4⟩⟩ ← checkPass cx sc pos parent s .callback s3 (e1.trans (e2.trans e3)) i3
  let ⟨args, hargs⟩ ← collectArgs pos i4
  have hwant : ∀ σ, i4.map (fun it => Sg σ it.want) = hd.ps.map (Sg σ) := fun σ => by
    rw [← hitems, ← h2, ← h3, ← h4, List.map_map]; rfl
  pure ⟨s4, e1.trans (e2.trans (e3.trans e4)), ⟨hd.build args, hd.r,
    fun s' e => hd.typed s' (e2.trans (e3.trans (e4.trans e))) _ (hwant s'.pairs ▸ hargs s' e)⟩⟩
termination_by (sizeOf parent, 3, 0)
decreasing_by all_goals (apply Prod.Lex.right; apply Prod.Lex.left; omega)

/-- One of the three passes over a call's parameters: each slot of this pass checked against its parameter's type. -/
def checkPass (cx : Cx k) (sc : Scope) (pos : At) (parent : Parent) (s0 : St) (pass : Pass) (s : St)
    (e0 : Ext s0.sub s.sub) : (items : List (Pos cx sc parent (ExprRes cx sc s0) s)) →
    IM s fun s' => {ys : List (Pos cx sc parent (ExprRes cx sc s0) s') // ys.map (·.want) = items.map (·.want)}
  | [] => pure ⟨s, Unify.Ext.refl _, ⟨[], rfl⟩⟩
  | it :: items => do
    let ⟨s1, e1, ⟨new, hnew⟩⟩ ← (match it.slot with
      | some sl => if sl.pass == pass then do
          let ⟨s1, e1, a⟩ ← checkSlot cx sc pos parent s0 s e0 sl it.want
          pure ⟨s1, e1, ⟨⟨it.slot, it.want, some a⟩, rfl⟩⟩
        else pure ⟨s, Unify.Ext.refl _, ⟨it, rfl⟩⟩
      | none => fail pos "an argument is missing" :
        IM s fun s' => {p : Pos cx sc parent (ExprRes cx sc s0) s' // p.want = it.want})
    let ⟨s2, e2, ⟨ys, hys⟩⟩ ← checkPass cx sc pos parent s0 pass s1 (e0.trans e1) (items.map (Pos.lift e1))
    pure ⟨s2, e1.trans e2, ⟨new.lift e2 :: ys, by
      simp only [List.map_cons, List.map_map] at hys ⊢
      rw [hys, ← hnew]; rfl⟩⟩
termination_by items => (sizeOf parent, 2, items.length)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; simp)

def checkSlot (cx : Cx k) (sc : Scope) (pos : At) (parent : Parent) (s0 : St) (s : St) (e0 : Ext s0.sub s.sub) :
    Slot parent (ExprRes cx sc s0) → (want : ITy) → IM s fun s' => Arg cx sc s' want
  | .written e _, want => do
    let ⟨s1, e1, r⟩ ← inferExpr cx sc (some want) s e
    let ⟨s2, e2, ⟨hu⟩⟩ ← unifyAt e.pos want r.t s1
    pure ⟨s2, e1.trans e2, ⟨r.x, fun s' e => typing_of_eq (r.typed s' (e2.trans e)) (hu s' e).symm⟩⟩
  | .shorthand p l, want => do
    let ⟨t, ht⟩ ← lookupScope sc p l
    let ⟨s1, e1, ⟨hu⟩⟩ ← unifyAt p want t s
    pure ⟨s1, e1, ⟨.mk p (.var l), fun s' e => by
      show (scS s'.pairs sc).lookup l = some (Sg s'.pairs want)
      rw [lookup_scS, ht, hu s' e]; rfl⟩⟩
  | .piped x, want => do
    let ⟨s1, e1, ⟨hu⟩⟩ ← unifyAt pos want x.t s
    pure ⟨s1, e1, ⟨x.x, fun s' e => typing_of_eq (x.typed s' (e0.trans (e1.trans e))) (hu s' e).symm⟩⟩
  | .callback p pats rest _, want => useCallback cx sc p pats rest want s
termination_by _ => (sizeOf parent, 1, 0)
decreasing_by all_goals (apply Prod.Lex.left; assumption)

/-- `use p <- f(..)` and the statements after it: the callback, a lambda whose body is those statements. -/
def useCallback (cx : Cx k) (sc : Scope) (pos : At) (pats : List (Surface.Pat × Option SurfaceTy))
    (rest : List Surface.Stmt) (want : ITy) (s : St) : IM s fun s' => Arg cx sc s' want := do
  let ⟨s1, e1, ⟨ps, r, ⟨hw⟩⟩⟩ ← (match hp : want.apply s.sub.pairs with
    | .app .fn (r :: ps) => pure ⟨s, Unify.Ext.refl _, ⟨ps, r, ⟨fun s' e => by
        have h2 := holds_prune s.sub want s' e
        rw [hp, show ITy.app .fn (r :: ps) = fnT ps r from rfl] at h2
        exact h2.symm⟩⟩⟩
    | _ => do
      let f := freshMany pats.length s
      let g := fresh f.st
      let ⟨s3, e3, ⟨hu⟩⟩ ← unifyAt pos (fnT f.val.1 g.val) want g.st
      pure ⟨s3, f.ext.trans (g.ext.trans e3), ⟨f.val.1, g.val, ⟨fun s' e => (hu s' e).symm⟩⟩⟩ :
    IM s fun s' => (ps : List ITy) × (r : ITy) × PLift (Holds s'.sub fun σ => Sg σ want = Sg σ (fnT ps r)))
  if hl : ps.length = pats.length then
    let items := (pats.zip ps).zipIdx
    let ⟨s2, e2, u⟩ ← useParams cx sc pos s1 [] [] [] (by simp) items
    let ⟨s3, e3, rb⟩ ← inferBlock cx (u.binds ++ [] ++ ([] ++ u.params) ++ sc) pos s2 rest
    let ⟨s4, e4, ⟨hr⟩⟩ ← unifyAt pos r rb.t s3
    have htypes : u.params.map (·.2) = ps := by
      rw [u.types]
      have h1 : items.map (·.1.2) = ((pats.zip ps).zipIdx.map Prod.fst).map Prod.snd := by
        rw [List.map_map]; rfl
      rw [h1, fst_zipIdx, List.map_snd_zip (by omega)]
    pure ⟨s4, e1.trans (e2.trans (e3.trans e4)), ⟨.mk pos (.lam u.params (.mk pos (.block (u.lets ++ rb.ss)))),
      fun s' e => ⟨Sg s'.pairs r, by
        rw [hw s' (e2.trans (e3.trans (e4.trans e))), Sg_fnT, ← htypes]; simp [List.map_map, Function.comp_def],
        by
          have hb := rb.typed s' (e4.trans e)
          have := u.typed s' (e3.trans (e4.trans e)) rb.ss (Sg s'.pairs rb.t) rb.ne (by simpa using hb)
          have hrt := hr s' e
          rw [← hrt] at this
          simp only [scS_append, List.nil_append] at this
          exact this⟩⟩⟩
  else fail pos s!"use binds {pats.length} values; the callback takes {ps.length}"
termination_by (sizeOf rest + 3, 0, 0)
decreasing_by all_goals (apply Prod.Lex.left; omega)

def inferBlock (cx : Cx k) (sc : Scope) (pos : At) (s : St) : List Surface.Stmt → IM s (BlockRes cx sc)
  | [] => fail pos "empty block"
  | [.expr e] => do
    let ⟨s1, e1, r⟩ ← inferExpr cx sc none s e
    pure ⟨s1, e1, ⟨[.expr r.x], r.t, by simp, r.typed⟩⟩
  | .expr e :: rest => do
    let ⟨s1, e1, r⟩ ← inferExpr cx sc none s e
    let ⟨s2, e2, rb⟩ ← inferBlock cx (("", r.t) :: sc) pos s1 rest
    pure ⟨s2, e1.trans e2, ⟨.expr r.x :: rb.ss, rb.t, by simp, fun s' e => by
      obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil (stmts_maps_ne (Sg s'.pairs) rb.ne)
      have hb := rb.typed s' e
      dsimp only at hb
      simp only [Typed.Stmt.maps]
      rw [hy] at hb ⊢
      exact ⟨Sg s'.pairs r.t, r.typed s' (e2.trans e), by simpa using hb⟩⟩⟩
  | .let_ p pat ann value :: rest => do
    let ⟨s1, e1, r⟩ ← (match ann with
      | some a => do
        let ⟨_⟩ ← checkWritten cx.T true p a
        let o := annotation cx.rigid a s
        let ⟨s2, e2, r⟩ ← inferExpr cx sc (some o.val) o.st value
        let ⟨s3, e3, _⟩ ← unifyAt value.pos o.val r.t s2
        pure ⟨s3, o.ext.trans (e2.trans e3), r.lift e3⟩
      | none => inferExpr cx sc none s value : IM s (ExprRes cx sc))
    let ⟨s2, e2, q⟩ ← inferPat cx r.t s1 pat
    if hr : rest.isEmpty then
      pure ⟨s2, e1.trans e2, ⟨[.let_ p q.p r.x], r.t, by simp, fun s' e =>
        ⟨scS s'.pairs q.bs, r.typed s' (e2.trans e), q.typed s' e⟩⟩⟩
    else
    let ⟨s3, e3, rb⟩ ← inferBlock cx (q.bs ++ sc) pos s2 rest
    pure ⟨s3, e1.trans (e2.trans e3), ⟨.let_ p q.p r.x :: rb.ss, rb.t, by simp,
      fun s' e => by
        obtain ⟨y, ys, hy⟩ := List.exists_cons_of_ne_nil (stmts_maps_ne (Sg s'.pairs) rb.ne)
        have hb := rb.typed s' e
        dsimp only at hb
        simp only [Typed.Stmt.maps]
        rw [hy] at hb ⊢
        exact ⟨Sg s'.pairs r.t, scS s'.pairs q.bs, r.typed s' (e2.trans (e3.trans e)), q.typed s' (e3.trans e),
          by simpa using hb⟩⟩⟩
  | .use p pats (.mk cpos (.call f args)) :: rest => do
    let ⟨s1, e1, c⟩ ← inferCallee cx sc s f
    let parent : Parent := .inr (.use p pats (.mk cpos (.call f args)) :: rest)
    let cb : Placed (Slot parent (ExprRes cx sc s1)) := { pos := p, label := none, value := .callback p pats rest (by
      have := sizeOf_at_pos p; have := sizeOf_list_pos pats; simp [parent]; omega) }
    let ⟨s2, e2, r⟩ ← inferApply cx sc cpos parent s1 c (argSlots args (by simp [parent]; omega) ++ [cb]) none true
    pure ⟨s2, e1.trans e2, ⟨[.expr r.x], r.t, by simp, r.typed⟩⟩
  | .use p pats f :: rest => do
    let ⟨s1, e1, c⟩ ← inferCallee cx sc s f
    let parent : Parent := .inr (.use p pats f :: rest)
    let cb : Placed (Slot parent (ExprRes cx sc s1)) := { pos := p, label := none, value := .callback p pats rest (by
      have := sizeOf_at_pos p; have := sizeOf_list_pos pats; simp [parent]; omega) }
    let ⟨s2, e2, r⟩ ← inferApply cx sc p parent s1 c [cb] none true
    pure ⟨s2, e1.trans e2, ⟨[.expr r.x], r.t, by simp, r.typed⟩⟩
termination_by stmts => (sizeOf stmts + 2, 3, 0)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def inferUpdate (cx : Cx k) (sc : Scope) (pos : At) (variant : String) (fieldTys : List (Option String × ITy))
    (s : St) : List Surface.Arg → IM s fun s' => List (Given cx sc fieldTys s')
  | [] => pure ⟨s, Unify.Ext.refl _, []⟩
  | a :: as => do
    let ⟨s1, e1, x⟩ ← (match a with
      | .value (some l) v => do
        let some j := fieldTys.findFinIdx? (·.1 == some l) | fail pos s!"{variant} has no field labelled {l}"
        let ⟨s1, e1, r⟩ ← inferExpr cx sc (some (fieldTys.get j).2) s v
        let ⟨s2, e2, ⟨hu⟩⟩ ← unifyAt v.pos (fieldTys.get j).2 r.t s1
        pure ⟨s2, e1.trans e2, ⟨l, j, r.x, fun s' e => typing_of_eq (r.typed s' (e2.trans e)) (hu s' e).symm⟩⟩
      | .shorthand p l => do
        let some j := fieldTys.findFinIdx? (·.1 == some l) | fail pos s!"{variant} has no field labelled {l}"
        let ⟨t, ht⟩ ← lookupScope sc p l
        let ⟨s1, e1, ⟨hu⟩⟩ ← unifyAt p (fieldTys.get j).2 t s
        pure ⟨s1, e1, ⟨l, j, .mk p (.var l), fun s' e => by
          show (scS s'.pairs sc).lookup l = some (Sg s'.pairs (fieldTys.get j).2)
          rw [lookup_scS, ht, hu s' e]; rfl⟩⟩
      | .value none v => fail v.pos "a record update field needs a label" :
      IM s fun s' => Given cx sc fieldTys s')
    let ⟨s2, e2, rest⟩ ← inferUpdate cx sc pos variant fieldTys s1 as
    pure ⟨s2, e1.trans e2, x.lift e2 :: rest⟩
termination_by as => (sizeOf as, 3, 0)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def inferExprs (cx : Cx k) (sc : Scope) (s : St) : List Surface.Expr → IM s (ExprsRes cx sc)
  | [] => pure ⟨s, Unify.Ext.refl _, ⟨[], [], fun _ _ => trivial⟩⟩
  | e :: es => do
    let ⟨s1, e1, r⟩ ← inferExpr cx sc none s e
    let ⟨s2, e2, rs⟩ ← inferExprs cx sc s1 es
    pure ⟨s2, e1.trans e2, ⟨r.x :: rs.xs, r.t :: rs.ts, fun s' e =>
      ⟨r.typed s' (e2.trans e), rs.typed s' e⟩⟩⟩
termination_by es => (sizeOf es, 3, 0)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

/-- A list's items, each typed at the list's item type `t`. -/
def checkItems (cx : Cx k) (sc : Scope) (t : ITy) (s : St) : List Surface.Expr →
    IM s fun s' => {xs : List (TE k) //
      Holds s'.sub fun σ => Typed.EachTy cx.T (refTy cx) (scS σ sc) (Typed.Expr.maps (Sg σ) xs) (Sg σ t)}
  | [] => pure ⟨s, Unify.Ext.refl _, ⟨[], fun _ _ => trivial⟩⟩
  | e :: es => do
    let ⟨s1, e1, r⟩ ← inferExpr cx sc (some t) s e
    let ⟨s2, e2, ⟨hu⟩⟩ ← unifyAt e.pos t r.t s1
    let ⟨s3, e3, ⟨xs, hxs⟩⟩ ← checkItems cx sc t s2 es
    pure ⟨s3, e1.trans (e2.trans e3), ⟨r.x :: xs, fun s' e =>
      ⟨typing_at (r.typed s' (e2.trans (e3.trans e))) (hu s' (e3.trans e)).symm, hxs s' e⟩⟩⟩
termination_by es => (sizeOf es, 3, 0)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)

def inferClauses (cx : Cx k) (sc : Scope) (pos : At) (subjects : List ITy) (res : ITy) (s : St) :
    List Surface.Clause → IM s (ClausesRes cx sc subjects res)
  | [] => pure ⟨s, Unify.Ext.refl _, ⟨[], fun _ _ => trivial⟩⟩
  | .mk alts guard body :: rest => do
    let ⟨s1, e1, ar⟩ ← inferAlts cx pos subjects s alts
    let inner := ar.bound ++ sc
    match guard with
    | some g => do
      let ⟨s2, e2, gx⟩ ← inferExpr cx inner (some boolT) s1 g
      let ⟨s3, e3, ⟨hg⟩⟩ ← unifyAt g.pos boolT gx.t s2
      let ⟨s4, e4, bx⟩ ← inferExpr cx inner (some res) s3 body
      let ⟨s5, e5, ⟨hb⟩⟩ ← unifyAt body.pos res bx.t s4
      let ⟨s6, e6, rs⟩ ← inferClauses cx sc pos subjects res s5 rest
      pure ⟨s6, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))),
        ⟨.mk ar.alts (some gx.x) bx.x :: rs.cs, fun s' e =>
          ⟨scS s'.pairs ar.bound, ar.typed s' (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e))))),
            by
              have := typing_of_eq (gx.typed s' (e3.trans (e4.trans (e5.trans (e6.trans e)))))
                (hg s' (e4.trans (e5.trans (e6.trans e)))).symm
              simp only [Typing, scS_append, inner] at this
              simpa [boolT] using this,
            by
              have := typing_of_eq (bx.typed s' (e5.trans (e6.trans e))) (hb s' (e6.trans e)).symm
              simp only [Typing, scS_append, inner] at this
              exact this,
            rs.typed s' e⟩⟩⟩
    | none => do
      let ⟨s4, e4, bx⟩ ← inferExpr cx inner (some res) s1 body
      let ⟨s5, e5, ⟨hb⟩⟩ ← unifyAt body.pos res bx.t s4
      let ⟨s6, e6, rs⟩ ← inferClauses cx sc pos subjects res s5 rest
      pure ⟨s6, e1.trans (e4.trans (e5.trans e6)), ⟨.mk ar.alts none bx.x :: rs.cs,
        fun s' e => ⟨scS s'.pairs ar.bound, ar.typed s' (e4.trans (e5.trans (e6.trans e))), by
          have := typing_of_eq (bx.typed s' (e5.trans (e6.trans e))) (hb s' (e6.trans e)).symm
          simp only [Typing, scS_append, inner] at this
          exact this, rs.typed s' e⟩⟩⟩
termination_by cs => (sizeOf cs, 3, 0)
decreasing_by all_goals (apply Prod.Lex.left; simp_all; try omega)
end


/-- Settled types the source writes: each binding named as written, at its written type where that has no hole. -/
def Written : Sc → List (String × SurfaceTy) → Prop
  | [], [] => True
  | (n, s) :: sc, (m, ty) :: ps => n = m ∧ (ty.holeFree = true → s = ty) ∧ Written sc ps
  | [], _ :: _ | _ :: _, [] => False

/-- The parameters at their written types. -/
def rigidScope : (params : List (String × SurfaceTy)) → (s : St) →
    Out s fun _ => {sc : Scope // ∀ σ, Written (scS σ sc) params}
  | [], s => ⟨s, Unify.Ext.refl _, ⟨[], fun _ => trivial⟩⟩
  | (n, ty) :: params, s =>
    let o := ofRigid ty s
    let r := rigidScope params o.st
    ⟨r.st, o.ext.trans r.ext, ⟨(n, o.val) :: r.val.1, fun σ => ⟨rfl, settled_ofRigid σ ty s, r.val.2 σ⟩⟩⟩

/-- A global's body with its types settled, and its typing where `scope` binds its parameters. -/
structure Settled (cx : Cx k) (params : List (String × SurfaceTy)) where
  body : Typed.Expr (Elab.Ref k) SurfaceTy
  scope : Sc
  written : Written scope params
  ty : SurfaceTy
  typed : Typed.HasTy cx.T (refTy cx) scope body ty

/-- A function's body, its parameters at their written types, typed at its written return type where that has no
hole. -/
def function (cx : Cx k) (pos : At) (params : List (String × SurfaceTy)) (ret : SurfaceTy) (body : Surface.Expr) :
    E {st : Settled cx params // ret.holeFree = true → st.ty = ret} := do
  for (_, ty) in params do
    let _ ← checkWritten cx.T false pos ty
  let ⟨_⟩ ← checkWritten cx.T false pos ret
  let r0 := rigidScope params St.empty
  let ⟨s2, _, r⟩ ← inferExpr cx r0.val.1 none r0.st body
  let o := ofRigid ret s2
  let ⟨s3, e3, ⟨hu⟩⟩ ← unifyAt body.pos o.val r.t o.st
  let σ := s3.sub.pairs
  pure ⟨⟨r.x.map (Sg σ), scS σ r0.val.1, r0.val.2 σ, Sg σ r.t, r.typed s3.sub (o.ext.trans e3)⟩, fun h => by
    show Sg σ r.t = ret
    rw [← hu s3.sub (Unify.Ext.refl _)]
    exact settled_ofRigid σ ret s2 h⟩

/-- A constant's value, checked against its annotation, or typed by it when the constant has none: then its type must
leave nothing open, as a constant's type has no type variable. -/
def constant (cx : Cx k) (pos : At) (annotation : Option SurfaceTy) (value : Surface.Expr) :
    E (Settled cx []) := do
  let ⟨s1, e1, want⟩ ← (match annotation with
    | some a => do
      let ⟨_⟩ ← checkWritten cx.T false pos a
      let o := ofRigid a St.empty
      pure ⟨o.st, o.ext, some o.val⟩
    | none => pure ⟨St.empty, Unify.Ext.refl _, none⟩ : IM St.empty fun _ => Option ITy)
  let ⟨s2, e2, r⟩ ← inferExpr cx [] want s1 value
  let ⟨s3, e3, _⟩ ← (match want with
    | some w => unifyAt value.pos w r.t s2 >>= fun ⟨s3, e3, _⟩ => pure ⟨s3, e3, ()⟩
    | none => pure ⟨s2, Unify.Ext.refl _, ()⟩ : IM s2 fun _ => Unit)
  unless (ITy.metas (r.t.apply s3.sub.pairs)).isEmpty do
    refuse .annotationNeeded pos "annotate the constant's type: its value leaves it open"
  let σ := s3.sub.pairs
  pure ⟨r.x.map (Sg σ), [], trivial, Sg σ r.t, r.typed s3.sub e3⟩

end Tazuna.Ir.Infer
