import Tazuna.Smt.RuleCode
import Tazuna.Smt.State

namespace Tazuna.Smt

variable {T : Ir.Program}

open Tazuna.Ir BuildE

structure FoundColl (L : Layout T) (t : Ty) (items : List Ty) where
  d : Nat
  n : Nat
  dt : Nat
  h : collD L T t items = .ok (d, n, dt)

def FoundColl.of (L : Layout T) (t : Ty) (items : List Ty) : Except EncodeGaps (FoundColl L t items) :=
  match h : collD L T t items with
  | .ok (d, n, dt) => .ok ⟨d, n, dt, h⟩
  | .error r => .error r

/-- A type's default value, built once. -/
structure FoundDefault (L : Layout T) (t : Ty) where
  term : Tm (L.sort t)

def FoundDefault.of (L : Layout T) (a : Ty) {t : TermTable} : BuildE t (In fun X (d : FoundDefault L a) => d.term.Valid X) :=
  bindE (orGap (lacks T a) (G.defaultT L T a)) fun _ x => .pure (.ok ⟨⟨x.tm⟩, x.valid⟩)

def Found.ofSome {L : Layout T} {t : Ty} (h : (L.find? t).isSome = true) : Found L t :=
  match e : L.find? t, h with
  | some (d, n), _ => ⟨d, n, e⟩
  | none, h => absurd h (by simp)

def Found.all (L : Layout T) {α : Type} (t : α → Ty) (xs : List α) : Except EncodeGaps (∀ x ∈ xs, Found L (t x)) :=
  match h : xs.find? fun x => (L.find? (t x)).isNone with
  | some x => .error (lacks T (t x))
  | none => .ok fun x hx => Found.ofSome (Option.isSome_iff_ne_none.2 (by simpa using List.find?_eq_none.1 h x hx))

theorem Found.all_of {L : Layout T} {α : Type} {t : α → Ty} {xs : List α}
    (h : ∀ x ∈ xs, (L.find? (t x)).isSome = true) : ∃ f, Found.all L t xs = .ok f := by
  unfold Found.all
  split
  · rename_i x hx
    have hs := h x (List.mem_of_find?_eq_some hx)
    have := List.find?_some hx
    simp_all
  · exact ⟨_, rfl⟩

theorem FoundColl.of_eq {L : Layout T} {t : Ty} {items : List Ty} {d n dt : Nat} (h : collD L T t items = .ok (d, n, dt)) :
    FoundColl.of L t items = .ok ⟨d, n, dt, h⟩ := by
  unfold FoundColl.of
  split
  · rename_i h'
    cases h.symm.trans h'
    rfl
  · simp_all

section
variable (L : Layout T)

structure AdmitOut where
  callerOk : Tm .bool
  rules : List (String × Tm .bool)

/-- The admission's terms are in `X`: its callers' check and its rules. -/
structure AdmitOut.Valid (X : TermTable) (a : AdmitOut) : Prop where
  callerOk : a.callerOk.Valid X
  rules : ∀ p ∈ a.rules, p.2.Valid X

theorem AdmitOut.Valid.le {a : AdmitOut} {X X' : TermTable} (h : a.Valid X) (hle : X.Le X') : a.Valid X' :=
  ⟨h.callerOk.le hle, fun p hp => (h.rules p hp).le hle⟩

instance : Stays (α := AdmitOut) AdmitOut.Valid := ⟨fun h hle => h.le hle⟩

/-- An admission whose terms are in `t`: the plain record with one proof. -/
abbrev AdmitIn := In (α := AdmitOut) AdmitOut.Valid

def AdmitIn.rules {t : TermTable} (a : AdmitIn t) : RulesIn t := ⟨a.val.rules, a.valid.rules⟩

def AdmitIn.admitted {t : TermTable} (a : AdmitIn t) : Build t (TmIn · .bool) :=
  a.rules.all.bind fun h1 al =>
  G.and ⟨a.val.callerOk.id, a.valid.callerOk.le h1⟩ al

def AdmitIn.inadmissible {t : TermTable} (a : AdmitIn t) : Build t (TmIn · .bool) :=
  (G.not ⟨a.val.callerOk.id, a.valid.callerOk⟩).bind fun h1 nc =>
  (RulesIn.all (a.rules.lift h1)).bind fun h2 al =>
  (G.not al).bind fun h3 nr =>
  G.or (nc.lift (by le_chain)) nr

def AdmitIn.gate {t : TermTable} (a : AdmitIn t) (c rest : TmIn t .bool) : Build t (TmIn · .bool) :=
  (G.lit true).bind fun h1 tt =>
  (RulesIn.all (a.rules.lift h1)).bind fun h2 al =>
  (G.ite al (rest.lift (by le_chain)) (tt.lift h2)).bind fun h3 i =>
  (G.and (c.lift (by le_chain)) i).bind fun h4 b =>
  G.ite ⟨a.val.callerOk.id, a.valid.callerOk.le (by le_chain)⟩ b (tt.lift (by le_chain))

def encodeAfter {d i : Ty} {t : TermTable} : {s : Side} → Found L (s.after d i) →
    (ctx : TmIn t (L.sort (s.commandContext d i))) → (data : TmIn t (L.sort d)) → Build t (CodeIn L (s.after d i))
  | .outside c, A, ctx, data =>
    (G.ctor A.d 0 (.cons ctx <| .cons data .nil)).bind fun _ x =>
      .pure (.ofTerm rfl (A.termT x))
  | .own, A, ctx, data =>
    (G.ctor A.d 0 (.cons ctx <| .cons data .nil)).bind fun _ x =>
      .pure (.ofTerm rfl (A.termT x))

end

/-- The caller may send the command or query and its rules hold. -/
def AdmitOut.Ok (X : TermTable) (M : SolverModel) (o : AdmitOut) : Prop :=
  X.Holds M o.callerOk ∧ ∀ p ∈ o.rules, X.Holds M p.2

noncomputable def AdmitOut.invalid (X : TermTable) (M : SolverModel) (o : AdmitOut) : Option Inadmissible :=
  if (X.den M o.callerOk.id).toBool then
    match brokenIn X M o.rules with
    | [] => none
    | n :: ns => some (.rules (n :: ns))
  else some .callers

section
variable {M : SolverModel} {L : Layout T}

theorem up_ctx {v : ServiceV T} {d i c : Ty} (hd : d.isStructureFree T = true) (hi : i.isStructureFree T = true)
    (hc : c.isStructureFree T = true) (h : (Ty.commandContext d c i).isStructureFree T = true) (s : State v) (data : d.den0 T)
    (caller : c.den0 T) (payload : i.den0 T) :
    Ty.up (T := T) _ h (Step.ctx s data caller payload) =
      Adt.ofAlts (D := Dsl.val T) (n := .prelude .commandContext) (args := [d, c, i]) (Alts.inj (T := T) ⟨0, by simp⟩
        (Ty.up (T := T) d hd data, Ty.up _ hc caller, Ty.up i hi payload, s.now, s.fresh, ())) := by
  unfold Step.ctx
  refine (Ty.up_adt _ _ _ _).trans ?_
  congr 1
  refine (Ty.upAlts_inl _ _ _ (by simp [hd, hi, hc, Ty.instFields, Ty.inst, Ty.insts]) _).trans ?_
  show Sum.inl _ = Sum.inl _
  congr 1
  congr 1
  refine (Ty.up_tuple _ _ _ hd (by simp [hi, hc, Ty.instFields, Ty.inst, Ty.insts]) _).trans (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ hc (by simp [hi, Ty.instFields, Ty.inst, Ty.insts]) _).trans (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ hi (by simp [Ty.instFields, Ty.inst, Ty.insts]) _).trans (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ rfl (by simp [Ty.instFields, Ty.inst, Ty.insts]) _).trans (congrArg _ ?_)
  exact (Ty.up_tuple _ _ _ (by simp [Ty.inst, Ty.insts]) rfl _)

theorem up_queryContext {v : ServiceV T} {d i c : Ty} (hd : d.isStructureFree T = true) (hi : i.isStructureFree T = true)
    (hc : c.isStructureFree T = true) (h : (Ty.queryContext d c i).isStructureFree T = true) (s : State v) (data : d.den0 T)
    (caller : c.den0 T) (payload : i.den0 T) :
    Ty.up (T := T) _ h (Step.queryContext s data caller payload) =
      Adt.ofAlts (D := Dsl.val T) (n := .prelude .queryContext) (args := [d, c, i]) (Alts.inj (T := T) ⟨0, by simp⟩
        (Ty.up (T := T) d hd data, Ty.up _ hc caller, Ty.up i hi payload, s.now, ())) := by
  unfold Step.queryContext
  refine (Ty.up_adt _ _ _ _).trans ?_
  congr 1
  refine (Ty.upAlts_inl _ _ _ (by simp [hd, hi, hc, Ty.instFields, Ty.inst]) _).trans ?_
  show Sum.inl _ = Sum.inl _
  congr 1
  congr 1
  refine (Ty.up_tuple _ _ _ hd (by simp [hi, hc, Ty.instFields, Ty.inst]) _).trans (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ hc (by simp [hi, Ty.instFields, Ty.inst]) _).trans (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ hi (by simp [Ty.instFields, Ty.inst]) _).trans (congrArg _ ?_)
  exact (Ty.up_tuple _ _ _ rfl rfl _)

theorem up_ownCtx {v : ServiceV T} {d i : Ty} (hd : d.isStructureFree T = true) (hi : i.isStructureFree T = true)
    (h : (Ty.ownCommandContext d i).isStructureFree T = true) (s : State v) (data : d.den0 T) (payload : i.den0 T) :
    Ty.up (T := T) _ h (Step.ownCtx s data payload) =
      Adt.ofAlts (D := Dsl.val T) (n := .prelude .ownCommandContext) (args := [d, i]) (Alts.inj (T := T) ⟨0, by simp⟩
        (Ty.up (T := T) d hd data, Ty.up i hi payload, s.now, s.fresh, ())) := by
  unfold Step.ownCtx
  refine (Ty.up_adt _ _ _ _).trans ?_
  congr 1
  refine (Ty.upAlts_inl _ _ _ (by simp [hd, hi, Ty.instFields, Ty.inst, Ty.insts]) _).trans ?_
  show Sum.inl _ = Sum.inl _
  congr 1
  congr 1
  refine (Ty.up_tuple _ _ _ hd (by simp [hi, Ty.instFields, Ty.inst, Ty.insts]) _).trans (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ hi (by simp [Ty.instFields, Ty.inst, Ty.insts]) _).trans (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ rfl (by simp [Ty.instFields, Ty.inst, Ty.insts]) _).trans (congrArg _ ?_)
  exact (Ty.up_tuple _ _ _ (by simp [Ty.inst, Ty.insts]) rfl _)

theorem up_after {d i c : Ty} (hctx : (Ty.commandContext d c i).isStructureFree T = true) (hd : d.isStructureFree T = true)
    (h : (Ty.after d c i).isStructureFree T = true) (cx : (Ty.commandContext d c i).den0 T) (data : d.den0 T) :
    Ty.up (T := T) _ h (Step.afterCtx (s := .outside c) cx data) =
      Adt.ofAlts (D := Dsl.val T) (n := .prelude .after) (args := [d, c, i]) (Alts.inj (T := T) ⟨0, by simp⟩
        (Ty.up (T := T) _ hctx cx, Ty.up _ hd data, ())) := by
  unfold Step.afterCtx
  refine (Ty.up_adt _ _ _ _).trans ?_
  congr 1
  refine (Ty.upAlts_inl _ _ _ (by simp only [Alt.tys_mk, Ty.instFields, List.map_cons, List.map_nil, Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Ty.isStructureFrees_nil, Bool.and_true, Bool.and_eq_true]; exact ⟨hctx, hd⟩) _).trans ?_
  show Sum.inl _ = Sum.inl _
  congr 1
  congr 1
  refine (Ty.up_tuple _ _ _ hctx (by simp [hd, Ty.instFields, Ty.inst]) _).trans (congrArg _ ?_)
  exact (Ty.up_tuple _ _ _ hd rfl _)

theorem up_ownAfter {d i : Ty} (hctx : (Ty.ownCommandContext d i).isStructureFree T = true) (hd : d.isStructureFree T = true)
    (h : (Ty.ownAfter d i).isStructureFree T = true) (cx : (Ty.ownCommandContext d i).den0 T) (data : d.den0 T) :
    Ty.up (T := T) _ h (Step.afterCtx (s := .own) cx data) =
      Adt.ofAlts (D := Dsl.val T) (n := .prelude .ownAfter) (args := [d, i]) (Alts.inj (T := T) ⟨0, by simp⟩
        (Ty.up (T := T) _ hctx cx, Ty.up _ hd data, ())) := by
  unfold Step.afterCtx
  refine (Ty.up_adt _ _ _ _).trans ?_
  congr 1
  refine (Ty.upAlts_inl _ _ _ (by simp only [Alt.tys_mk, Ty.instFields, List.map_cons, List.map_nil, Ty.isStructureFree_tuple, Ty.isStructureFrees_cons, Ty.isStructureFrees_nil, Bool.and_true, Bool.and_eq_true]; exact ⟨hctx, hd⟩) _).trans ?_
  show Sum.inl _ = Sum.inl _
  congr 1
  congr 1
  refine (Ty.up_tuple _ _ _ hctx (by simp [hd, Ty.instFields, Ty.inst]) _).trans (congrArg _ ?_)
  exact (Ty.up_tuple _ _ _ hd rfl _)

theorem up_ownQueryContext {v : ServiceV T} {d i : Ty} (hd : d.isStructureFree T = true) (hi : i.isStructureFree T = true)
    (h : (Ty.ownQueryContext d i).isStructureFree T = true) (s : State v) (data : d.den0 T) (payload : i.den0 T) :
    Ty.up (T := T) _ h (Step.ownQueryContext s data payload) =
      Adt.ofAlts (D := Dsl.val T) (n := .prelude .ownQueryContext) (args := [d, i]) (Alts.inj (T := T) ⟨0, by simp⟩
        (Ty.up (T := T) d hd data, Ty.up i hi payload, s.now, ())) := by
  unfold Step.ownQueryContext
  refine (Ty.up_adt _ _ _ _).trans ?_
  congr 1
  refine (Ty.upAlts_inl _ _ _ (by simp [hd, hi, Ty.instFields, Ty.inst]) _).trans ?_
  show Sum.inl _ = Sum.inl _
  congr 1
  congr 1
  refine (Ty.up_tuple _ _ _ hd (by simp [hi, Ty.instFields, Ty.inst]) _).trans (congrArg _ ?_)
  refine (Ty.up_tuple _ _ _ hi (by simp [Ty.instFields, Ty.inst]) _).trans (congrArg _ ?_)
  exact (Ty.up_tuple _ _ _ rfl rfl _)

end

section
variable {L : Layout T}
open TermTable

theorem brokenIn_nil (X : TermTable) (M : SolverModel) (rules : List (String × Tm .bool)) :
    brokenIn X M rules = [] ↔ ∀ p ∈ rules, X.Holds M p.2 := by
  induction rules with
  | nil => simp [brokenIn]
  | cons p rules ih =>
    obtain ⟨n, b⟩ := p
    simp only [brokenIn, List.filterMap_cons, List.mem_cons, forall_eq_or_imp] at ih ⊢
    split <;> simp_all [Holds]

theorem AdmitOut.invalid_none {X : TermTable} {M : SolverModel} (o : AdmitOut) : o.invalid X M = none ↔ o.Ok X M := by
  unfold AdmitOut.invalid AdmitOut.Ok
  rw [← brokenIn_nil]
  split
  · rename_i hcall
    split
    · rename_i hr; exact iff_of_true rfl ⟨hcall, hr⟩
    · rename_i hr; exact iff_of_false nofun fun h => by rw [h.2] at hr; cases hr
  · rename_i hcall; exact iff_of_false nofun fun h => hcall h.1

/-- What the callers' terms mean in `X`: each built there and related to its caller. -/
abbrev CallersOk {c : Ty} (hc : c.isStructureFree T = true) (callers : List (c.den0 T)) (X : TermTable) (ks : List (Tm (L.sort c))) : Prop :=
  (∀ k ∈ ks, k.Valid X) ∧ ∀ M, Forall2 (fun x k => RelV (T := T) L c (Ty.up c hc x) (X.den M k.id)) callers ks

theorem CallersOk.le {c : Ty} {hc : c.isStructureFree T = true} {callers : List (c.den0 T)} {X X' : TermTable} {ks : List (Tm (L.sort c))}
    (h : CallersOk hc callers X ks) (hle : X.Le X') : CallersOk hc callers X' ks :=
  ⟨fun k hk => (h.1 k hk).le hle, fun M => forall2_imp_mem (fun _ _ _ hk hr => by
    rw [TermTable.den_le hle M (h.1 _ hk).1]; exact hr) (h.2 M)⟩

variable (L) in
/-- The callers' terms, where each caller has one. -/
def callerTerms {c : Ty} (hc : c.isStructureFree T = true) : (callers : List (c.den0 T)) → Option (Make (In (CallersOk (L := L) hc callers)))
  | [] => some fun _ => .pure ⟨[], ⟨(fun _ h => nomatch h), fun _ => trivial⟩⟩
  | x :: xs => match embedT (T := T) L c (Ty.up c hc x), callerTerms hc xs with
    | some b, some bs => some fun _ => (b _).bind fun _ k => (bs _).bind fun h ks => .pure ⟨k.1.tm :: ks.val,
        List.forall_mem_cons.2 ⟨k.1.valid.le h, ks.valid.1⟩, fun M => ⟨by
        show RelV L c _ (TermTable.den _ M k.1.id); rw [k.1.den_at h M]; exact k.2 M, ks.valid.2 M⟩⟩
    | _, _ => none

/-- `callerTerms`, or its gap. -/
def callersOf {c : Ty} (hc : c.isStructureFree T = true) (callers : List (c.den0 T)) {t : TermTable} :
    BuildE t (In (CallersOk (L := L) hc callers)) := orGap (.unencodable (.slots c)) (callerTerms L hc callers)

theorem found_ctor_keeps {n : TypeName} {args : List Ty} (F : Found L (.adt n args))
    (v : Fin (TypeDecl.altsAt T n args).length) {t : TermTable} (as : ArgsIn t) :
    (G.ctor F.d v.val as).Keeps fun X c => ∀ M (y : Ty.dens T ((TypeDecl.altsAt T n args).get v).tys),
      RelVs L ((TypeDecl.altsAt T n args).get v).tys y (X.dens M as.val) →
      RelV L (.adt n args) (Adt.ofAlts (Alts.inj v y)) (X.den M (F.termT c).id) := fun X hX M y hy =>
  (RelWith_adt L).2 ⟨F.d, F.n, F.h, by
    have hle := (G.ctor F.d v.val as).le.trans hX
    rw [Adt.toAlts_ofAlts]
    erw [TmIn.den_at _ hX, Build.val_den, G.ctor_den, ← TermTable.dens_le hle M as.valid]
    simpa [RelAlts] using relAlts_inj (L := L) F.d 0 v y _ hy⟩

variable (L) in
def encodeContext {v : ServiceV T} {i : Ty} (C : Found L (Ty.commandContext v.data v.caller i)) {t : TermTable}
    (S : StateIn L v t) (sc : TmIn t (L.sort v.caller)) (si : TmIn t (L.sort i)) :
    Build t (CodeIn L (Ty.commandContext v.data v.caller i)) :=
  (G.ctor C.d 0 (.cons S.data <| .cons sc <| .cons si <|
    .cons S.now <| .cons S.fresh .nil)).bind fun _ c =>
  .pure (.ofTerm rfl (C.termT c))

theorem encodeContext_keeps {v : ServiceV T} {i : Ty} (hr : v.data.isStructureFree T = true)
    (hi : i.isStructureFree T = true) (hc : v.caller.isStructureFree T = true)
    (hctx : (Ty.commandContext v.data v.caller i).isStructureFree T = true)
    (C : Found L (Ty.commandContext v.data v.caller i)) {t : TermTable} (S : StateIn L v t)
    (sc : TmIn t (L.sort v.caller)) (si : TmIn t (L.sort i)) :
    (encodeContext L C S sc si).Keeps fun X cx => ∀ M (s : State v) caller payload,
      RelV (T := T) L v.data (Ty.up _ hr s.data) (X.den M S.val.data.id) → X.den M S.val.now.id = .int s.now →
      X.den M S.val.fresh.id = .int (Int.ofNat s.fresh) → RelV (T := T) L v.caller (Ty.up _ hc caller) (X.den M sc.id) →
      RelV (T := T) L i (Ty.up _ hi payload) (X.den M si.id) →
      Smt.Rel (T := T) M L X _ (Ty.up _ hctx (Step.ctx s s.data caller payload)) cx.val := by
  unfold encodeContext
  refine Build.Keeps.bind (found_ctor_keeps (T := T) C ⟨0, by simp⟩ _) fun {t1} h1 c hc' => fun X hX => ?_
  dsimp only [Build.pure]
  intro M s caller payload hd hn hf hsc hsi
  refine (rel_ofTerm hX).2 ?_
  erw [up_ctx hr hi hc hctx]
  exact (hc' X hX M _ ⟨_, _, rfl, hd, _, _, rfl, hsc, _, _, rfl, hsi, _, _, rfl,
    (RelWith_point L).2 hn, _, _, rfl, (RelWith_dsl L).2 hf, rfl⟩)

variable (L) in
def encodeOwnContext {v : ServiceV T} {i : Ty} (C : Found L (Ty.ownCommandContext v.data i)) {t : TermTable}
    (data : TmIn t (L.sort v.data)) (now fresh : TmIn t .int) (si : TmIn t (L.sort i)) :
    Build t (CodeIn L (Ty.ownCommandContext v.data i)) :=
  (G.ctor C.d 0 (.cons data <| .cons si <| .cons now <| .cons fresh .nil)).bind fun _ c =>
  .pure (.ofTerm rfl (C.termT c))

theorem encodeOwnContext_keeps {v : ServiceV T} {i : Ty} (hr : v.data.isStructureFree T = true)
    (hi : i.isStructureFree T = true) (hctx : (Ty.ownCommandContext v.data i).isStructureFree T = true)
    (C : Found L (Ty.ownCommandContext v.data i)) {t : TermTable} (data : TmIn t (L.sort v.data))
    (now fresh : TmIn t .int) (si : TmIn t (L.sort i)) :
    (encodeOwnContext L C data now fresh si).Keeps fun X cx => ∀ M (s : State v) payload,
      RelV (T := T) L v.data (Ty.up _ hr s.data) (X.den M data.id) → X.den M now.id = .int s.now →
      X.den M fresh.id = .int (Int.ofNat s.fresh) → RelV (T := T) L i (Ty.up _ hi payload) (X.den M si.id) →
      Smt.Rel (T := T) M L X _ (Ty.up _ hctx (Step.ownCtx s s.data payload)) cx.val := by
  unfold encodeOwnContext
  refine Build.Keeps.bind (found_ctor_keeps (T := T) C ⟨0, by simp⟩ _) fun {t1} h1 c hc' => fun X hX => ?_
  dsimp only [Build.pure]
  intro M s payload hd hn hf hsi
  refine (rel_ofTerm hX).2 ?_
  erw [up_ownCtx hr hi hctx]
  exact (hc' X hX M _ ⟨_, _, rfl, hd, _, _, rfl, hsi, _, _, rfl,
    (RelWith_point L).2 hn, _, _, rfl, (RelWith_dsl L).2 hf, rfl⟩)

variable (L) in
def encodeQueryContext {v : ServiceV T} {i : Ty} (C : Found L (Ty.queryContext v.data v.caller i)) {t : TermTable}
    (S : StateIn L v t) (sc : TmIn t (L.sort v.caller)) (si : TmIn t (L.sort i)) :
    Build t (CodeIn L (Ty.queryContext v.data v.caller i)) :=
  (G.ctor C.d 0 (.cons S.data <| .cons sc <| .cons si <|
    .cons S.now .nil)).bind fun _ c =>
  .pure (.ofTerm rfl (C.termT c))

theorem encodeQueryContext_keeps {v : ServiceV T} {i : Ty} (hr : v.data.isStructureFree T = true)
    (hi : i.isStructureFree T = true) (hc : v.caller.isStructureFree T = true)
    (hctx : (Ty.queryContext v.data v.caller i).isStructureFree T = true)
    (C : Found L (Ty.queryContext v.data v.caller i)) {t : TermTable} (S : StateIn L v t)
    (sc : TmIn t (L.sort v.caller)) (si : TmIn t (L.sort i)) :
    (encodeQueryContext L C S sc si).Keeps fun X cx => ∀ M (s : State v) caller payload,
      RelV (T := T) L v.data (Ty.up _ hr s.data) (X.den M S.val.data.id) → X.den M S.val.now.id = .int s.now →
      RelV (T := T) L v.caller (Ty.up _ hc caller) (X.den M sc.id) →
      RelV (T := T) L i (Ty.up _ hi payload) (X.den M si.id) →
      Smt.Rel (T := T) M L X _ (Ty.up _ hctx (Step.queryContext s s.data caller payload)) cx.val := by
  unfold encodeQueryContext
  refine Build.Keeps.bind (found_ctor_keeps (T := T) C ⟨0, by simp⟩ _) fun {t1} h1 c hc' => fun X hX => ?_
  dsimp only [Build.pure]
  intro M s caller payload hd hn hsc hsi
  refine (rel_ofTerm hX).2 ?_
  erw [up_queryContext hr hi hc hctx]
  exact (hc' X hX M _ ⟨_, _, rfl, hd, _, _, rfl, hsc, _, _, rfl, hsi, _, _, rfl,
    (RelWith_point L).2 hn, rfl⟩)

variable (L) in
def encodeOwnQueryContext {v : ServiceV T} {i : Ty} (C : Found L (Ty.ownQueryContext v.data i)) {t : TermTable}
    (data : TmIn t (L.sort v.data)) (now : TmIn t .int) (si : TmIn t (L.sort i)) :
    Build t (CodeIn L (Ty.ownQueryContext v.data i)) :=
  (G.ctor C.d 0 (.cons data <| .cons si <| .cons now .nil)).bind fun _ c =>
  .pure (.ofTerm rfl (C.termT c))

theorem encodeOwnQueryContext_keeps {v : ServiceV T} {i : Ty} (hr : v.data.isStructureFree T = true)
    (hi : i.isStructureFree T = true) (hctx : (Ty.ownQueryContext v.data i).isStructureFree T = true)
    (C : Found L (Ty.ownQueryContext v.data i)) {t : TermTable} (data : TmIn t (L.sort v.data)) (now : TmIn t .int)
    (si : TmIn t (L.sort i)) :
    (encodeOwnQueryContext L C data now si).Keeps fun X cx => ∀ M (s : State v) payload,
      RelV (T := T) L v.data (Ty.up _ hr s.data) (X.den M data.id) → X.den M now.id = .int s.now →
      RelV (T := T) L i (Ty.up _ hi payload) (X.den M si.id) →
      Smt.Rel (T := T) M L X _ (Ty.up _ hctx (Step.ownQueryContext s s.data payload)) cx.val := by
  unfold encodeOwnQueryContext
  refine Build.Keeps.bind (found_ctor_keeps (T := T) C ⟨0, by simp⟩ _) fun {t1} h1 c hc' => fun X hX => ?_
  dsimp only [Build.pure]
  intro M s payload hd hn hsi
  refine (rel_ofTerm hX).2 ?_
  erw [up_ownQueryContext hr hi hctx]
  exact (hc' X hX M _ ⟨_, _, rfl, hd, _, _, rfl, hsi, _, _, rfl, (RelWith_point L).2 hn, rfl⟩)

theorem encodeAfter_keeps {d i : Ty} {s : Side} (hctx : (s.commandContext d i).isStructureFree T = true)
    (hd : d.isStructureFree T = true) (h : (s.after d i).isStructureFree T = true) (A : Found L (s.after d i))
    {t : TermTable} (ctx : TmIn t (L.sort (s.commandContext d i))) (data : TmIn t (L.sort d)) :
    (encodeAfter L A ctx data).Keeps fun X cx => ∀ M (c : (s.commandContext d i).den0 T) (dat : d.den0 T),
      RelV (T := T) L _ (Ty.up _ hctx c) (X.den M ctx.id) → RelV (T := T) L d (Ty.up _ hd dat) (X.den M data.id) →
      Smt.Rel (T := T) M L X _ (Ty.up _ h (Step.afterCtx c dat)) cx.val := by
  cases s with
  | outside c =>
    simp only [encodeAfter]
    refine Build.Keeps.bind (found_ctor_keeps (T := T) A ⟨0, by simp⟩ _) fun _ x hx => fun X hX M cx dat hc hrt => ?_
    dsimp only [Build.pure]
    refine (rel_ofTerm hX).2 ?_
    erw [up_after hctx hd h]
    exact hx X hX M _ ⟨_, _, rfl, hc, _, _, rfl, hrt, rfl⟩
  | own =>
    simp only [encodeAfter]
    refine Build.Keeps.bind (found_ctor_keeps (T := T) A ⟨0, by simp⟩ _) fun _ x hx => fun X hX M cx dat hc hrt => ?_
    dsimp only [Build.pure]
    refine (rel_ofTerm hX).2 ?_
    erw [up_ownAfter hctx hd h]
    exact hx X hX M _ ⟨_, _, rfl, hc, _, _, rfl, hrt, rfl⟩

/-- Whether some test holds, where each is its caller's. -/
theorem any_callers {α β : Type} {R : α → β → Prop} {g : α → Bool} {X : TermTable} {M : SolverModel} : {callers : List α} → {ks : List β} →
    {rs : List (Tm .bool)} → Forall2 R callers ks → Forall2 (fun k r => ∀ x, R x k → X.den M r.id = .bool (g x)) ks rs →
    (rs.any fun r => (X.den M r.id).toBool) = callers.any g
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, ⟨h, hs⟩, ⟨h', hs'⟩ => by
    rw [List.any_cons, List.any_cons, h' _ h, any_callers hs hs']; rfl
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => h.elim
  | [], [], _ :: _, _, h | _ :: _, _ :: _, [], _, h => h.elim

variable (L) in
/-- A request's admission from outside, in place: whether the caller is one of `ks`, the rules at the payload, and
their condition. -/
def encodeAdmit {i c : Ty} (hit : i.termCoded = true) {X0 : TermTable} (eq : EqIn (L.sort c) X0)
    {validates : List (RuleV T i)} {ac : RulesCode L i} (hac : RulesCode.Ok X0 validates ac)
    {ks : List (Tm (L.sort c))} (hks : ∀ k ∈ ks, k.Valid X0)
    {t : TermTable} (hX : X0.Le t) (sc : TmIn t (L.sort c)) (si : TmIn t (L.sort i)) :
    Build t (fun u => AdmitIn u × TmIn u .bool) :=
  (RulesCode.applyIn hit hac hX si).bind fun h1 rc =>
  (G.mapT TmIn.plain ks fun h k hk => (eq.lift (by le_chain)).app
    (sc.lift (by le_chain), ⟨k.id, (hks k hk).le (by le_chain)⟩)).bind fun h2 rs =>
  (G.anyT rs.val rs.valid).bind fun h3 r =>
  .pure (⟨⟨r.tm, rc.1.val⟩, r.valid, fun p hp => (rc.1.valid p hp).le (by le_chain)⟩, rc.2.lift (by le_chain))

theorem encodeAdmit_keeps {i c : Ty} (hi : i.isStructureFree T = true) {hit : i.termCoded = true}
    (hc : c.isStructureFree T = true) {X0 : TermTable} {eq : EqIn (L.sort c) X0} (heq : ∀ M, EqMeans (T := T) M L c eq.val)
    {validates : List (RuleV T i)} {ac : RulesCode L i} (hac : RulesCode.Ok X0 validates ac)
    {callers : List (c.den0 T)} {ks : List (Tm (L.sort c))} (hks : CallersOk hc callers X0 ks)
    {t : TermTable} (hX : X0.Le t) (sc : TmIn t (L.sort c)) (si : TmIn t (L.sort i)) :
    (encodeAdmit L hit eq hac hks.1 hX sc si).Keeps fun X r =>
      (∀ M caller, RelV (T := T) L c (Ty.up c hc caller) (X.den M sc.id) →
        X.den M r.1.val.callerOk.id = .bool (callers.any ((Ty.semWith Dsl.base T c).2 caller))) ∧
      ∀ M, RuleV.fits L.count validates → ∀ payload, RelV (T := T) L i (Ty.up i hi payload) (X.den M si.id) →
        (X.Holds M r.2.tm ↔ RuleV.appFits L.count validates payload) ∧
        (X.Holds M r.2.tm → brokenIn X M r.1.val.rules = Step.broken (rulesAt validates payload)) := by
  unfold encodeAdmit
  refine Build.Keeps.bind (RulesCode.applyIn_keeps hi hac hX si) fun {t1} h1 rc hrc => ?_
  refine Build.Keeps.bind (G.mapT_keeps (R := fun (k : Tm (L.sort c)) X (r : Tm .bool) => ∀ M x y, RelV L c x (X.den M sc.id) → RelV L c y (X.den M k.id) →
    X.den M r.id = .bool (Ty.deq T c x y)) _ _ fun k hk _ h X hX M => heq M _ _ _ X hX) fun {t2} h2 rs hrs => ?_
  refine Build.Keeps.bind (G.anyT_keeps _ _) fun {t3} h3 r hr => fun X hX' => ?_
  dsimp only [Build.pure]
  refine ⟨fun M caller hcal => ?_, hrc X (by le_chain)⟩
  have hrs := hrs X (by le_chain)
  have hks := (hks.le (by le_chain : X0.Le X)).2 M
  erw [hr X hX' M fun a ha => have ⟨_, hk, h⟩ := forall2_mem_right hrs a ha
    have ⟨_, _, hy⟩ := forall2_mem_right hks _ hk; ⟨_, h M _ _ hcal hy⟩, any_callers hks (forall2_imp (fun k r h x hx => (h M _ _ hcal hx).trans
    (congrArg Val.bool (Ty.deq_up c hc caller x))) hrs)]

variable (L) in
/-- An own request's admission: its rules at the payload, with no caller to test. -/
def encodeOwnAdmit {i : Ty} (hit : i.termCoded = true) {X0 : TermTable}
    {validates : List (RuleV T i)} {ac : RulesCode L i} (hac : RulesCode.Ok X0 validates ac) {t : TermTable}
    (hX : X0.Le t) (si : TmIn t (L.sort i)) : Build t (fun u => AdmitIn u × TmIn u .bool) :=
  (RulesCode.applyIn hit hac hX si).bind fun _ rc =>
  (G.lit true).bind fun h2 r =>
  .pure (⟨⟨r.tm, rc.1.val⟩, r.valid, fun p hp => (rc.1.valid p hp).le h2⟩, rc.2.lift h2)

theorem encodeOwnAdmit_keeps {i : Ty} (hi : i.isStructureFree T = true) {hit : i.termCoded = true} {X0 : TermTable}
    {validates : List (RuleV T i)} {ac : RulesCode L i} (hac : RulesCode.Ok X0 validates ac) {t : TermTable}
    (hX : X0.Le t) (si : TmIn t (L.sort i)) :
    (encodeOwnAdmit L hit hac hX si).Keeps fun X a => (∀ M, X.den M a.1.val.callerOk.id = .bool true) ∧
      ∀ M, RuleV.fits L.count validates → ∀ payload, RelV (T := T) L i (Ty.up i hi payload) (X.den M si.id) →
        (X.Holds M a.2.tm ↔ RuleV.appFits L.count validates payload) ∧
        (X.Holds M a.2.tm → brokenIn X M a.1.val.rules = Step.broken (rulesAt validates payload)) := by
  unfold encodeOwnAdmit
  refine Build.Keeps.bind (RulesCode.applyIn_keeps hi hac hX si) fun _ rc hrc => ?_
  exact Build.Keeps.bind (G.lit_keeps _) fun h2 r hr => fun X hX => ⟨hr X hX, hrc X (by le_chain)⟩

theorem rels2 {M : SolverModel} {X t : TermTable} {a b : Ty} (ha : a.isStructureFree T = true)
    (hb : b.isStructureFree T = true) (h : (Ty.tuple [a, b]).isStructureFree T = true) {x : a.den0 T} {y : b.den0 T}
    {cx : CodeIn L a t} {cy : CodeIn L b t} (hx : Smt.Rel (T := T) M L X a (Ty.up a ha x) cx.val)
    (hy : Smt.Rel (T := T) M L X b (Ty.up b hb y) cy.val) :
    Smt.Rels (T := T) M L X [a, b] (Ty.up (.tuple [a, b]) h (x, y, ())) (CodesIn.cons cx cy.single).val := by
  show Smt.Rel M L X _ (Ty.up (.tuple [a, b]) h (x, y, ())).1 cx.val ∧
    Smt.Rels M L X [b] (Ty.up (.tuple [a, b]) h (x, y, ())).2 cy.single.val
  erw [Ty.up_tuple _ _ _ ha (by simp [hb])]
  refine ⟨hx, ?_⟩
  show Smt.Rel M L X _ (Ty.up (.tuple [b]) (by simp [hb]) (y, ())).1 cy.val ∧ True
  erw [Ty.up_tuple _ _ _ hb rfl]; exact ⟨hy, trivial⟩

theorem AdmitIn.inadmissible_keeps {t : TermTable} (a : AdmitIn t) :
    a.inadmissible.Keeps fun X r => ∀ M, (∃ b, X.den M r.id = .bool b) ∧
      (X.Holds M r.tm ↔ ¬ X.Holds M a.val.callerOk ∨ ¬ ∀ p ∈ a.val.rules, X.Holds M p.2) := by
  unfold AdmitIn.inadmissible
  refine Build.Keeps.bind ((G.not_holds _).and (G.not_keeps _)) fun h1 nc hnc => ?_
  refine Build.Keeps.bind (RulesIn.all_holds _) fun h2 al hal => ?_
  refine Build.Keeps.bind ((G.not_holds _).and (G.not_keeps _)) fun h3 nr hnr => fun X hX M => ?_
  have l3 := (G.or _ _).le.trans hX
  refine ⟨⟨_, G.or_keeps _ _ X hX M ((hnc X (by le_chain)).2 M) fun _ => (hnr X l3).2 M⟩, ?_⟩
  rw [G.or_holds _ _ X hX M, TmIn.lift_tm, (hnc X (by le_chain)).1 M, TmIn.tm_mk, (hnr X l3).1 M,
    hal X (by le_chain) M]; rfl

theorem AdmitIn.gate_keeps {t : TermTable} (a : AdmitIn t) (c rest : TmIn t .bool) :
    (a.gate c rest).Keeps fun X g => ∀ M, (X.Holds M g.tm ↔
      (X.Holds M a.val.callerOk → X.Holds M c.tm ∧ (brokenIn X M a.val.rules = [] → X.Holds M rest.tm))) := by
  unfold AdmitIn.gate
  refine Build.Keeps.bind (G.lit_holds _) fun {t1} h1 tt ht => ?_
  refine Build.Keeps.bind (RulesIn.all_holds _) fun {t2} h2 al hal => ?_
  refine Build.Keeps.bind (G.ite_holds _ _ _) fun {t3} h3 i hi => ?_
  refine Build.Keeps.bind (G.and_holds _ _) fun {t4} h4 b hb => fun X hX M => ?_
  have l4 := (G.ite _ _ _).le.trans hX
  have htX : X.Holds M tt.tm := (ht X (by le_chain) M).2 rfl
  refine (G.ite_holds _ _ _ X hX M).trans ?_
  rw [hb X l4 M, hi X (by le_chain) M, hal X (by le_chain) M, brokenIn_nil]
  simp only [TmIn.lift_tm, TmIn.tm_mk, htX, implies_true, and_true]

  rfl
end

end Tazuna.Smt
