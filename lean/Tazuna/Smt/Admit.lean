import Tazuna.Smt.RuleCode
import Tazuna.Smt.State

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

structure FoundColl (L : Layout) (T : TypeTable) (t : Ty) (items : List Ty) where
  d : Nat
  n : Nat
  dt : Nat
  h : collD L T t items = .ok (d, n, dt)

def FoundColl.of (L : Layout) (T : TypeTable) (t : Ty) (items : List Ty) : Except EncodeGaps (FoundColl L T t items) :=
  match h : collD L T t items with
  | .ok (d, n, dt) => .ok ⟨d, n, dt, h⟩
  | .error r => .error r

/-- A type's default value, built once (`defaultT`). -/
structure FoundDefault (L : Layout) (T : TypeTable) (t : Ty) where
  term : Tm (L.sort t)

def FoundDefault.of (L : Layout) (T : TypeTable) (t : Ty) : EncM (FoundDefault L T t) := do
  pure ⟨← needO (lacks T t) (defaultT L T t)⟩

def Found.ofSome {L : Layout} {t : Ty} (h : (L.find? t).isSome = true) : Found L t :=
  match e : L.find? t, h with
  | some (d, n), _ => ⟨d, n, e⟩
  | none, h => absurd h (by simp)

def Found.all (L : Layout) (T : TypeTable) {α : Type} (t : α → Ty) (xs : List α) : Except EncodeGaps (∀ x ∈ xs, Found L (t x)) :=
  match h : xs.find? fun x => (L.find? (t x)).isNone with
  | some x => .error (lacks T (t x))
  | none => .ok fun x hx => Found.ofSome (Option.isSome_iff_ne_none.2 (by simpa using List.find?_eq_none.1 h x hx))

theorem Found.all_of {L : Layout} {α : Type} {t : α → Ty} {xs : List α}
    (h : ∀ x ∈ xs, (L.find? (t x)).isSome = true) : ∃ f, Found.all L T t xs = .ok f := by
  unfold Found.all
  split
  · rename_i x hx
    have hs := h x (List.mem_of_find?_eq_some hx)
    have := List.find?_some hx
    simp_all
  · exact ⟨_, rfl⟩

theorem FoundColl.of_eq {L : Layout} {t : Ty} {items : List Ty} {d n dt : Nat} (h : collD L T t items = .ok (d, n, dt)) :
    FoundColl.of L T t items = .ok ⟨d, n, dt, h⟩ := by
  unfold FoundColl.of
  split
  · rename_i h'
    cases h.symm.trans h'
    rfl
  · simp_all

section
variable (L : Layout)

/-- The callers' terms, where each caller has one. -/
def callerTerms {c : Ty} (hc : c.isStructureFree T = true) (callers : List (c.den0 T)) : Option (B (List (Tm (L.sort c)))) :=
  (callers.mapM fun x => embedT (T := T) L c (Ty.up c hc x)).map fun bs => bs.mapM id

structure AdmitOut where
  callerOk : Tm .bool
  rules : List (String × Tm .bool)

/-- The admission's terms are in `X`: its callers' check and its rules. -/
def AdmitOut.Valid (X : TermTable) (a : AdmitOut) : Prop := a.callerOk.Valid X ∧ ∀ p ∈ a.rules, p.2.Valid X

theorem AdmitOut.Valid.le {a : AdmitOut} {X X' : TermTable} (h : a.Valid X) (hle : X.Le X') : a.Valid X' :=
  ⟨h.1.le hle, fun p hp => (h.2 p hp).le hle⟩

/-- An admission whose terms are in `t`: the plain record with one proof. -/
structure AdmitIn (t : TermTable) where
  val : AdmitOut
  valid : val.Valid t

theorem AdmitIn.rules_valid {t : TermTable} (a : AdmitIn t) : ∀ x ∈ a.val.rules.map (·.2), x.Valid t := fun x hx => by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx; exact a.valid.2 p hp

def AdmitIn.admitted {t : TermTable} (a : AdmitIn t) : Grown t (TmIn · .bool) :=
  (G.allT (a.val.rules.map (·.2)) a.rules_valid).bind fun h1 al =>
  G.andT ⟨a.val.callerOk.id, a.valid.1.le h1⟩ al

def AdmitIn.admittedAnd {t : TermTable} (a : AdmitIn t) (rest : TmIn t .bool) : Grown t (TmIn · .bool) :=
  (G.allT (a.val.rules.map (·.2)) a.rules_valid).bind fun h1 al =>
  (G.andT al (rest.lift h1)).bind fun h2 b =>
  G.andT ⟨a.val.callerOk.id, a.valid.1.le (h1.trans h2)⟩ b

def AdmitIn.inadmissible {t : TermTable} (a : AdmitIn t) : Grown t (TmIn · .bool) :=
  (G.not ⟨a.val.callerOk.id, a.valid.1⟩).bind fun h1 nc =>
  (G.allT (a.val.rules.map (·.2)) fun x hx => (a.rules_valid x hx).le h1).bind fun h2 al =>
  (G.not al).bind fun h3 nr =>
  G.or (nc.lift (h2.trans h3)) nr

def AdmitIn.gate {t : TermTable} (a : AdmitIn t) (c rest : TmIn t .bool) : Grown t (TmIn · .bool) :=
  (G.lit true).bind fun h1 tt =>
  (G.allT (a.val.rules.map (·.2)) fun x hx => (a.rules_valid x hx).le h1).bind fun h2 al =>
  (G.ite al (rest.lift (h1.trans h2)) (tt.lift h2)).bind fun h3 i =>
  (G.andT (c.lift (h1.trans (h2.trans h3))) i).bind fun h4 b =>
  G.ite ⟨a.val.callerOk.id, a.valid.1.le (h1.trans (h2.trans (h3.trans h4)))⟩ b (tt.lift (h2.trans (h3.trans h4)))

/-- An own request's admission: no callers list refuses it, so only its rules judge the payload. -/
def encodeAfter {d i : Ty} {t : TermTable} : {s : Side} → Found L (s.after d i) →
    (ctx : TmIn t (L.sort (s.commandContext d i))) → (data : TmIn t (L.sort d)) → Grown t (CodeIn L (s.after d i))
  | .outside c, A, ctx, data =>
    (G.ctor A.d 0 ⟨[⟨_, ctx.tm⟩, ⟨_, data.tm⟩], by simpa [TermTable.AllValid] using ⟨ctx.valid, data.valid⟩⟩).bind
      fun _ x => .pure ⟨Code.ofSorted (Ty.after d c i) (A.term x.tm), Code.Valid.ofSorted rfl (x.valid.cast _)⟩
  | .own, A, ctx, data =>
    (G.ctor A.d 0 ⟨[⟨_, ctx.tm⟩, ⟨_, data.tm⟩], by simpa [TermTable.AllValid] using ⟨ctx.valid, data.valid⟩⟩).bind
      fun _ x => .pure ⟨Code.ofSorted (Ty.ownAfter d i) (A.term x.tm), Code.Valid.ofSorted rfl (x.valid.cast _)⟩

end

noncomputable def AdmitOut.invalid (X : TermTable) (M : SolverModel) (o : AdmitOut) : Option Inadmissible :=
  if (X.den M o.callerOk.id).toBool then
    match brokenIn X M o.rules with
    | [] => none
    | n :: ns => some (.rules (n :: ns))
  else some .callers

section
variable {M : SolverModel} {L : Layout}

theorem up_ctx {v : ServiceV T} {d i c : Ty} (hd : d.isStructureFree T = true) (hi : i.isStructureFree T = true)
    (hc : c.isStructureFree T = true) (h : (Ty.commandContext d c i).isStructureFree T = true) (s : State v) (data : d.den0 T)
    (caller : c.den0 T) (payload : i.den0 T) :
    Ty.up (T := T) _ h (Step.ctx s data caller payload) =
      Adt.ofAlts (D := Dsl.val T) (i := 4) (args := [d, c, i]) (Alts.inj (T := T) ⟨0, by simp⟩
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
      Adt.ofAlts (D := Dsl.val T) (i := 9) (args := [d, c, i]) (Alts.inj (T := T) ⟨0, by simp⟩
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
      Adt.ofAlts (D := Dsl.val T) (i := 11) (args := [d, i]) (Alts.inj (T := T) ⟨0, by simp⟩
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
      Adt.ofAlts (D := Dsl.val T) (i := 16) (args := [d, c, i]) (Alts.inj (T := T) ⟨0, by simp⟩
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
      Adt.ofAlts (D := Dsl.val T) (i := 15) (args := [d, i]) (Alts.inj (T := T) ⟨0, by simp⟩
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
      Adt.ofAlts (D := Dsl.val T) (i := 14) (args := [d, i]) (Alts.inj (T := T) ⟨0, by simp⟩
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
variable {L : Layout}
open TermTable

theorem brokenIn_nil (X : TermTable) (M : SolverModel) (rules : List (String × Tm .bool)) :
    brokenIn X M rules = [] ↔ ∀ p ∈ rules, X.Holds M p.2 := by
  induction rules with
  | nil => simp [brokenIn]
  | cons p rules ih =>
    obtain ⟨n, b⟩ := p
    simp only [brokenIn, List.filterMap_cons, List.mem_cons, forall_eq_or_imp] at ih ⊢
    split <;> simp_all [Holds]

theorem embedsMapM_made {c : Ty} (hc : c.isStructureFree T = true) : (callers : List (c.den0 T)) →
    (bs : List (B (Tm (L.sort c)))) → Forall2 (fun x b => embedT (T := T) L c (Ty.up c hc x) = some b) callers bs →
    {st : TermTable} → Made st (bs.mapM id st) fun X ks => (∀ k ∈ ks, k.Valid X) ∧
      ∀ M, Forall2 (fun x k => RelV (T := T) L c (Ty.up c hc x) (X.den M k.id)) callers ks
  | [], [], _, _ => by
    rw [List.mapM_nil]; exact Made.pure' fun _ _ => ⟨fun _ h => (nomatch h), fun _ => trivial⟩
  | x :: xs, b :: bs, ⟨hb, hbs⟩, st => by
    rw [List.mapM_cons]
    obtain ⟨w, hw, hmade⟩ := embedT_made (st := st) hb
    refine Made.bind' hmade fun k st1 h1 hk => Made.bind' (embedsMapM_made hc xs bs hbs) fun ks st2 h2 hks =>
      Made.pure' fun X hX => ⟨fun k' hk' => ?_, fun M => ⟨?_, (hks X hX).2 M⟩⟩
    · rcases List.mem_cons.1 hk' with rfl | hk'
      · exact (hk X (h2.trans hX)).1
      · exact (hks X hX).1 k' hk'
    · dsimp only; rw [(hk X (h2.trans hX)).2 M]; exact embed_rel _ _ _ hw
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

/-- The callers' terms: each built in the table and related to its caller. -/
theorem callerTerms_made {c : Ty} (hc : c.isStructureFree T = true) {callers : List (c.den0 T)}
    {bks : B (List (Tm (L.sort c)))} (h : callerTerms (T := T) L hc callers = some bks) {st : TermTable} :
    Made st (bks st) fun X ks => (∀ k ∈ ks, k.Valid X) ∧
      ∀ M, Forall2 (fun x k => RelV (T := T) L c (Ty.up c hc x) (X.den M k.id)) callers ks := by
  unfold callerTerms at h
  obtain ⟨bs, hbs, rfl⟩ := map_some.1 h
  exact embedsMapM_made hc callers bs (mapM_forall2 hbs)

/-- A constructor term of an ADT's variant `v`, through its layout entry `F`: related to the variant built from values
related to its fields. -/
theorem found_ctor_made {i : Nat} {args : List Ty} (F : Found L (.adt i args))
    (v : Fin (TypeDecl.altsAt T i args).length) {fs : List (Σ s, Tm s)} {st : TermTable} (hfs : st.AllValid fs) :
    Made st (B.ctor F.d v.val fs st) fun X c => (F.term c).Valid X ∧ ∀ M
      (y : Ty.dens T ((TypeDecl.altsAt T i args).get v).tys),
      RelVs L ((TypeDecl.altsAt T i args).get v).tys y (X.dens M fs) →
      RelV L (.adt i args) (Adt.ofAlts (Alts.inj v y)) (X.den M (F.term c).id) :=
  (B.ctor_made hfs).mono fun X c _ h => ⟨by simp only [Found.term, Tm.ofFound]; exact h.1.cast _, fun M y hy =>
    (RelWith_adt L).2 ⟨F.d, F.n, F.h, by
      rw [Adt.toAlts_ofAlts]
      simp only [Found.term, Tm.ofFound, Tm.cast_id]
      erw [h.2 M]
      simpa [RelAlts] using relAlts_inj (L := L) F.d 0 v y _ hy⟩⟩

/-- What the constructor of a found type builds, in every table that keeps it. -/
theorem found_ctor_keeps {i : Nat} {args : List Ty} (F : Found L (.adt i args))
    (v : Fin (TypeDecl.altsAt T i args).length) {t : TermTable} (as : ArgsIn t) :
    (G.ctor F.d v.val as).Keeps fun X c => ∀ M (y : Ty.dens T ((TypeDecl.altsAt T i args).get v).tys),
      RelVs L ((TypeDecl.altsAt T i args).get v).tys y (X.dens M as.args) →
      RelV L (.adt i args) (Adt.ofAlts (Alts.inj v y)) (X.den M (F.term c.tm).id) := fun X hX M y hy =>
  (RelWith_adt L).2 ⟨F.d, F.n, F.h, by
    have hle := (G.ctor F.d v.val as).le.trans hX
    rw [Adt.toAlts_ofAlts]
    simp only [Found.term, Tm.ofFound, Tm.cast_id, TmIn.tm]
    erw [TmIn.den_at _ hX, Grown.val_den, G.ctor_den, ← TermTable.dens_le hle M as.valid]
    simpa [RelAlts] using relAlts_inj (L := L) F.d 0 v y _ hy⟩

variable (L) in
/-- A command's context: the state's data, the caller, the payload, the state's time and fresh counter. -/
def encodeContext {v : ServiceV T} {i : Ty} (C : Found L (Ty.commandContext v.data v.caller i)) {t : TermTable}
    (S : StateIn L v t) (sc : TmIn t (L.sort v.caller)) (si : TmIn t (L.sort i)) :
    Grown t (CodeIn L (Ty.commandContext v.data v.caller i)) :=
  (G.ctor C.d 0 ⟨[⟨_, S.val.data⟩, ⟨_, sc.tm⟩, ⟨_, si.tm⟩, ⟨_, S.val.now⟩, ⟨_, S.val.fresh⟩], fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact S.valid.1
      · exact sc.valid
      · exact si.valid
      · exact S.valid.2.1
      · exact S.valid.2.2.1⟩).bind fun _ c =>
  .pure ⟨Code.ofSorted _ (C.term c.tm), Code.Valid.ofSorted rfl (c.valid.cast _)⟩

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
  refine Grown.Keeps.bind (found_ctor_keeps (T := T) C ⟨0, by simp⟩ _) fun {t1} h1 c hc' => fun X hX => ?_
  dsimp only [Grown.pure]
  intro M s caller payload hd hn hf hsc hsi
  refine (rel_ofSorted _).2 ⟨(c.valid.le hX).cast _, ?_⟩
  erw [up_ctx hr hi hc hctx]
  exact (hc' X hX M _ ⟨_, _, rfl, hd, _, _, rfl, hsc, _, _, rfl, hsi, _, _, rfl,
    (RelWith_point L).2 hn, _, _, rfl, (RelWith_dsl L).2 hf, rfl⟩)

variable (L) in
/-- An own command's context: the state's data, the payload, the state's time and fresh counter. -/
def encodeOwnContext {v : ServiceV T} {i : Ty} (C : Found L (Ty.ownCommandContext v.data i)) {t : TermTable}
    (data : TmIn t (L.sort v.data)) (now fresh : TmIn t .int) (si : TmIn t (L.sort i)) :
    Grown t (CodeIn L (Ty.ownCommandContext v.data i)) :=
  (G.ctor C.d 0 ⟨[⟨_, data.tm⟩, ⟨_, si.tm⟩, ⟨_, now.tm⟩, ⟨_, fresh.tm⟩], fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact data.valid
      · exact si.valid
      · exact now.valid
      · exact fresh.valid⟩).bind fun _ c =>
  .pure ⟨Code.ofSorted _ (C.term c.tm), Code.Valid.ofSorted rfl (c.valid.cast _)⟩

theorem encodeOwnContext_keeps {v : ServiceV T} {i : Ty} (hr : v.data.isStructureFree T = true)
    (hi : i.isStructureFree T = true) (hctx : (Ty.ownCommandContext v.data i).isStructureFree T = true)
    (C : Found L (Ty.ownCommandContext v.data i)) {t : TermTable} (data : TmIn t (L.sort v.data))
    (now fresh : TmIn t .int) (si : TmIn t (L.sort i)) :
    (encodeOwnContext L C data now fresh si).Keeps fun X cx => ∀ M (s : State v) payload,
      RelV (T := T) L v.data (Ty.up _ hr s.data) (X.den M data.id) → X.den M now.id = .int s.now →
      X.den M fresh.id = .int (Int.ofNat s.fresh) → RelV (T := T) L i (Ty.up _ hi payload) (X.den M si.id) →
      Smt.Rel (T := T) M L X _ (Ty.up _ hctx (Step.ownCtx s s.data payload)) cx.val := by
  unfold encodeOwnContext
  refine Grown.Keeps.bind (found_ctor_keeps (T := T) C ⟨0, by simp⟩ _) fun {t1} h1 c hc' => fun X hX => ?_
  dsimp only [Grown.pure]
  intro M s payload hd hn hf hsi
  refine (rel_ofSorted _).2 ⟨(c.valid.le hX).cast _, ?_⟩
  erw [up_ownCtx hr hi hctx]
  exact (hc' X hX M _ ⟨_, _, rfl, hd, _, _, rfl, hsi, _, _, rfl,
    (RelWith_point L).2 hn, _, _, rfl, (RelWith_dsl L).2 hf, rfl⟩)

variable (L) in
/-- A query's context: the state's data, the caller, the payload and the state's time. -/
def encodeQueryContext {v : ServiceV T} {i : Ty} (C : Found L (Ty.queryContext v.data v.caller i)) {t : TermTable}
    (S : StateIn L v t) (sc : TmIn t (L.sort v.caller)) (si : TmIn t (L.sort i)) :
    Grown t (CodeIn L (Ty.queryContext v.data v.caller i)) :=
  (G.ctor C.d 0 ⟨[⟨_, S.val.data⟩, ⟨_, sc.tm⟩, ⟨_, si.tm⟩, ⟨_, S.val.now⟩], fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact S.valid.1
      · exact sc.valid
      · exact si.valid
      · exact S.valid.2.1⟩).bind fun _ c =>
  .pure ⟨Code.ofSorted _ (C.term c.tm), Code.Valid.ofSorted rfl (c.valid.cast _)⟩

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
  refine Grown.Keeps.bind (found_ctor_keeps (T := T) C ⟨0, by simp⟩ _) fun {t1} h1 c hc' => fun X hX => ?_
  dsimp only [Grown.pure]
  intro M s caller payload hd hn hsc hsi
  refine (rel_ofSorted _).2 ⟨(c.valid.le hX).cast _, ?_⟩
  erw [up_queryContext hr hi hc hctx]
  exact (hc' X hX M _ ⟨_, _, rfl, hd, _, _, rfl, hsc, _, _, rfl, hsi, _, _, rfl,
    (RelWith_point L).2 hn, rfl⟩)

variable (L) in
def encodeOwnQueryContext {v : ServiceV T} {i : Ty} (C : Found L (Ty.ownQueryContext v.data i)) {t : TermTable}
    (data : TmIn t (L.sort v.data)) (now : TmIn t .int) (si : TmIn t (L.sort i)) :
    Grown t (CodeIn L (Ty.ownQueryContext v.data i)) :=
  (G.ctor C.d 0 ⟨[⟨_, data.tm⟩, ⟨_, si.tm⟩, ⟨_, now.tm⟩], fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact data.valid
      · exact si.valid
      · exact now.valid⟩).bind fun _ c =>
  .pure ⟨Code.ofSorted _ (C.term c.tm), Code.Valid.ofSorted rfl (c.valid.cast _)⟩

theorem encodeOwnQueryContext_keeps {v : ServiceV T} {i : Ty} (hr : v.data.isStructureFree T = true)
    (hi : i.isStructureFree T = true) (hctx : (Ty.ownQueryContext v.data i).isStructureFree T = true)
    (C : Found L (Ty.ownQueryContext v.data i)) {t : TermTable} (data : TmIn t (L.sort v.data)) (now : TmIn t .int)
    (si : TmIn t (L.sort i)) :
    (encodeOwnQueryContext L C data now si).Keeps fun X cx => ∀ M (s : State v) payload,
      RelV (T := T) L v.data (Ty.up _ hr s.data) (X.den M data.id) → X.den M now.id = .int s.now →
      RelV (T := T) L i (Ty.up _ hi payload) (X.den M si.id) →
      Smt.Rel (T := T) M L X _ (Ty.up _ hctx (Step.ownQueryContext s s.data payload)) cx.val := by
  unfold encodeOwnQueryContext
  refine Grown.Keeps.bind (found_ctor_keeps (T := T) C ⟨0, by simp⟩ _) fun {t1} h1 c hc' => fun X hX => ?_
  dsimp only [Grown.pure]
  intro M s payload hd hn hsi
  refine (rel_ofSorted _).2 ⟨(c.valid.le hX).cast _, ?_⟩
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
    refine Grown.Keeps.bind (found_ctor_keeps (T := T) A ⟨0, by simp⟩ _) fun _ x hx => fun X hX M cx dat hc hrt => ?_
    dsimp only [Grown.pure]
    rw [rel_ofSorted (t := Ty.after d c i) (h := rfl), up_after hctx hd h]
    exact ⟨(x.valid.le hX).cast _, hx X hX M _ ⟨_, _, rfl, hc, _, _, rfl, hrt, rfl⟩⟩
  | own =>
    simp only [encodeAfter]
    refine Grown.Keeps.bind (found_ctor_keeps (T := T) A ⟨0, by simp⟩ _) fun _ x hx => fun X hX M cx dat hc hrt => ?_
    dsimp only [Grown.pure]
    rw [rel_ofSorted (t := Ty.ownAfter d i) (h := rfl), up_ownAfter hctx hd h]
    exact ⟨(x.valid.le hX).cast _, hx X hX M _ ⟨_, _, rfl, hc, _, _, rfl, hrt, rfl⟩⟩

theorem eqsMapM_made {c : Ty} (hc : c.isStructureFree T = true) {X0 : TermTable} {eq : EqT (L.sort c)}
    (heq : ∀ M, EqOk T M L X0 c eq) {K : TermTable} {sc : Tm (L.sort c)} : (callers : List (c.den0 T)) →
    (ks : List (Tm (L.sort c))) → (∀ k ∈ ks, k.Valid K) →
    (∀ M, Forall2 (fun x k => RelV (T := T) L c (Ty.up c hc x) (K.den M k.id)) callers ks) →
    {st : TermTable} → X0.Le st → K.Le st → sc.Valid st →
    Made st (ks.mapM (eq sc) st) fun X rs => (∀ r ∈ rs, r.Valid X) ∧ ∀ M caller,
      RelV (T := T) L c (Ty.up c hc caller) (X.den M sc.id) →
      (rs.any fun r => (X.den M r.id).toBool) = callers.any ((Ty.semWith Dsl.base T c).2 caller)
  | [], [], _, _, _, _, _, _ => by
    rw [List.mapM_nil]; exact Made.pure' fun _ _ => ⟨fun _ h => (nomatch h), fun _ _ _ => rfl⟩
  | x :: xs, k :: ks, hks, hrel, st, hX, hK, hsc => by
    rw [List.mapM_cons]
    have hk := (hks k List.mem_cons_self).le hK
    refine Made.bind' (Made.forall_models fun M => heq M st sc k hX hsc hk) fun r st1 h1 hr => ?_
    refine Made.bind' (eqsMapM_made hc heq xs ks (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk'))
      (fun M => (hrel M).2) (hX.trans h1) (hK.trans h1) (hsc.le h1)) fun rs st2 h2 hrs => Made.pure' fun X hX' =>
        ⟨fun r' hr' => ?_, fun M caller hcal => ?_⟩
    · rcases List.mem_cons.1 hr' with rfl | hr'
      · exact (hr X (h2.trans hX') SolverModel.arbitrary).1
      · exact (hrs X hX').1 r' hr'
    · have hkx : RelV (T := T) L c (Ty.up c hc x) (X.den M k.id) := by
        rw [den_le (hK.trans (h1.trans (h2.trans hX'))) M (hks k List.mem_cons_self).1]; exact (hrel M).1
      rw [List.any_cons, List.any_cons, (hr X (h2.trans hX') M).2 _ _ hcal hkx, (hrs X hX').2 M caller hcal,
        show Ty.deq T c (Ty.up c hc caller) (Ty.up c hc x) = _ from Ty.deq_up c hc caller x]
      rfl
  | [], _ :: _, _, h, _, _, _, _ => (h SolverModel.arbitrary).elim
  | _ :: _, [], _, h, _, _, _, _ => (h SolverModel.arbitrary).elim

variable (L) in
/-- A request's admission from outside, in place: whether the caller is one of `ks`, the rules at the payload, and
their condition. -/
def encodeAdmit {i c : Ty} (hi : i.isStructureFree T = true) {hit : i.termCoded = true}
    (hc : c.isStructureFree T = true) {X0 : TermTable} (eq : EqT (L.sort c)) (heq : ∀ M, EqOk T M L X0 c eq)
    {validates : List (RuleV T i)} (ac : RulesCode L i) (hac : RulesCode.Ok X0 validates ac)
    {callers : List (c.den0 T)} (ks : List (Tm (L.sort c))) (hks : ∀ k ∈ ks, k.Valid X0)
    (hrel : ∀ M, Forall2 (fun x k => RelV (T := T) L c (Ty.up c hc x) (X0.den M k.id)) callers ks)
    {t : TermTable} (hX : X0.Le t) (sc : TmIn t (L.sort c)) (si : TmIn t (L.sort i)) :
    Grown t (fun u => AdmitIn u × TmIn u .bool) :=
  (B.grown _ (RulesCode.apply_made hi hac hX (Code.Valid.ofSorted hit si.valid))).bind fun h1 rc =>
  (B.grown _ (eqsMapM_made hc heq callers ks hks hrel (hX.trans h1) (hX.trans h1) (sc.valid.le h1))).bind fun h2 rs =>
  (G.anyT rs.val (rs.holds _ (.refl _)).1).bind fun h3 r =>
  have hr := rc.holds _ (h2.trans h3)
  .pure (⟨⟨r.tm, rc.val.1⟩, r.valid, hr.2.1⟩, ⟨rc.val.2.id, hr.1⟩)

/-- A request's admission from outside: its callers' check is whether the caller is one of them, and its rules'
condition is exact for the rules' fittings at the payload and, where it holds, the rules reported broken are the
rules broken at the payload. -/
theorem encodeAdmit_keeps {i c : Ty} (hi : i.isStructureFree T = true) {hit : i.termCoded = true}
    (hc : c.isStructureFree T = true) {X0 : TermTable} (eq : EqT (L.sort c)) (heq : ∀ M, EqOk T M L X0 c eq)
    {validates : List (RuleV T i)} (ac : RulesCode L i) (hac : RulesCode.Ok X0 validates ac)
    {callers : List (c.den0 T)} (ks : List (Tm (L.sort c))) (hks : ∀ k ∈ ks, k.Valid X0)
    (hrel : ∀ M, Forall2 (fun x k => RelV (T := T) L c (Ty.up c hc x) (X0.den M k.id)) callers ks)
    {t : TermTable} (hX : X0.Le t) (sc : TmIn t (L.sort c)) (si : TmIn t (L.sort i)) :
    (encodeAdmit L hi (hit := hit) hc eq heq ac hac ks hks hrel hX sc si).Keeps fun X r =>
      (∀ M caller, RelV (T := T) L c (Ty.up c hc caller) (X.den M sc.id) →
        X.den M r.1.val.callerOk.id = .bool (callers.any ((Ty.semWith Dsl.base T c).2 caller))) ∧
      ∀ M, RuleV.fits L.count validates → ∀ payload, RelV (T := T) L i (Ty.up i hi payload) (X.den M si.id) →
        (X.Holds M r.2.tm ↔ RuleV.appFits L.count validates payload) ∧
        (X.Holds M r.2.tm → brokenIn X M r.1.val.rules = Step.broken (rulesAt validates payload)) := by
  unfold encodeAdmit
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t1} h1 rc hrc => ?_
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t2} h2 rs hrs => ?_
  refine Grown.Keeps.bind (G.anyT_keeps _ _) fun {t3} h3 r hr => fun X hX => ?_
  dsimp only [Grown.pure]
  refine ⟨fun M caller hcal => ?_, fun M hfits payload hpay => ?_⟩
  · erw [hr X hX M, (hrs X (h3.trans hX)).2 M caller hcal]
  · have hrel' : Smt.Rel (T := T) M L t i (Ty.up i hi payload) (Code.ofSorted i si.tm hit) :=
      (rel_ofSorted _).2 ⟨si.valid, by erw [← TermTable.den_le (h1.trans (h2.trans (h3.trans hX))) M si.valid.1]; exact hpay⟩
    exact (hrc X (h2.trans (h3.trans hX))).2.2 M hfits payload hrel'

variable (L) in
/-- An own request's admission, in place: its callers' check, which always holds, its rules at the payload, and their
condition. -/
def encodeOwnAdmit {i : Ty} (hi : i.isStructureFree T = true) {hit : i.termCoded = true} {X0 : TermTable}
    {validates : List (RuleV T i)} {ac : RulesCode L i} (hac : RulesCode.Ok X0 validates ac) {t : TermTable}
    (hX : X0.Le t) (si : TmIn t (L.sort i)) : Grown t (fun u => AdmitIn u × TmIn u .bool) :=
  (B.grown _ (RulesCode.apply_made hi hac hX (Code.Valid.ofSorted hit si.valid))).bind fun _ rc =>
  (G.lit true).bind fun h2 r =>
  have hrc := rc.holds _ h2
  .pure (⟨⟨r.tm, rc.val.1⟩, r.valid, hrc.2.1⟩, ⟨rc.val.2.id, hrc.1⟩)

/-- An own request's admission: its callers' check holds, and its rules are as `encodeAdmit_keeps` says. -/
theorem encodeOwnAdmit_keeps {i : Ty} (hi : i.isStructureFree T = true) {hit : i.termCoded = true} {X0 : TermTable}
    {validates : List (RuleV T i)} {ac : RulesCode L i} (hac : RulesCode.Ok X0 validates ac) {t : TermTable}
    (hX : X0.Le t) (si : TmIn t (L.sort i)) :
    (encodeOwnAdmit L hi (hit := hit) hac hX si).Keeps fun X a => (∀ M, X.den M a.1.val.callerOk.id = .bool true) ∧
      ∀ M, RuleV.fits L.count validates → ∀ payload, RelV (T := T) L i (Ty.up i hi payload) (X.den M si.id) →
        (X.Holds M a.2.tm ↔ RuleV.appFits L.count validates payload) ∧
        (X.Holds M a.2.tm → brokenIn X M a.1.val.rules = Step.broken (rulesAt validates payload)) := by
  unfold encodeOwnAdmit
  refine Grown.Keeps.bind (B.grown_keeps _ _) fun {t1} h1 rc hrc => ?_
  refine Grown.Keeps.bind (G.lit_keeps _) fun {t2} h2 r hr => fun X hX' => ?_
  dsimp only [Grown.pure]
  have l1 := h2.trans hX'
  refine ⟨hr X hX', fun M hfits payload hpay => ?_⟩
  have hrel' : Smt.Rel (T := T) M L t i (Ty.up i hi payload) (Code.ofSorted i si.tm hit) :=
    (rel_ofSorted _).2 ⟨si.valid, by erw [← TermTable.den_le (h1.trans l1) M si.valid.1]; exact hpay⟩
  exact (hrc X l1).2.2 M hfits payload hrel'

theorem rels2 {M : SolverModel} {X : TermTable} {a b : Ty} (ha : a.isStructureFree T = true)
    (hb : b.isStructureFree T = true) (h : (Ty.tuple [a, b]).isStructureFree T = true) {x : a.den0 T} {y : b.den0 T}
    {cx : Code L a} {cy : Code L b} (hx : Smt.Rel (T := T) M L X a (Ty.up a ha x) cx)
    (hy : Smt.Rel (T := T) M L X b (Ty.up b hb y) cy) :
    Smt.Rels (T := T) M L X [a, b] (Ty.up (.tuple [a, b]) h (x, y, ())) (cx, cy, ()) := by
  show Smt.Rel M L X _ (Ty.up (.tuple [a, b]) h (x, y, ())).1 cx ∧
    Smt.Rels M L X [b] (Ty.up (.tuple [a, b]) h (x, y, ())).2 (cy, ())
  erw [Ty.up_tuple _ _ _ ha (by simp [hb])]
  refine ⟨hx, ?_⟩
  show Smt.Rel M L X _ (Ty.up (.tuple [b]) (by simp [hb]) (y, ())).1 cy ∧ True
  erw [Ty.up_tuple _ _ _ hb rfl]; exact ⟨hy, trivial⟩

theorem holds_ite {X : TermTable} {M : SolverModel} {r c a b : Tm .bool}
    (h : X.den M r.id = if (X.den M c.id).toBool then X.den M a.id else X.den M b.id) :
    X.Holds M r ↔ (X.Holds M c → X.Holds M a) ∧ (¬ X.Holds M c → X.Holds M b) := by
  unfold Holds; rw [h]; split <;> simp_all

/-- A request is inadmissible where its callers' check or one of its rules fails. -/
theorem AdmitIn.inadmissible_keeps {t : TermTable} (a : AdmitIn t) :
    a.inadmissible.Keeps fun X r => ∀ M, (∃ b, X.den M r.id = .bool b) ∧
      (X.Holds M r.tm ↔ ¬ X.Holds M a.val.callerOk ∨ ¬ ∀ p ∈ a.val.rules, X.Holds M p.2) := by
  unfold AdmitIn.inadmissible
  refine Grown.Keeps.bind (G.not_holds _) fun h1 nc hnc => ?_
  refine Grown.Keeps.bind (G.allT_holds _ _) fun h2 al hal => ?_
  refine Grown.Keeps.bind (G.not_holds _) fun h3 nr hnr => fun X hX M => ?_
  have l3 := (G.or _ _).le.trans hX
  refine ⟨⟨_, G.or_keeps _ _ X hX M⟩, ?_⟩
  rw [G.or_holds _ _ X hX M, TmIn.lift_tm, hnc X (h2.trans (h3.trans l3)) M, TmIn.tm_mk, hnr X l3 M,
    hal X (h3.trans l3) M, List.forall_mem_map]

/-- The gate of a request's check `c` and its resolution's check `rest`: where the callers' check holds, `c` holds
and, where no rule is broken, `rest` holds. -/
theorem AdmitIn.gate_keeps {t : TermTable} (a : AdmitIn t) (c rest : TmIn t .bool) :
    (a.gate c rest).Keeps fun X g => ∀ M, (X.Holds M g.tm ↔
      (X.Holds M a.val.callerOk → X.Holds M c.tm ∧ (brokenIn X M a.val.rules = [] → X.Holds M rest.tm))) := by
  unfold AdmitIn.gate
  refine Grown.Keeps.bind (G.lit_holds _) fun {t1} h1 tt ht => ?_
  refine Grown.Keeps.bind (G.allT_holds _ _) fun {t2} h2 al hal => ?_
  refine Grown.Keeps.bind (Q' := fun X i => ∀ M, X.den M i.id = if (X.den M al.id).toBool then X.den M rest.id
    else X.den M tt.id) (fun X hX M => G.ite_den_at _ _ _ hX M) fun {t3} h3 i hi => ?_
  refine Grown.Keeps.bind (G.andT_holds _ _) fun {t4} h4 b hb => fun X hX M => ?_
  have l4 := (G.ite _ _ _).le.trans hX
  have htX : X.Holds M tt.tm := (ht X (h2.trans (h3.trans (h4.trans l4))) M).2 rfl
  refine (holds_ite (c := a.val.callerOk) (a := b.tm) (b := tt.tm) (G.ite_den_at _ _ _ hX M)).trans ?_
  rw [hb X l4 M, TmIn.lift_tm,
    holds_ite (r := i.tm) (c := al.tm) (a := rest.tm) (b := tt.tm) (hi X (h4.trans l4) M),
    hal X (h3.trans (h4.trans l4)) M, List.forall_mem_map, brokenIn_nil]
  simp only [htX, implies_true, and_true]

end

end Tazuna.Smt
