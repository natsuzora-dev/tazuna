import Tazuna.Smt.RuleCode
import Tazuna.Smt.State

namespace Tazuna.Smt

variable {T : Ir.TypeTable}

open Tazuna.Ir

namespace Term

def field (d k j : Nat) {s : SmtSort} : (a : Term s) → Option {x : Σ s', Term s' // sizeOf x.2 < sizeOf a}
  | .ctor d' k' args =>
    if d' = d ∧ k' = k then
      match hx : args[j]? with
      | some x => some ⟨x, by
          have h1 := List.sizeOf_lt_of_mem (List.mem_of_getElem? hx)
          have h2 : sizeOf x.2 < sizeOf x := by obtain ⟨_, _⟩ := x; simp only [Sigma.mk.sizeOf_spec]; omega
          simp only [Term.ctor.sizeOf_spec]; omega⟩
      | none => none
    else none
  | .shared _ b => (field d k j b).map fun x => ⟨x.1, by have := x.2; simp only [Term.shared.sizeOf_spec]; omega⟩
  | .sel d2 k2 j2 b => match field d2 k2 j2 b with
    | some y => (field d k j y.1.2).map fun x => ⟨x.1, by
        have := x.2; have := y.2; simp only [Term.sel.sizeOf_spec]; omega⟩
    | none => none
  | _ => none
termination_by a => sizeOf a
decreasing_by all_goals first | (simp only [Term.shared.sizeOf_spec]; omega) | (have := y.2; simp only [Term.sel.sizeOf_spec]; omega) | (simp only [Term.sel.sizeOf_spec]; omega)

theorem field_denote (M : SolverModel) (d k j : Nat) {s : SmtSort} : (a : Term s) →
    {x : {x : Σ s', Term s' // sizeOf x.2 < sizeOf a}} → a.field d k j = some x →
    ∃ vs, a.denote M = .ctor d k vs ∧ vs[j]? = some (x.1.2.denote M)
  | .ctor d' k' args, x, h => by
    simp only [field] at h
    split at h
    · rename_i hdk
      obtain ⟨rfl, rfl⟩ := hdk
      split at h
      · rename_i y hy
        cases h
        exact ⟨_, rfl, by simp [hy]⟩
      · cases h
    · cases h
  | .shared _ b, x, h => by
    simp only [field] at h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    simpa [Term.denote] using field_denote M d k j b hy
  | .sel d2 k2 j2 b, x, h => by
    simp only [field] at h
    split at h
    · rename_i y hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨vs, e1, e2⟩ := field_denote M d2 k2 j2 b hy
      obtain ⟨ws, e3, e4⟩ := field_denote M d k j y.1.2 hz
      refine ⟨ws, ?_, e4⟩
      simp [Term.denote, e1, e2, e3]
    · cases h
  | .var _, _, h | .int _, _, h | .str _, _, h | .bool _, _, h | .not _, _, h | .and _ _, _, h | .or _ _, _, h
  | .ite _ _ _, _, h | .eq _ _, _, h | .lt _ _, _, h | .le _ _, _, h | .add _ _, _, h | .sub _ _, _, h
  | .mul _ _, _, h | .div _ _, _, h | .mod _ _, _, h | .len _, _, h | .cat _ _, _, h | .slt _ _, _, h
  | .is _ _ _, _, h | .app _ _, _, h | .param _, _, h | .call _ _, _, h => by simp [field] at h
termination_by a => sizeOf a
decreasing_by
  all_goals
    try simp only [Term.shared.sizeOf_spec, Term.sel.sizeOf_spec]
    try have := y.2
    omega

mutual
def const? (ps : List (Option Val)) {s : SmtSort} : Term s → Option Val
  | .int n => some (.int n)
  | .str x => some (.str x)
  | .bool b => some (.bool b)
  | .not a => (a.const? ps).map fun w => .bool !w.toBool
  | .and a b => match a.const? ps, b.const? ps with
    | some x, some y => some (.bool (x.toBool && y.toBool))
    | some x, none => if x.toBool then none else some (.bool false)
    | none, some y => if y.toBool then none else some (.bool false)
    | none, none => none
  | .or a b => match a.const? ps, b.const? ps with
    | some x, some y => some (.bool (x.toBool || y.toBool))
    | some x, none => if x.toBool then some (.bool true) else none
    | none, some y => if y.toBool then some (.bool true) else none
    | none, none => none
  | .ite c a b => match c.const? ps with
    | some w => if w.toBool then a.const? ps else b.const? ps
    | none => match a.const? ps, b.const? ps with
      | some (.bool x), some (.bool y) => if x = y then some (.bool x) else none
      | _, _ => none
  | .ctor d k args => (consts? ps args).map (.ctor d k)
  | .sel d k j a => match a.field d k j with
    | some x => x.1.2.const? ps
    | none => none
  | .shared _ a => a.const? ps
  | .param i => (ps[i]?).join
  | .call b args => b.const? (constsOpt ps args)
  | .var _ | .eq _ _ | .lt _ _ | .le _ _ | .add _ _ | .sub _ _ | .mul _ _ | .div _ _ | .mod _ _ | .len _ | .cat _ _
  | .slt _ _ | .is _ _ _ | .app _ _ => none
termination_by t => sizeOf t
decreasing_by
  all_goals
    try simp only [Term.not.sizeOf_spec, Term.and.sizeOf_spec, Term.or.sizeOf_spec, Term.ite.sizeOf_spec, Term.ctor.sizeOf_spec, Term.sel.sizeOf_spec, Term.shared.sizeOf_spec, Term.call.sizeOf_spec]
    try have := x.2
    omega
def consts? (ps : List (Option Val)) : List (Σ s, Term s) → Option (List Val)
  | [] => some []
  | ⟨_, t⟩ :: ts => match t.const? ps with
    | some w => (consts? ps ts).map (w :: ·)
    | none => none
termination_by ts => sizeOf ts
decreasing_by all_goals simp only [List.cons.sizeOf_spec, Sigma.mk.sizeOf_spec]; omega
/-- The arguments' values where they are constants: what a call's body reads at its parameters. -/
def constsOpt (ps : List (Option Val)) : List (Σ s, Term s) → List (Option Val)
  | [] => []
  | ⟨_, t⟩ :: ts => t.const? ps :: constsOpt ps ts
termination_by ts => sizeOf ts
decreasing_by all_goals simp only [List.cons.sizeOf_spec, Sigma.mk.sizeOf_spec]; omega
end

mutual
theorem const?_denote (M : SolverModel) (ps : List (Option Val)) (hps : ∀ i v, ps[i]? = some (some v) → M.params i = v)
    {s : SmtSort} : (t : Term s) → {w : Val} → t.const? ps = some w → t.denote M = w
  | .int _, _, h | .str _, _, h | .bool _, _, h => by simp only [const?, Option.some.injEq] at h; subst h; rfl
  | .not a, _, h => by
    simp only [const?] at h
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [Term.denote, const?_denote M ps hps a hx]
  | .and a b, _, h => by
    simp only [const?] at h
    split at h
    · rename_i x y hx hy
      cases h; simp [Term.denote, const?_denote M ps hps a hx, const?_denote M ps hps b hy]
    · rename_i x hx _
      split at h
      · cases h
      · cases h; simp_all [Term.denote, const?_denote M ps hps a hx]
    · rename_i y _ hy
      split at h
      · cases h
      · cases h; simp_all [Term.denote, const?_denote M ps hps b hy]
    · cases h
  | .or a b, _, h => by
    simp only [const?] at h
    split at h
    · rename_i x y hx hy
      cases h; simp [Term.denote, const?_denote M ps hps a hx, const?_denote M ps hps b hy]
    · rename_i x hx _
      split at h
      · cases h; simp_all [Term.denote, const?_denote M ps hps a hx]
      · cases h
    · rename_i y _ hy
      split at h
      · cases h; simp_all [Term.denote, const?_denote M ps hps b hy]
      · cases h
    · cases h
  | .ite c a b, _, h => by
    simp only [const?] at h
    split at h
    · rename_i x hx
      simp only [Term.denote, const?_denote M ps hps c hx]
      split at h
      · simp_all [const?_denote M ps hps a h]
      · simp_all [const?_denote M ps hps b h]
    · split at h
      · rename_i x y hx hy
        split at h
        · cases h; simp only [Term.denote, const?_denote M ps hps a hx, const?_denote M ps hps b hy]; split <;> simp_all
        · cases h
      · cases h
  | .ctor d k args, _, h => by
    simp only [const?] at h
    obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [Term.denote, consts?_denote M ps hps args hws]
  | .sel d k j a, _, h => by
    simp only [const?] at h
    split at h
    · rename_i x hx
      obtain ⟨vs, e1, e2⟩ := field_denote M d k j a hx
      simp [Term.denote, e1, e2, const?_denote M ps hps x.1.2 h]
    · cases h
  | .shared _ a, _, h => by simp only [const?] at h; simp [Term.denote, const?_denote M ps hps a h]
  | .var _, _, h | .eq _ _, _, h | .lt _ _, _, h | .le _ _, _, h | .add _ _, _, h | .sub _ _, _, h | .mul _ _, _, h
  | .div _ _, _, h | .mod _ _, _, h | .len _, _, h | .cat _ _, _, h | .slt _ _, _, h | .is _ _ _, _, h
  | .app _ _, _, h => by simp [const?] at h
  | .param i, _, h => by
    simp only [const?, Option.join_eq_some_iff] at h
    exact hps i _ h
  | .call b args, _, h => by
    simp only [const?] at h
    simp only [Term.denote]
    exact const?_denote (M.at (Term.denotes M args)) (constsOpt ps args)
      (fun i v hv => SolverModel.at_params M (constsOpt_denote M ps hps args i v hv)) b h
termination_by t => sizeOf t
decreasing_by
  all_goals
    try simp only [Term.not.sizeOf_spec, Term.and.sizeOf_spec, Term.or.sizeOf_spec, Term.ite.sizeOf_spec, Term.ctor.sizeOf_spec, Term.sel.sizeOf_spec, Term.shared.sizeOf_spec, Term.call.sizeOf_spec]
    try have := x.2
    omega
theorem consts?_denote (M : SolverModel) (ps : List (Option Val)) (hps : ∀ i v, ps[i]? = some (some v) → M.params i = v) :
    (ts : List (Σ s, Term s)) → {ws : List Val} → consts? ps ts = some ws →
    ts.map (·.2.denote M) = ws
  | [], _, h => by simp only [consts?, Option.some.injEq] at h; subst h; rfl
  | ⟨_, t⟩ :: ts, _, h => by
    simp only [consts?] at h
    split at h
    · rename_i w hw
      obtain ⟨ws, hws, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [const?_denote M ps hps t hw, consts?_denote M ps hps ts hws]
    · cases h
termination_by ts => sizeOf ts
decreasing_by all_goals simp only [List.cons.sizeOf_spec, Sigma.mk.sizeOf_spec]; omega
theorem constsOpt_denote (M : SolverModel) (ps : List (Option Val)) (hps : ∀ i v, ps[i]? = some (some v) → M.params i = v) :
    (ts : List (Σ s, Term s)) → (i : Nat) → (v : Val) → (constsOpt ps ts)[i]? = some (some v) → (Term.denotes M ts)[i]? = some v
  | [], _, _, h => by simp [constsOpt] at h
  | ⟨_, t⟩ :: _, 0, _, h => by
    simp only [constsOpt, List.getElem?_cons_zero, Option.some.injEq] at h
    simp [Term.denotes, const?_denote M ps hps t h]
  | ⟨_, _⟩ :: ts, i + 1, v, h => by
    simp only [constsOpt, List.getElem?_cons_succ] at h
    simpa [Term.denotes] using constsOpt_denote M ps hps ts i v h
termination_by ts => sizeOf ts
decreasing_by all_goals simp only [List.cons.sizeOf_spec, Sigma.mk.sizeOf_spec]; omega
end

end Term

abbrev ConstCache := SharedMap (Option Val)

/-- The cache holds each shared term's constant with the parameters' constants `ps`. -/
abbrev ConstCache.Ok (ps : List (Option Val)) (c : ConstCache) : Prop := SharedMap.Ok (fun t v => v = t.2.const? ps) c

namespace Term

mutual
def constC (ps : List (Option Val)) {s : SmtSort} : Term s → ConstCache → Option Val × ConstCache
  | .shared h a, c => match c.find? h a with
    | some v => (v, c)
    | none => let r := a.constC ps c; (r.1, r.2.add h a r.1)
  | .int n, c => (some (.int n), c)
  | .str s, c => (some (.str s), c)
  | .bool b, c => (some (.bool b), c)
  | .not a, c => let r := a.constC ps c; (r.1.map fun w => .bool !w.toBool, r.2)
  | .and a b, c => let r := a.constC ps c; let s := b.constC ps r.2
    (match r.1, s.1 with
      | some x, some y => some (.bool (x.toBool && y.toBool))
      | some x, none => if x.toBool then none else some (.bool false)
      | none, some y => if y.toBool then none else some (.bool false)
      | none, none => none, s.2)
  | .or a b, c => let r := a.constC ps c; let s := b.constC ps r.2
    (match r.1, s.1 with
      | some x, some y => some (.bool (x.toBool || y.toBool))
      | some x, none => if x.toBool then some (.bool true) else none
      | none, some y => if y.toBool then some (.bool true) else none
      | none, none => none, s.2)
  | .ite b x y, c => let r := b.constC ps c
    match r.1 with
    | some w => if w.toBool then x.constC ps r.2 else y.constC ps r.2
    | none => let p := x.constC ps r.2; let q := y.constC ps p.2
      (match p.1, q.1 with
        | some (.bool u), some (.bool w) => if u = w then some (.bool u) else none
        | _, _ => none, q.2)
  | .ctor d k args, c => let r := constsC ps args c; (r.1.map (.ctor d k), r.2)
  | .sel d k j a, c => match a.field d k j with
    | some x => x.1.2.constC ps c
    | none => (none, c)
  | .param i, c => ((ps[i]?).join, c)
  | .call b args, c => let r := constsOptC ps args c; ((b.constC r.1 {}).1, r.2)
  | .var _, c | .eq _ _, c | .lt _ _, c | .le _ _, c | .add _ _, c | .sub _ _, c | .mul _ _, c | .div _ _, c
  | .mod _ _, c | .len _, c | .cat _ _, c | .slt _ _, c | .is _ _ _, c | .app _ _, c => (none, c)
termination_by t => sizeOf t
decreasing_by
  all_goals
    try simp only [Term.not.sizeOf_spec, Term.and.sizeOf_spec, Term.or.sizeOf_spec, Term.ite.sizeOf_spec, Term.ctor.sizeOf_spec, Term.sel.sizeOf_spec, Term.shared.sizeOf_spec, Term.call.sizeOf_spec]
    try have := x.2
    omega
def constsC (ps : List (Option Val)) : List (Σ s, Term s) → ConstCache → Option (List Val) × ConstCache
  | [], c => (some [], c)
  | ⟨_, t⟩ :: ts, c => let r := t.constC ps c
    match r.1 with
    | some w => let s := constsC ps ts r.2; (s.1.map (w :: ·), s.2)
    | none => (none, r.2)
termination_by ts => sizeOf ts
decreasing_by all_goals simp only [List.cons.sizeOf_spec, Sigma.mk.sizeOf_spec]; omega
def constsOptC (ps : List (Option Val)) : List (Σ s, Term s) → ConstCache → List (Option Val) × ConstCache
  | [], c => ([], c)
  | ⟨_, t⟩ :: ts, c => let r := t.constC ps c; let q := constsOptC ps ts r.2; (r.1 :: q.1, q.2)
termination_by ts => sizeOf ts
decreasing_by all_goals simp only [List.cons.sizeOf_spec, Sigma.mk.sizeOf_spec]; omega
end

mutual
theorem constC_ok (ps : List (Option Val)) {s : SmtSort} : (t : Term s) → (c : ConstCache) → c.Ok ps →
    (t.constC ps c).1 = t.const? ps ∧ (t.constC ps c).2.Ok ps
  | .shared h a, c, hc => by
    have ih := constC_ok ps a c hc
    unfold Term.constC
    split
    · rename_i v hf
      have e := SharedMap.find?_ok hc hf
      exact ⟨e.trans (by simp [const?]), hc⟩
    · refine ⟨by simp [const?, ih.1], ?_⟩
      exact SharedMap.add_ok ih.2 h ih.1
  | .int _, c, hc | .str _, c, hc | .bool _, c, hc => by simp [Term.constC, const?, hc]
  | .not a, c, hc => by
    have ih := constC_ok ps a c hc
    simp only [Term.constC, const?, ih.1]
    exact ⟨trivial, ih.2⟩
  | .and a b, c, hc | .or a b, c, hc => by
    have ha := constC_ok ps a c hc
    have hb := constC_ok ps b _ ha.2
    simp only [Term.constC, const?, ha.1, hb.1]
    exact ⟨trivial, hb.2⟩
  | .ite b x y, c, hc => by
    have hb := constC_ok ps b c hc
    simp only [Term.constC, const?, hb.1]
    cases b.const? ps with
    | none =>
      have hx := constC_ok ps x _ hb.2
      have hy := constC_ok ps y _ hx.2
      simp only [hx.1, hy.1]
      exact ⟨trivial, hy.2⟩
    | some w =>
      simp only
      split
      · exact constC_ok ps x _ hb.2
      · exact constC_ok ps y _ hb.2
  | .ctor d k args, c, hc => by
    have h := constsC_ok ps args c hc
    simp only [Term.constC, const?, h.1]
    exact ⟨trivial, h.2⟩
  | .sel d k j a, c, hc => by
    simp only [Term.constC, const?]
    cases a.field d k j with
    | none => exact ⟨rfl, hc⟩
    | some x => exact constC_ok ps x.1.2 c hc
  | .var _, c, hc | .eq _ _, c, hc | .lt _ _, c, hc | .le _ _, c, hc | .add _ _, c, hc | .sub _ _, c, hc
  | .mul _ _, c, hc | .div _ _, c, hc | .mod _ _, c, hc | .len _, c, hc | .cat _ _, c, hc | .slt _ _, c, hc
  | .is _ _ _, c, hc | .app _ _, c, hc => by simp [Term.constC, const?, hc]
  | .param _, c, hc => by simp [Term.constC, const?, hc]
  | .call b args, c, hc => by
    have ha := constsOptC_ok ps args c hc
    have hb := constC_ok (constsOpt ps args) b {} SharedMap.ok_empty
    simp only [Term.constC, const?, ha.1, hb.1]
    exact ⟨trivial, ha.2⟩
termination_by t => sizeOf t
decreasing_by
  all_goals
    try simp only [Term.not.sizeOf_spec, Term.and.sizeOf_spec, Term.or.sizeOf_spec, Term.ite.sizeOf_spec, Term.ctor.sizeOf_spec, Term.sel.sizeOf_spec, Term.shared.sizeOf_spec, Term.call.sizeOf_spec]
    try have := x.2
    omega
theorem constsC_ok (ps : List (Option Val)) : (ts : List (Σ s, Term s)) → (c : ConstCache) → c.Ok ps →
    (constsC ps ts c).1 = consts? ps ts ∧ (constsC ps ts c).2.Ok ps
  | [], c, hc => by simp [constsC, consts?, hc]
  | ⟨_, t⟩ :: ts, c, hc => by
    have ht := constC_ok ps t c hc
    simp only [constsC, consts?, ht.1]
    cases t.const? ps with
    | none => exact ⟨rfl, ht.2⟩
    | some w =>
      have hs := constsC_ok ps ts _ ht.2
      simp only [hs.1]
      exact ⟨trivial, hs.2⟩
termination_by ts => sizeOf ts
decreasing_by all_goals simp only [List.cons.sizeOf_spec, Sigma.mk.sizeOf_spec]; omega
theorem constsOptC_ok (ps : List (Option Val)) : (ts : List (Σ s, Term s)) → (c : ConstCache) → c.Ok ps →
    (constsOptC ps ts c).1 = constsOpt ps ts ∧ (constsOptC ps ts c).2.Ok ps
  | [], c, hc => by simp [constsOptC, constsOpt, hc]
  | ⟨_, t⟩ :: ts, c, hc => by
    have ht := constC_ok ps t c hc
    have hs := constsOptC_ok ps ts _ ht.2
    simp only [constsOptC, constsOpt, ht.1, hs.1]
    exact ⟨trivial, hs.2⟩
termination_by ts => sizeOf ts
decreasing_by all_goals simp only [List.cons.sizeOf_spec, Sigma.mk.sizeOf_spec]; omega
end

/-- Equal terms built apart are merged first: the cache finds a merged term by its pointer, and would compare two
copies as trees, twice as long with each level that holds two. -/
def constFast (ps : List (Option Val)) {s : SmtSort} (t : Term s) : Option Val :=
  ((ShareCommon.shareCommon' t).constC ps {}).1

@[csimp] theorem const?_eq_constFast : @Term.const? = @Term.constFast := by
  funext ps s t
  exact (constC_ok ps t {} SharedMap.ok_empty).1.symm

/-- It sits after `const?_eq_constFast` so its compiled code reads shared terms once. -/
def isFalse (t : Term .bool) : Bool := (t.const? []).map Val.toBool == some false

def falsesC : List (Term .bool) → ConstCache → List Bool
  | [], _ => []
  | t :: ts, c => let r := t.constC [] c; (r.1.map Val.toBool == some false) :: falsesC ts r.2

/-- `isFalse` of each term, the terms' shared parts read once for all of them (`falses_eq`): `isFalse` alone walks
every shared part again for each term. -/
def falses (ts : List (Term .bool)) : List Bool := falsesC (ShareCommon.shareCommon' ts) {}

theorem falsesC_eq : (ts : List (Term .bool)) → (c : ConstCache) → c.Ok [] → falsesC ts c = ts.map isFalse
  | [], _, _ => rfl
  | t :: ts, c, hc => by
    have h := constC_ok [] t c hc
    simp only [falsesC, List.map_cons, isFalse, h.1, falsesC_eq ts _ h.2]

theorem falses_eq (ts : List (Term .bool)) : falses ts = ts.map isFalse :=
  falsesC_eq ts {} SharedMap.ok_empty

theorem not_holds_of_isFalse (M : SolverModel) {t : Term .bool} (h : t.isFalse = true) : (t.denote M).toBool ≠ true := by
  unfold isFalse at h
  cases hw : t.const? [] with
  | none => simp [hw] at h
  | some w => simp_all [const?_denote M [] (fun _ _ h => by simp at h) t hw]

end Term

structure FoundColl (L : Layout) (T : TypeTable) (t : Ty) (items : List Ty) where
  d : Nat
  n : Nat
  dt : Nat
  h : collD L T t items = .ok (d, n, dt)

def FoundColl.of (L : Layout) (T : TypeTable) (t : Ty) (items : List Ty) : Except EncodeGaps (FoundColl L T t items) :=
  match h : collD L T t items with
  | .ok (d, n, dt) => .ok ⟨d, n, dt, h⟩
  | .error r => .error r

structure FoundDefault (L : Layout) (T : TypeTable) (t : Ty) where
  term : Term (L.sort t)
  h : defaultS L T t = some term

def FoundDefault.of (L : Layout) (T : TypeTable) (t : Ty) : Except EncodeGaps (FoundDefault L T t) :=
  match h : defaultS L T t with
  | some x => .ok ⟨x, h⟩
  | none => .error (lacks T t)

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

theorem FoundDefault.of_eq {L : Layout} {t : Ty} {x : Term (L.sort t)} (h : defaultT L T t = some x) :
    FoundDefault.of L T t = .ok ⟨x, by simp [defaultS, h]⟩ := by
  unfold FoundDefault.of
  split
  · rename_i h'
    simp only [defaultS, h, Option.some.injEq] at h'
    subst h'
    rfl
  · simp_all [defaultS]

section
variable (L : Layout)

def callerTerms {c : Ty} (hc : c.isStructureFree T = true) (callers : List (c.den0 T)) : Option (List (Term (L.sort c))) :=
  callers.mapM fun x => embedT (T := T) L c (Ty.up c hc x)

structure AdmitOut where
  callerOk : Term .bool
  rules : List (String × Term .bool)

abbrev AdmitOut.admitted (a : AdmitOut) : Term .bool := andT a.callerOk (allT (a.rules.map (·.2)))

abbrev AdmitOut.admittedAnd (a : AdmitOut) (rest : Term .bool) : Term .bool :=
  andT a.callerOk (andT (allT (a.rules.map (·.2))) rest)

abbrev AdmitOut.inadmissible (a : AdmitOut) : Term .bool := .or (.not a.callerOk) (.not (allT (a.rules.map (·.2))))

abbrev AdmitOut.gate (a : AdmitOut) (c rest : Term .bool) : Term .bool :=
  .ite a.callerOk (andT c (.ite (allT (a.rules.map (·.2))) rest tt)) tt

def encodeAdmit (T : TypeTable) {i c : Ty} (hi : i.termCoded = true) (eq : Defined (eqFn L T c))
    (validates : RulesCode L i) (callers : List (Term (L.sort c))) (caller : Term (L.sort c)) (payload : Term (L.sort i)) :
    AdmitOut × Term .bool :=
  let (rules, c1) := validates.apply (Code.ofSorted i payload hi)
  (⟨anyT (callers.map (eq.1 caller)), rules⟩, c1)

/-- An own request's admission: no callers list refuses it, so only its rules judge the payload. -/
def encodeOwnAdmit {i : Ty} (hi : i.termCoded = true) (validates : RulesCode L i) (payload : Term (L.sort i)) :
    AdmitOut × Term .bool :=
  let (rules, c1) := validates.apply (Code.ofSorted i payload hi)
  (⟨tt, rules⟩, c1)

def encodeContext {d i c : Ty} (C : Found L (Ty.commandContext d c i)) (data : Term (L.sort d)) (now : Term .int) (fresh : Term .int) (caller : Term (L.sort c)) (payload : Term (L.sort i)) :
    Code L (Ty.commandContext d c i) :=
  Code.ofSorted (Ty.commandContext d c i) (C.term (Term.share (.ctor C.d 0 [⟨_, data⟩, ⟨_, caller⟩, ⟨_, payload⟩, ⟨_, now⟩, ⟨_, fresh⟩])))

def encodeOwnContext {d i : Ty} (C : Found L (Ty.ownCommandContext d i)) (data : Term (L.sort d)) (now : Term .int) (fresh : Term .int) (payload : Term (L.sort i)) :
    Code L (Ty.ownCommandContext d i) :=
  Code.ofSorted (Ty.ownCommandContext d i) (C.term (Term.share (.ctor C.d 0 [⟨_, data⟩, ⟨_, payload⟩, ⟨_, now⟩, ⟨_, fresh⟩])))

def encodeAfter {d i : Ty} : {s : Side} → Found L (s.after d i) → Term (L.sort (s.commandContext d i)) →
    Term (L.sort d) → Code L (s.after d i)
  | .outside c, A, ctx, data => Code.ofSorted (Ty.after d c i) (A.term (Term.share (.ctor A.d 0 [⟨_, ctx⟩, ⟨_, data⟩])))
  | .own, A, ctx, data => Code.ofSorted (Ty.ownAfter d i) (A.term (Term.share (.ctor A.d 0 [⟨_, ctx⟩, ⟨_, data⟩])))

def encodeQueryContext {d i c : Ty} (C : Found L (Ty.queryContext d c i)) (data : Term (L.sort d)) (now : Term .int) (caller : Term (L.sort c)) (payload : Term (L.sort i)) :
    Code L (Ty.queryContext d c i) :=
  Code.ofSorted (Ty.queryContext d c i) (C.term (Term.share (.ctor C.d 0 [⟨_, data⟩, ⟨_, caller⟩, ⟨_, payload⟩, ⟨_, now⟩])))

def encodeOwnQueryContext {d i : Ty} (C : Found L (Ty.ownQueryContext d i)) (data : Term (L.sort d)) (now : Term .int) (payload : Term (L.sort i)) :
    Code L (Ty.ownQueryContext d i) :=
  Code.ofSorted (Ty.ownQueryContext d i) (C.term (Term.share (.ctor C.d 0 [⟨_, data⟩, ⟨_, payload⟩, ⟨_, now⟩])))

end

def AdmitOut.invalid (M : SolverModel) (o : AdmitOut) : Option Inadmissible :=
  if (o.callerOk.denote M).toBool then
    match brokenIn M o.rules with
    | [] => none
    | n :: ns => some (.rules (n :: ns))
  else some .callers

section
variable {M : SolverModel} {L : Layout}

theorem brokenIn_nil (rules : List (String × Term .bool)) :
    brokenIn M rules = [] ↔ (rules.map (·.2)).all (fun t => (t.denote M).toBool) = true := by
  induction rules with
  | nil => simp [brokenIn]
  | cons p rules ih =>
    obtain ⟨n, b⟩ := p
    simp only [brokenIn, List.filterMap_cons, List.map_cons, List.all_cons, Bool.and_eq_true] at ih ⊢
    split <;> simp_all

theorem allT_rules (rules : List (String × Term .bool)) :
    (allT (rules.map (·.2))).denote M = .bool (brokenIn M rules).isEmpty := by
  rw [allT_denote]
  congr 1
  cases h : brokenIn M rules with
  | nil => exact (brokenIn_nil rules).1 h
  | cons n ns =>
    have : ¬ (rules.map (·.2)).all (fun t => (t.denote M).toBool) = true := fun h' => by
      rw [(brokenIn_nil rules).2 h'] at h; cases h
    simpa using this

theorem toBool_allT_rules (rules : List (String × Term .bool)) :
    ((allT (rules.map (·.2))).denote M).toBool = decide (brokenIn M rules = []) := by
  rw [allT_rules]; cases brokenIn M rules <;> rfl

theorem callers_any {c : Ty} (hc : c.isStructureFree T = true) (ht : c.termCoded = true) {caller : c.den0 T}
    {sc : Term (L.sort c)} (hcc : Smt.Rel (T := T) M L c (Ty.up c hc caller) (Code.ofSorted c sc ht))
    {f : EqT (L.sort c)} (hf : eqFn L T c = .ok f) : (callers : List (c.den0 T)) → (ks : List (Term (L.sort c))) →
    callerTerms (T := T) L hc callers = some ks →
    (anyT (ks.map (f sc))).denote M = .bool (callers.any ((Ty.semWith Dsl.base T c).2 caller))
  | [], ks, hk => by
    simp only [callerTerms, List.mapM_nil, Option.pure_def, Option.some.injEq] at hk; subst hk; rfl
  | x :: xs, ks, hk => by
    simp only [callerTerms, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hk
    obtain ⟨k, hk1, ks', hks, rfl⟩ := hk
    obtain ⟨w, hw, hkw⟩ := embedT_denote hk1 M
    have hxk : Smt.Rel M L c (Ty.up c hc x) (Code.ofSorted c k ht) :=
      (rel_ofSorted _).2 (by rw [hkw]; exact embed_rel _ _ _ hw)
    have heq := eqCode_rel hcc hxk (eqCode_ofSorted L hf ht sc k)
    rw [show Ty.deq T c (Ty.up c hc caller) (Ty.up c hc x) = _ from Ty.deq_up c hc caller x] at heq
    have ih := callers_any hc ht hcc hf xs ks' hks
    simp only [List.map_cons, anyT, Term.denote, heq, ih, Val.toBool, List.any_cons]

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

theorem Found.ctorOf {i : Nat} {args : List Ty} (O : Found L (.adt i args)) (k : Nat)
    (fs : List (Σ s, Term s)) : Smt.ctorOf L T (.adt i args) k fs = .ok (O.term (.ctor O.d k fs)) := by
  simp only [Smt.ctorOf, adtCtor]
  split
  · rename_i d n h; rw [O.h] at h; cases h; rfl
  · rename_i h; rw [O.h] at h; cases h

theorem admit_rel {v : ServiceV T} {i : Ty} (hi : i.isStructureFree T = true) {hit : i.termCoded = true}
    (hc : v.caller.isStructureFree T = true) (hct : v.caller.termCoded = true)
    (validates : List (RuleV T i)) {ac : RulesCode L i} (hac : RulesCode.Rel M L validates ac) (callers : List (v.caller.den0 T)) {ks : List (Term (L.sort v.caller))}
    (hks : callerTerms (T := T) L hc callers = some ks) (caller : v.caller.den0 T) (payload : i.den0 T)
    {sc : Term (L.sort v.caller)} {si : Term (L.sort i)}
    (hsc : RelV (T := T) L v.caller (Ty.up _ hc caller) (sc.denote M)) (hsi : RelV (T := T) L i (Ty.up _ hi payload) (si.denote M))
    {a : AdmitOut} {c1 : Term .bool}
    {eq : Defined (eqFn L T v.caller)} (henc : encodeAdmit (c := v.caller) L T hit eq ac ks sc si = (a, c1)) :
    a.callerOk.denote M = .bool (callers.any ((Ty.semWith Dsl.base T v.caller).2 caller)) ∧
      (Holds M c1 → brokenIn M a.rules = Step.broken (rulesAt validates payload)) := by
  simp only [encodeAdmit] at henc
  generalize h4 : ac.apply _ = rc at henc
  obtain ⟨rules, c1'⟩ := rc
  cases henc
  have hcc0 : Smt.Rel M L v.caller (Ty.up _ hc caller) (Code.ofSorted _ sc hct) := (rel_ofSorted _).2 hsc
  refine ⟨callers_any hc hct hcc0 eq.2 callers ks hks, fun hc1 => ?_⟩
  have hic : Smt.Rel M L _ (Ty.up _ hi payload) (Code.ofSorted i si hit) := (rel_ofSorted _).2 hsi
  exact RulesCode.apply_broken hi payload hic hac h4 hc1

theorem ownAdmit_rel {i : Ty} (hi : i.isStructureFree T = true) {hit : i.termCoded = true}
    (validates : List (RuleV T i)) {ac : RulesCode L i} (hac : RulesCode.Rel M L validates ac) (payload : i.den0 T)
    {si : Term (L.sort i)} (hsi : RelV (T := T) L i (Ty.up _ hi payload) (si.denote M))
    {a : AdmitOut} {c1 : Term .bool} (henc : encodeOwnAdmit L hit ac si = (a, c1)) :
    a.callerOk = tt ∧ (Holds M c1 → brokenIn M a.rules = Step.broken (rulesAt validates payload)) := by
  simp only [encodeOwnAdmit] at henc
  generalize h4 : ac.apply _ = rc at henc
  obtain ⟨rules, c1'⟩ := rc
  cases henc
  refine ⟨rfl, fun hc1 => ?_⟩
  have hic : Smt.Rel M L _ (Ty.up _ hi payload) (Code.ofSorted i si hit) := (rel_ofSorted _).2 hsi
  exact RulesCode.apply_broken hi payload hic hac h4 hc1

theorem commandContext_rel {v : ServiceV T} {i : Ty} (hr : v.data.isStructureFree T = true) (hi : i.isStructureFree T = true)
    (hc : v.caller.isStructureFree T = true) (hctx : (Ty.commandContext v.data v.caller i).isStructureFree T = true) (s : State v)
    (caller : v.caller.den0 T) (payload : i.den0 T) {data : Term (L.sort v.data)} {now : Term .int} {fresh : Term .int} {sc : Term (L.sort v.caller)} {si : Term (L.sort i)}
    (hdata : RelV (T := T) L v.data (Ty.up _ hr s.data) (data.denote M))
    (hnow : now.denote M = .int s.now) (hfresh : fresh.denote M = .int (Int.ofNat s.fresh))
    (hsc : RelV (T := T) L v.caller (Ty.up _ hc caller) (sc.denote M)) (hsi : RelV (T := T) L i (Ty.up _ hi payload) (si.denote M))
    (C : Found L (Ty.commandContext v.data v.caller i)) :
    Smt.Rel (T := T) M L _ (Ty.up _ hctx (Step.ctx s s.data caller payload)) (encodeContext L C data now fresh sc si) := by
  have hctxT := ctorOf_rel (L := L) (M := M) 
    ⟨0, by simp⟩ _ _ (C.ctorOf 0 [⟨_, data⟩, ⟨_, sc⟩, ⟨_, si⟩, ⟨_, now⟩, ⟨_, fresh⟩])
    (Ty.up _ hr s.data, Ty.up _ hc caller, Ty.up _ hi payload, s.now, s.fresh, ())
    ⟨_, _, rfl, hdata, _, _, rfl, hsc, _, _, rfl, hsi, _, _, rfl, (RelWith_point L).2 hnow, _, _, rfl,
      (RelWith_dsl L).2 hfresh, rfl⟩
  erw [Found.denote_term] at hctxT
  refine (rel_ofSorted _).2 ?_
  erw [Found.denote_term, Term.denote_share, up_ctx hr hi hc hctx]
  exact hctxT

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

theorem ownCommandContext_rel {v : ServiceV T} {i : Ty} (hr : v.data.isStructureFree T = true) (hi : i.isStructureFree T = true)
    (hctx : (Ty.ownCommandContext v.data i).isStructureFree T = true) (s : State v)
    (payload : i.den0 T) {data : Term (L.sort v.data)} {now : Term .int} {fresh : Term .int} {si : Term (L.sort i)}
    (hdata : RelV (T := T) L v.data (Ty.up _ hr s.data) (data.denote M))
    (hnow : now.denote M = .int s.now) (hfresh : fresh.denote M = .int (Int.ofNat s.fresh))
    (hsi : RelV (T := T) L i (Ty.up _ hi payload) (si.denote M))
    (C : Found L (Ty.ownCommandContext v.data i)) :
    Smt.Rel (T := T) M L _ (Ty.up _ hctx (Step.ownCtx s s.data payload)) (encodeOwnContext L C data now fresh si) := by
  have hctxT := ctorOf_rel (L := L) (M := M) 
    ⟨0, by simp⟩ _ _ (C.ctorOf 0 [⟨_, data⟩, ⟨_, si⟩, ⟨_, now⟩, ⟨_, fresh⟩])
    (Ty.up _ hr s.data, Ty.up _ hi payload, s.now, s.fresh, ())
    ⟨_, _, rfl, hdata, _, _, rfl, hsi, _, _, rfl, (RelWith_point L).2 hnow, _, _, rfl, (RelWith_dsl L).2 hfresh, rfl⟩
  erw [Found.denote_term] at hctxT
  refine (rel_ofSorted _).2 ?_
  erw [Found.denote_term, Term.denote_share, up_ownCtx hr hi hctx]
  exact hctxT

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

theorem encodeAfter_rel {d i : Ty} {s : Side} (hctx : (s.commandContext d i).isStructureFree T = true) (hd : d.isStructureFree T = true)
    (h : (s.after d i).isStructureFree T = true) (A : Found L (s.after d i)) {cx : (s.commandContext d i).den0 T}
    {data : d.den0 T} {ct : Term (L.sort (s.commandContext d i))} {rt : Term (L.sort d)}
    (hc : RelV (T := T) L _ (Ty.up _ hctx cx) (ct.denote M)) (hrt : RelV (T := T) L d (Ty.up _ hd data) (rt.denote M)) :
    Smt.Rel (T := T) M L _ (Ty.up _ h (Step.afterCtx cx data)) (encodeAfter L A ct rt) := by
  cases s with
  | outside c =>
    have hT := ctorOf_rel (L := L) (M := M)
      ⟨0, by simp⟩ _ _
      (A.ctorOf 0 [⟨_, ct⟩, ⟨_, rt⟩]) (Ty.up _ hctx cx, Ty.up _ hd data, ()) ⟨_, _, rfl, hc, _, _, rfl, hrt, rfl⟩
    erw [Found.denote_term] at hT
    refine (rel_ofSorted (t := Ty.after d c i) (h := rfl) _).2 ?_
    erw [Found.denote_term, Term.denote_share, up_after hctx hd h]
    exact hT
  | own =>
    have hT := ctorOf_rel (L := L) (M := M)
      ⟨0, by simp⟩ _ _
      (A.ctorOf 0 [⟨_, ct⟩, ⟨_, rt⟩]) (Ty.up _ hctx cx, Ty.up _ hd data, ()) ⟨_, _, rfl, hc, _, _, rfl, hrt, rfl⟩
    erw [Found.denote_term] at hT
    refine (rel_ofSorted (t := Ty.ownAfter d i) (h := rfl) _).2 ?_
    erw [Found.denote_term, Term.denote_share, up_ownAfter hctx hd h]
    exact hT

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

theorem ownQueryContext_rel {v : ServiceV T} {i : Ty} (hr : v.data.isStructureFree T = true) (hi : i.isStructureFree T = true)
    (hctx : (Ty.ownQueryContext v.data i).isStructureFree T = true) (s : State v)
    (payload : i.den0 T) {data : Term (L.sort v.data)} {now : Term .int} {si : Term (L.sort i)}
    (hdata : RelV (T := T) L v.data (Ty.up _ hr s.data) (data.denote M)) (hnow : now.denote M = .int s.now)
    (hsi : RelV (T := T) L i (Ty.up _ hi payload) (si.denote M))
    (C : Found L (Ty.ownQueryContext v.data i)) :
    Smt.Rel (T := T) M L _ (Ty.up _ hctx (Step.ownQueryContext s s.data payload)) (encodeOwnQueryContext L C data now si) := by
  have hctxT := ctorOf_rel (L := L) (M := M) 
    ⟨0, by simp⟩ _ _ (C.ctorOf 0 [⟨_, data⟩, ⟨_, si⟩, ⟨_, now⟩])
    (Ty.up _ hr s.data, Ty.up _ hi payload, s.now, ())
    ⟨_, _, rfl, hdata, _, _, rfl, hsi, _, _, rfl, (RelWith_point L).2 hnow, rfl⟩
  erw [Found.denote_term] at hctxT
  refine (rel_ofSorted _).2 ?_
  erw [Found.denote_term, Term.denote_share, up_ownQueryContext hr hi hctx]
  exact hctxT

theorem queryContext_rel {v : ServiceV T} {i : Ty} (hr : v.data.isStructureFree T = true) (hi : i.isStructureFree T = true)
    (hc : v.caller.isStructureFree T = true) (hctx : (Ty.queryContext v.data v.caller i).isStructureFree T = true) (s : State v)
    (caller : v.caller.den0 T) (payload : i.den0 T) {data : Term (L.sort v.data)} {now : Term .int} {sc : Term (L.sort v.caller)} {si : Term (L.sort i)}
    (hdata : RelV (T := T) L v.data (Ty.up _ hr s.data) (data.denote M)) (hnow : now.denote M = .int s.now)
    (hsc : RelV (T := T) L v.caller (Ty.up _ hc caller) (sc.denote M)) (hsi : RelV (T := T) L i (Ty.up _ hi payload) (si.denote M))
    (C : Found L (Ty.queryContext v.data v.caller i)) :
    Smt.Rel (T := T) M L _ (Ty.up _ hctx (Step.queryContext s s.data caller payload)) (encodeQueryContext L C data now sc si) := by
  have hctxT := ctorOf_rel (L := L) (M := M) 
    ⟨0, by simp⟩ _ _ (C.ctorOf 0 [⟨_, data⟩, ⟨_, sc⟩, ⟨_, si⟩, ⟨_, now⟩])
    (Ty.up _ hr s.data, Ty.up _ hc caller, Ty.up _ hi payload, s.now, ())
    ⟨_, _, rfl, hdata, _, _, rfl, hsc, _, _, rfl, hsi, _, _, rfl, (RelWith_point L).2 hnow, rfl⟩
  erw [Found.denote_term] at hctxT
  refine (rel_ofSorted _).2 ?_
  erw [Found.denote_term, Term.denote_share, up_queryContext hr hi hc hctx]
  exact hctxT

end

section
variable {M : SolverModel} {L : Layout}

theorem up_app2 {a e r : Ty} (ha : a.isStructureFree T = true) (he : e.isStructureFree T = true) (hr : r.isStructureFree T = true)
    (h : (Ty.fn [a, e] r).isStructureFree T = true) (g : (Ty.fn [a, e] r).den0 T) (x : a.den0 T) (ev : e.den0 T) :
    (Ty.up (T := T) _ h g) (Ty.up a ha x, Ty.up e he ev, ()) = Ty.up r hr (g (x, ev, ())) := by
  have hargs : (Ty.tuple [a, e]).isStructureFree T = true := by simp [ha, he]
  have := Ty.up_fn (T := T) [a, e] r h hargs hr g (x, ev, ())
  erw [Ty.up_tuple _ _ _ ha (by simp [he]), Ty.up_tuple _ _ _ he rfl] at this
  exact this

theorem rels2 {a b : Ty} (ha : a.isStructureFree T = true) (hb : b.isStructureFree T = true) (h : (Ty.tuple [a, b]).isStructureFree T = true)
    {x : a.den0 T} {y : b.den0 T} {cx : Code L a} {cy : Code L b} (hx : Smt.Rel (T := T) M L a (Ty.up a ha x) cx)
    (hy : Smt.Rel (T := T) M L b (Ty.up b hb y) cy) : Smt.Rels (T := T) M L [a, b] (Ty.up (.tuple [a, b]) h (x, y, ())) (cx, cy, ()) := by
  show Smt.Rel M L _ (Ty.up (.tuple [a, b]) h (x, y, ())).1 cx ∧
    Smt.Rels M L [b] (Ty.up (.tuple [a, b]) h (x, y, ())).2 (cy, ())
  erw [Ty.up_tuple _ _ _ ha (by simp [hb])]
  refine ⟨hx, ?_⟩
  show Smt.Rel M L _ (Ty.up (.tuple [b]) (by simp [hb]) (y, ())).1 cy ∧ True
  erw [Ty.up_tuple _ _ _ hb rfl]; exact ⟨hy, trivial⟩

theorem ownAdmit_exact {i : Ty} (hi : i.isStructureFree T = true) {hit : i.termCoded = true}
    (validates : List (RuleV T i))
    {ac : RulesCode L i} {ca : Term .bool} (hcode : RuleV.codes L hit validates = .ok (ac, ca)) (hca : Holds M ca)
    (payload : i.den0 T) {si : Term (L.sort i)} (hsi : RelV (T := T) L i (Ty.up _ hi payload) (si.denote M))
    {a : AdmitOut} {c1 : Term .bool} (henc : encodeOwnAdmit L hit ac si = (a, c1)) :
    Holds M c1 ↔ RuleV.appFits L.count validates payload := by
  simp only [encodeOwnAdmit] at henc
  generalize h4 : ac.apply _ = rc at henc
  obtain ⟨rules, c1'⟩ := rc
  cases henc
  have h3 : Code.ofSorted? (L := L) i si = some (Code.ofSorted i si hit) := Code.ofSorted?_some
  have hic : Smt.Rel M L _ (Ty.up _ hi payload) (Code.ofSorted i si hit) := (rel_ofSorted _).2 hsi
  exact RulesCode.apply_exact hi (ofSorted_notFn h3) payload hic hcode hca h4

theorem admit_exact {i c : Ty} (hi : i.isStructureFree T = true) {hit : i.termCoded = true} {eq : Defined (eqFn L T c)}
    (validates : List (RuleV T i))
    {ac : RulesCode L i} {ca : Term .bool} (hcode : RuleV.codes L hit validates = .ok (ac, ca)) (hca : Holds M ca)
    {ks : List (Term (L.sort c))} (payload : i.den0 T) {sc : Term (L.sort c)} {si : Term (L.sort i)} (hsi : RelV (T := T) L i (Ty.up _ hi payload) (si.denote M))
    {a : AdmitOut} {c1 : Term .bool} (henc : encodeAdmit (c := c) L T hit eq ac ks sc si = (a, c1)) :
    Holds M c1 ↔ RuleV.appFits L.count validates payload := by
  simp only [encodeAdmit] at henc
  generalize h4 : ac.apply _ = rc at henc
  obtain ⟨rules, c1'⟩ := rc
  cases henc
  have h3 : Code.ofSorted? (L := L) i si = some (Code.ofSorted i si hit) := Code.ofSorted?_some
  have hic : Smt.Rel M L _ (Ty.up _ hi payload) (Code.ofSorted i si hit) := (rel_ofSorted _).2 hsi
  exact RulesCode.apply_exact hi (ofSorted_notFn h3) payload hic hcode hca h4

end

end Tazuna.Smt
