import Tazuna.Smt.Encode

/-! The relations `encode_agrees` is stated with: a Lean value and an SMT value (`RelV`, and `RelD` for stored
data), and a value and its code (`Rel`). The lemmas here are the ones every case of the proof reads: moving data up
and down, terms and shared terms, and `HoldsRaw`. -/

namespace Tazuna.Smt

open Tazuna.Ir

section
variable (M : Model) (L : Layout)

/-- A condition holds in the model. -/
def HoldsRaw (c : Term) : Prop := (c.denote M).toBool = true

/-- A condition holds in the model. -/
def Holds (c : TTerm .bool) : Prop := (c.raw.denote M).toBool = true

/-- An id as a value of its datatype `d`: a fresh one by its step's counter and label, an outside one by its name. -/
def idVal (d : Nat) : IdV → Val
  | .fresh s i => .ctor d 0 [.int s, .str i]
  | .named s => .ctor d 1 [.str s]

mutual
/-- A value of a type whose structure types mean `D`, and the SMT value that codes it; `dsl` relates the structure
types' values. -/
def RelWith (D : Dsl → List Ty → Carrier) (dsl : (k : Dsl) → (a : List Ty) → (D k a).1 → Val → Prop) :
    (t : Ty) → (Ty.semWith D t).1 → Val → Prop
  | .int, x, v | .span, x, v => v = .int x
  | .str, x, v => v = .str (x : Str)
  | .point _, x, v => v = .int x
  | .id, x, v => ∃ d n, L.find? .id = some (d, n) ∧ v = idVal d x
  | .bool, x, v => v = .bool x
  | .adt i a vs, x, v => ∃ d n, L.find? (.adt i a vs) = some (d, n) ∧ RelWithAlts D dsl d 0 vs x v
  | .tuple ts, x, v => ∃ d n vals, L.find? (.tuple ts) = some (d, n) ∧ v = .ctor d 0 vals ∧ RelWiths D dsl ts x vals
  /- The slots hold the bag's items in some order. -/
  | .bag t, xs, v => ∃ d n dt sv, L.coll? (.bag t) [t] = some (d, n, dt) ∧ sv.length = n ∧ v = slotsVal d dt sv ∧ (∀ p ∈ sv, p.2.length = 1) ∧
      ∃ ys : List (Ty.semWith D t).1, ys.Perm xs ∧ Holds2 (fun y vs => ∃ z, vs = [z] ∧ RelWith D dsl t y z) ys sv
  | .table k w, x, v => ∃ d n dt sv, L.coll? (.table k w) [k, w] = some (d, n, dt) ∧ sv.length = n ∧ v = slotsVal d dt sv ∧
      (∀ p ∈ sv, p.2.length = 2) ∧ ∃ ys : List ((Ty.semWith D k).1 × (Ty.semWith D w).1), ys.Perm x.1 ∧
        Holds2 (fun e vs => ∃ zk zv, vs = [zk, zv] ∧ RelWith D dsl k e.1 zk ∧ RelWith D dsl w e.2 zv) ys sv
  /- The occupied slots hold the list's items in order. -/
  | .list t, xs, v => ∃ d n dt sv, L.coll? (.list t) [t] = some (d, n, dt) ∧ sv.length = n ∧ v = slotsVal d dt sv ∧ (∀ p ∈ sv, p.2.length = 1) ∧
      Holds2 (fun y vs => ∃ z, vs = [z] ∧ RelWith D dsl t y z) xs sv
  | .dsl k a, x, v => dsl k a x v
  | .fn .., _, _ | .param _, _, _ => False
def RelWiths (D : Dsl → List Ty → Carrier) (dsl : (k : Dsl) → (a : List Ty) → (D k a).1 → Val → Prop) :
    (ts : List Ty) → (Ty.semsWith D ts).1 → List Val → Prop
  | [], _, vals => vals = []
  | t :: ts, (x, xs), vals => ∃ v vs, vals = v :: vs ∧ RelWith D dsl t x v ∧ RelWiths D dsl ts xs vs
/-- The value is constructor `k + j` of datatype `d` when it is the `j`-th variant of `vs`. -/
def RelWithAlts (D : Dsl → List Ty → Carrier) (dsl : (k : Dsl) → (a : List Ty) → (D k a).1 → Val → Prop) (d : Nat) :
    (k : Nat) → (vs : List (List Ty)) → (Ty.semAltsWith D vs).1 → Val → Prop
  | k, fs :: _, .inl x, v => ∃ vals, v = .ctor d k vals ∧ RelWiths D dsl fs x vals
  | k, _ :: vs, .inr y, v => RelWithAlts D dsl d (k + 1) vs y v
end

/-- Among stored data the one structure type with a value is a fresh-id source: the step's counter. -/
def RelDsl.base : (k : Dsl) → (a : List Ty) → (Dsl.base k a).1 → Val → Prop
  | .fresh, _, x, v => v = .int (Int.ofNat x)
  | _, _, _, _ => False

/-- A data value as the step holds it (`Ty.den0`) and the SMT value that codes it: `RelV` for the data a structure
value holds, such as an effect's input and the values its kept functions captured. -/
abbrev RelD : (t : Ty) → t.den0 → Val → Prop := RelWith L Dsl.base RelDsl.base
abbrev RelDs : (ts : List Ty) → (Ty.semsWith Dsl.base ts).1 → List Val → Prop := RelWiths L Dsl.base RelDsl.base
abbrev RelDAlts (d : Nat) : (k : Nat) → (vs : List (List Ty)) → (Ty.semAltsWith Dsl.base vs).1 → Val → Prop :=
  RelWithAlts L Dsl.base RelDsl.base d

/-- The captured values of a kept function: a tuple of their codes. -/
def CapRel {t : Ty} (f : Fun t) (v : Val) : Prop :=
  ∃ d n vals, L.find? (.tuple f.Γ) = some (d, n) ∧ v = .ctor d 0 vals ∧ RelDs L f.Γ f.env vals

/-- A request of the kind `key` and its variant's fields: the same request, with its input and each kept function's
captured values coded by the fields, and its kept functions written at the kind's sites. -/
def EffectKey.Holds {e : Ty} (key : EffectKey) (r : RequestV e) (vals : List Val) : Prop :=
  r.name = key.name ∧ r.input = key.input ∧ r.output = key.output ∧
    r.rejection = key.rejection ∧ r.onAnswer.source.site = key.answer.site ∧ r.onAnswer.Γ = key.answer.Γ ∧
    ∃ vi ve va, vals = [vi, ve, va] ∧ RelD L r.input r.value vi ∧ CapRel L r.onAnswer va ∧
    match r.ensures.get?, key.ensures.get? with
    | none, none => ∃ d n, L.find? (.tuple []) = some (d, n) ∧ ve = .ctor d 0 []
    | some f, some sk => f.source.site = sk.site ∧ f.Γ = sk.Γ ∧ CapRel L f ve
    | _, _ => False

/-- An own effect of the own kind `key` and its variant's fields: the same command or query, with its input and its
`on_answer`'s captured values coded by the fields, and its `on_answer` written at the kind's site. -/
def _root_.Tazuna.Ir.OwnKey.Holds {e : Ty} : OwnKey → OwnEffectV e → List Val → Prop
  | .command _ name c i j a, .command name' c' i' j' value onAnswer, vals =>
      name' = name ∧ c' = c ∧ i' = i ∧ j' = j ∧ onAnswer.source.site = a.site ∧ onAnswer.Γ = a.Γ ∧
      ∃ vi va, vals = [vi, va] ∧ RelD L i' value vi ∧ CapRel L onAnswer va
  | .query _ name c i o a, .query name' c' i' o' value onAnswer, vals =>
      name' = name ∧ c' = c ∧ i' = i ∧ o' = o ∧ onAnswer.source.site = a.site ∧ onAnswer.Γ = a.Γ ∧
      ∃ vi va, vals = [vi, va] ∧ RelD L i' value vi ∧ CapRel L onAnswer va
  | _, _, _ => False

/-- An effect and the SMT value that codes it: in the effect datatype of its event type, a request is the variant of
its request kind and an own effect the variant of its own kind, after the request kinds. -/
def EffRel {e : Ty} (eff : EffectV e) (v : Val) : Prop :=
  ∃ d n, L.find? (.dsl .effect [e]) = some (d, n) ∧
    match eff with
    | .request r => ∃ k key vals, (L.effectsOf e)[k]? = some key ∧ v = .ctor d k vals ∧ key.Holds L r vals
    | .own o => ∃ k key vals, (L.ownsOf e)[k]? = some key ∧ v = .ctor d ((L.effectsOf e).length + k) vals ∧
        key.Holds L o vals

/-- Among values a fresh-id source is the step's counter and an effect is its kind's variant. -/
def RelDsl.val : (k : Dsl) → (a : List Ty) → (Dsl.val k a).1 → Val → Prop
  | .fresh, _, x, v => v = .int (Int.ofNat x)
  | .effect, [_], x, v => EffRel L x v
  | _, _, _, _ => False

/-- A value of a first-order type and the SMT value that codes it. -/
abbrev RelV : (t : Ty) → t.den → Val → Prop := RelWith L Dsl.val (RelDsl.val L)
abbrev RelVs : (ts : List Ty) → Ty.dens ts → List Val → Prop := RelWiths L Dsl.val (RelDsl.val L)
abbrev RelAlts (d : Nat) : (k : Nat) → (vs : List (List Ty)) → Ty.alts vs → Val → Prop :=
  RelWithAlts L Dsl.val (RelDsl.val L) d

/-- A kept function and its closure code: written at the code's site, with the captured values the code's terms
denote. -/
def ClosureRel {t : Ty} (f : Fun t) (c : ClosureCode) : Prop :=
  f.source.site = c.key.site ∧ f.Γ = c.key.Γ ∧ RelDs L f.Γ f.env (Term.denotes M c.env)

/-- A structure value and its code: a kept function by its closure code, a handle by its name (and a query's
`ensures`), anything else by the term that denotes it. -/
def DslRel : (k : Dsl) → (a : List Ty) → (Ty.dsl k a).den → DslCode L k a → Prop
  | .closure, [_], f, c => ClosureRel M L f c
  | .externalCommand, [_, _, _], n, c => n = c
  | .externalQuery, [_, _], (n, f), (c, cc) => n = c ∧ ClosureRel M L f cc
  | .command, [_, _, _, _, _], x, c => x.1.name = c
  | .query, [_, _, _, _], x, c => x.1.name = c
  | .spec, a, x, s => RelV L (.dsl .spec a) x (Term.denote M s.raw)
  | .service, a, x, s => RelV L (.dsl .service a) x (Term.denote M s.raw)
  | .machine, a, x, s => RelV L (.dsl .machine a) x (Term.denote M s.raw)
  | .reaction, a, x, s => RelV L (.dsl .reaction a) x (Term.denote M s.raw)
  | .external, a, x, s => RelV L (.dsl .external a) x (Term.denote M s.raw)
  | .source, a, x, s => RelV L (.dsl .source a) x (Term.denote M s.raw)
  | .declared, a, x, s => RelV L (.dsl .declared a) x (Term.denote M s.raw)
  | .inputKind, a, x, s => RelV L (.dsl .inputKind a) x (Term.denote M s.raw)
  | .explore, a, x, s => RelV L (.dsl .explore a) x (Term.denote M s.raw)
  | .effect, a, x, s => RelV L (.dsl .effect a) x (Term.denote M s.raw)
  | .subscription, a, x, s => RelV L (.dsl .subscription a) x (Term.denote M s.raw)
  | .model, a, x, s => RelV L (.dsl .model a) x (Term.denote M s.raw)
  | .scope, a, x, s => RelV L (.dsl .scope a) x (Term.denote M s.raw)
  | .values, a, x, s => RelV L (.dsl .values a) x (Term.denote M s.raw)
  | .domain, a, x, s => RelV L (.dsl .domain a) x (Term.denote M s.raw)
  | .bound, a, x, s => RelV L (.dsl .bound a) x (Term.denote M s.raw)
  | .collection, a, x, s => RelV L (.dsl .collection a) x (Term.denote M s.raw)
  | .response, a, x, s => RelV L (.dsl .response a) x (Term.denote M s.raw)
  | .scenario, a, x, s => RelV L (.dsl .scenario a) x (Term.denote M s.raw)
  | .step, a, x, s => RelV L (.dsl .step a) x (Term.denote M s.raw)
  | .requester, a, x, s => RelV L (.dsl .requester a) x (Term.denote M s.raw)
  | .fresh, a, x, s => RelV L (.dsl .fresh a) x (Term.denote M s.raw)
  | .effectClosure, a, x, s => RelV L (.dsl .effectClosure a) x (Term.denote M s.raw)
  | _, _, _, _ => False

mutual
/-- A value and its code: a term denoting the value, or a function that maps related arguments to a related result
wherever its condition holds. -/
def Rel : (t : Ty) → t.den → Code L t → Prop
  | .fn ps r, f, sf => ∀ xs ss, Rels ps xs ss → ∀ s c, sf ss = .ok (s, c) → Holds M c → Rel r (f xs) s
  | .list t, x, s => RelV L (.list t) x (Term.denote M (TTerm.raw s))
  | .int, x, s | .span, x, s => RelV L .int x (Term.denote M s.raw)
  | .str, x, s => RelV L .str x (Term.denote M s.raw)
  | .bool, x, s => RelV L .bool x (Term.denote M s.raw)
  | .tuple ts, x, s => RelV L (.tuple ts) x (Term.denote M (TTerm.raw s))
  | .adt i a vs, x, s => RelV L (.adt i a vs) x (Term.denote M (TTerm.raw s))
  | .param k, x, s => RelV L (.param k) x (Term.denote M (TTerm.raw s))
  | .bag t, x, s => RelV L (.bag t) x (Term.denote M (TTerm.raw s))
  | .table k v, x, s => RelV L (.table k v) x (Term.denote M (TTerm.raw s))
  | .point u, x, s => RelV L (.point u) x (Term.denote M s.raw)
  | .id, x, s => RelV L .id x (Term.denote M (TTerm.raw s))
  | .dsl k a, x, s => DslRel M L k a x s
def Rels : (ts : List Ty) → Ty.dens ts → Codes L ts → Prop
  | [], _, _ => True
  | t :: ts, (x, xs), (s, ss) => Rel t x s ∧ Rels ts xs ss
end

end

section
variable {M : Model} {L : Layout}

theorem map_down_up (t : Ty) (ht : t.isData = true) (xs : List t.den0) :
    (xs.map (Ty.up t ht)).map (Ty.down t ht) = xs := by
  simp [List.map_map, Function.comp_def, Ty.down_up]

mutual
/-- On data, `RelV` at a value read at the structure level is `RelD` at the value. -/
theorem relV_up : (t : Ty) → (h : t.isData = true) → (y : t.den0) → (v : Val) → RelV L t (Ty.up t h y) v →
    RelD L t y v
  | .int, _, _, _, hv | .str, _, _, _, hv | .point _, _, _, _, hv | .id, _, _, _, hv | .dsl .fresh _, _, _, _, hv | .span, _, _, _, hv
  | .bool, _, _, _, hv => hv
  | .adt i a vs, h, y, v, ⟨d, n, hf, hr⟩ => ⟨d, n, hf, relAlts_up d i a 0 vs h y v hr⟩
  | .tuple ts, h, y, v, ⟨d, n, vals, hf, hv, hr⟩ => ⟨d, n, vals, hf, hv, relVs_up ts h y vals hr⟩
  | .bag t, h, xs, v, ⟨d, n, dt, sv, h1, h3, h4, h5, ys, hp, hh⟩ => by
    have ht : t.isData = true := by simpa [Ty.isData] using h
    rw [Ty.up_bag t h ht] at hp
    refine ⟨d, n, dt, sv, h1, h3, h4, h5, ys.map (Ty.down t ht), ?_, ?_⟩
    · have := hp.map (Ty.down t ht)
      erw [map_down_up t ht] at this
      exact this
    · exact forall2_map _ (fun y vs ⟨z, hz, hyz⟩ => ⟨z, hz, relV_up t ht _ z (by rw [Ty.up_down]; exact hyz)⟩) hh
  | .list t, h, xs, v, ⟨d, n, dt, sv, h1, h3, h4, h5, hh⟩ => by
    have ht : t.isData = true := by simpa [Ty.isData] using h
    rw [Ty.up_list t h ht] at hh
    refine ⟨d, n, dt, sv, h1, h3, h4, h5, ?_⟩
    have := forall2_map (R := fun y vs => ∃ z, vs = [z] ∧ RelV L t y z)
      (R' := fun y vs => ∃ z, vs = [z] ∧ RelD L t y z) (Ty.down t ht)
      (fun y vs ⟨z, hz, hyz⟩ => ⟨z, hz, relV_up t ht _ z (by rw [Ty.up_down]; exact hyz)⟩) hh
    erw [map_down_up t ht] at this
    exact this
  | .table k w, h, x, v, ⟨d, n, dt, sv, h1, h3, h4, h5, ys, hp, hh⟩ => by
    have h' := h
    simp only [Ty.isData, Bool.and_eq_true] at h'
    have hk : k.isData = true := h'.1
    have hw : w.isData = true := h'.2
    rw [Ty.up_table k w h hk hw] at hp
    let dn : k.den × w.den → k.den0 × w.den0 := fun p => (Ty.down k hk p.1, Ty.down w hw p.2)
    refine ⟨d, n, dt, sv, h1, h3, h4, h5, ys.map dn, ?_, ?_⟩
    · have := hp.map dn
      rwa [List.map_map, show dn ∘ (fun p : k.den0 × w.den0 => (Ty.up k hk p.1, Ty.up w hw p.2)) = id from
        funext fun p => by simp [dn, Ty.down_up], List.map_id] at this
    · exact forall2_map dn (fun e vs ⟨zk, zv, hz, h1, h2⟩ => ⟨zk, zv, hz,
        relV_up k hk _ zk (by show RelV L k (Ty.up k hk (Ty.down k hk e.1)) zk; rw [Ty.up_down]; exact h1),
        relV_up w hw _ zv (by show RelV L w (Ty.up w hw (Ty.down w hw e.2)) zv; rw [Ty.up_down]; exact h2)⟩) hh
  | .fn .., _, _, _, hv | .param _, _, _, _, hv => hv.elim
  | .dsl .effect _, h, _, _, _ => by simp [Ty.isData] at h
  | .dsl .spec _, _, _, _, hv | .dsl .service _, _, _, _, hv | .dsl .command _, _, _, _, hv
  | .dsl .query _, _, _, _, hv | .dsl .machine _, _, _, _, hv | .dsl .reaction _, _, _, _, hv
  | .dsl .external _, _, _, _, hv | .dsl .externalCommand _, _, _, _, hv | .dsl .externalQuery _, _, _, _, hv
  | .dsl .source _, _, _, _, hv | .dsl .declared _, _, _, _, hv | .dsl .inputKind _, _, _, _, hv | .dsl .explore _, _, _, _, hv | .dsl .subscription _, _, _, _, hv
  | .dsl .model _, _, _, _, hv | .dsl .scope _, _, _, _, hv | .dsl .values _, _, _, _, hv | .dsl .bound _, _, _, _, hv | .dsl .collection _, _, _, _, hv | .dsl .response _, _, _, _, hv
  | .dsl .scenario _, _, _, _, hv | .dsl .step _, _, _, _, hv | .dsl .requester _, _, _, _, hv
  | .dsl .closure _, _, _, _, hv => by simp [RelV, RelWith, RelDsl.val] at hv
theorem relVs_up : (ts : List Ty) → (h : (Ty.tuple ts).isData = true) → (y : (Ty.semsWith Dsl.base ts).1) →
    (vals : List Val) → RelVs L ts (Ty.up (.tuple ts) h y) vals → RelDs L ts y vals
  | [], _, _, _, hv => hv
  | t :: ts, h, y, vals, hv => by
    have h' := h
    simp only [Ty.isData, Ty.isDatas, Bool.and_eq_true] at h'
    have ht : t.isData = true := h'.1
    have hts : (Ty.tuple ts).isData = true := by simpa [Ty.isData] using h'.2
    erw [Ty.up_tuple t ts h ht hts] at hv
    obtain ⟨v, vs, e, h1, h2⟩ := hv
    exact ⟨v, vs, e, relV_up t ht y.1 v h1, relVs_up ts hts y.2 vs h2⟩
theorem relAlts_up (d i : Nat) (a : List Ty) : (k : Nat) → (vs : List (List Ty)) → (h : (Ty.adt i a vs).isData = true) →
    (y : (Ty.semAltsWith Dsl.base vs).1) → (v : Val) → RelAlts L d k vs (Ty.up (.adt i a vs) h y) v →
    RelDAlts L d k vs y v
  | _, [], _, y, _, _ => nomatch y
  | k, fs :: vs, h, .inl x, v, hv => by
    have h' := h
    simp only [Ty.isData, Ty.isDatass, Bool.and_eq_true] at h'
    have hfs : (Ty.tuple fs).isData = true := by simpa [Ty.isData] using h'.1
    erw [Ty.up_inl i a fs vs h hfs x] at hv
    obtain ⟨vals, e, hr⟩ := hv
    exact ⟨vals, e, relVs_up fs hfs x vals hr⟩
  | k, fs :: vs, h, .inr y, v, hv => by
    have h' := h
    simp only [Ty.isData, Ty.isDatass, Bool.and_eq_true] at h'
    have hvs : (Ty.adt i a vs).isData = true := by simpa [Ty.isData] using h'.2
    erw [Ty.up_inr i a fs vs h hvs y] at hv
    exact relAlts_up d i a (k + 1) vs hvs y v hv
end

theorem rel_term : {t : Ty} → {s : Code L t} → {x : Term} → Code.term? t s = some x → (v : t.den) →
    (Rel M L t v s ↔ RelV L t v (x.denote M))
  | .fn .., _, _, h, _ => nomatch h
  | .dsl k _, _, _, h, _ => by
    cases k <;> simp only [Code.term?, Dsl.coding, DslCoding.term?, reduceCtorEq] at h <;> cases h <;> exact Iff.rfl
  | .list _, _, _, h, _ | .int, _, _, h, _ | .str, _, _, h, _ | .tuple _, _, _, h, _ | .adt .., _, _, h, _ | .param _, _, _, h, _
  | .bag _, _, _, h, _ | .table .., _, _, h, _ | .point _, _, _, h, _ | .id, _, _, h, _ | .span, _, _, h, _ | .bool, _, _, h, _ => by
    cases h; exact Iff.rfl

theorem rel_ofTerm : {t : Ty} → {x : Term} → {s : Code L t} → Code.ofTerm? t x = some s → (v : t.den) →
    (Rel M L t v s ↔ RelV L t v (x.denote M))
  | .fn .., _, _, h, _ => nomatch h
  | .dsl k _, _, _, h, _ => by
    cases k <;> simp only [Code.ofTerm?, Dsl.coding, DslCoding.ofTerm?, reduceCtorEq] at h <;> cases h <;>
      exact Iff.rfl
  | .list _, _, _, h, _ | .int, _, _, h, _ | .str, _, _, h, _ | .tuple _, _, _, h, _ | .adt .., _, _, h, _ | .param _, _, _, h, _
  | .bag _, _, _, h, _ | .table .., _, _, h, _ | .point _, _, _, h, _ | .id, _, _, h, _ | .span, _, _, h, _ | .bool, _, _, h, _ => by
    cases h; exact Iff.rfl

theorem rel_ofSorted {t : Ty} {x : TTerm (L.sort t)} {h : t.termCoded = true} (v : t.den) :
    Rel M L t v (Code.ofSorted t x h) ↔ RelV L t v (x.raw.denote M) := by
  rw [Code.ofSorted_eq]; exact rel_ofTerm Code.ofTerm?_eq v

theorem rel_share : {t : Ty} → {v : t.den} → {s : Code L t} → Rel M L t v s → Rel M L t v (Code.share t s)
  | .fn .., _, _, h => h
  | .list _, _, s, h | .tuple _, _, s, h | .adt .., _, s, h | .param _, _, s, h | .bag _, _, s, h
  | .table .., _, s, h | .id, _, s, h
  | .bool, _, s, h | .int, _, s, h | .point _, _, s, h | .span, _, s, h | .str, _, s, h => by
    simp only [Code.share, Rel, TTerm.share] at h ⊢; rw [Term.denote_share M s.raw]; exact h
  | .dsl k _, _, s, h => by
    cases k <;> first
      | exact h
      | (simp only [Code.share, Dsl.coding, DslCoding.share, Rel, DslRel, TTerm.share] at h ⊢
         rw [Term.denote_share M (TTerm.raw s)]; exact h)

theorem rels_share : {ts : List Ty} → {vs : Ty.dens ts} → {ss : Codes L ts} → Rels M L ts vs ss →
    Rels M L ts vs (Codes.share ts ss)
  | [], _, _, _ => trivial
  | _ :: _, _, _, ⟨h, hs⟩ => ⟨rel_share h, rels_share hs⟩

theorem rels_terms : {ts : List Ty} → {ss : Codes L ts} → {xs : List Term} → Codes.terms? ts ss = some xs →
    (vs : Ty.dens ts) → Rels M L ts vs ss → RelVs L ts vs (Term.denotes M xs)
  | [], (), _, h, _, _ => by cases h; rfl
  | t :: ts, (s, ss), xs, h, (v, vs), ⟨h1, h2⟩ => by
    cases hx : Code.term? t s with
    | none => simp [Codes.terms?, hx] at h
    | some x =>
      cases hy : Codes.terms? ts ss with
      | none => simp [Codes.terms?, hx, hy] at h
      | some ys =>
        simp only [Codes.terms?, hx, hy, bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        exact ⟨_, _, rfl, (rel_term hx v).1 h1, rels_terms hy vs h2⟩

theorem rels_ofTerms : {ts : List Ty} → {xs : List Term} → {ss : Codes L ts} → Codes.ofTerms? ts xs = some ss →
    (vs : Ty.dens ts) → RelVs L ts vs (Term.denotes M xs) → Rels M L ts vs ss
  | [], [], _, _, _, _ => trivial
  | t :: ts, x :: xs, ss, h, (v, vs), hr => by
    cases hx : Code.ofTerm? (L := L) t x with
    | none => simp [Codes.ofTerms?, hx] at h
    | some s =>
      cases hy : Codes.ofTerms? (L := L) ts xs with
      | none => simp [Codes.ofTerms?, hx, hy] at h
      | some ss' =>
        simp only [Codes.ofTerms?, hx, hy, bind, Option.bind, pure] at h
        cases h
        obtain ⟨w, ws, e, h1, h2⟩ := hr
        simp only [Term.denotes, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨(rel_ofTerm hx v).2 h1, rels_ofTerms hy vs h2⟩
  | [], _ :: _, _, h, _, _ | _ :: _, [], _, h, _, _ => nomatch h

theorem var_rel : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → (ρ : Ty.dens Γ) → (σ : Codes L Γ) → Rels M L Γ ρ σ →
    Rel M L t (v.get ρ) (v.code σ)
  | _ :: _, _, .here, (_, _), (_, _), h => h.1
  | _ :: _, _, .there v, (_, _), (_, _), h => var_rel v _ _ h.2

theorem rels_append : {a b : List Ty} → (x : Ty.dens a) → (y : Ty.dens b) → (s : Codes L a) → (t : Codes L b) →
    Rels M L a x s → Rels M L b y t → Rels M L (a ++ b) (Dens.append x y) (Codes.append s t)
  | [], _, (), _, (), _, _, h => h
  | _ :: _, _, (_, _), _, (_, _), _, h1, h2 => ⟨h1.1, rels_append _ _ _ _ h1.2 h2⟩

theorem holds_andRaw (a b : Term) : HoldsRaw M (.and a b) ↔ HoldsRaw M a ∧ HoldsRaw M b := by
  simp [HoldsRaw, Term.denote, Val.toBool]

theorem holds_andTRaw (a b : Term) : HoldsRaw M (andTRaw a b) ↔ HoldsRaw M a ∧ HoldsRaw M b := by
  unfold andTRaw
  split
  · simp [HoldsRaw, Term.denote, Val.toBool]
  · simp [HoldsRaw, Term.denote, Val.toBool]
  · exact holds_andRaw a b

theorem holds_ttRaw : HoldsRaw M ttRaw := rfl

theorem holds_iteRaw (c a b : Term) : HoldsRaw M (.ite c a b) ↔ if (c.denote M).toBool then HoldsRaw M a else HoldsRaw M b := by
  simp only [HoldsRaw, Term.denote]; split <;> simp

theorem holds_and (a b : TTerm .bool) : Holds M (.and a b) ↔ Holds M a ∧ Holds M b := by
  simp [Holds, Term.denote, Val.toBool]

theorem holds_andT (a b : TTerm .bool) : Holds M (andT a b) ↔ Holds M a ∧ Holds M b := by
  unfold andT
  split <;> simp_all [Holds, Term.denote, Val.toBool]

theorem holds_tt : Holds M tt := rfl

theorem holds_ite (c a b : TTerm .bool) : Holds M (.ite c a b) ↔ if (c.raw.denote M).toBool then Holds M a else Holds M b := by
  simp only [Holds, TTerm.ite, Term.denote]; split <;> simp

theorem denote_andT (a b : Term) (x y : Bool) (ha : a.denote M = .bool x) (hb : b.denote M = .bool y) :
    (andTRaw a b).denote M = .bool (x && y) := by
  unfold andTRaw
  split
  · simp only [Term.denote] at ha; cases ha; simpa using hb
  · simp only [Term.denote] at hb; cases hb; simpa using ha
  · simp [Term.denote, ha, hb, Val.toBool]

theorem rel_ite? {t : Ty} {c : TTerm .bool} {a b r : Code L t} (h : Code.ite? t c a b = some r) (x : t.den)
    (hx : Rel M L t x (if (c.raw.denote M).toBool then a else b)) : Rel M L t x r := by
  rw [Code.ite?_eq] at h
  cases hta : Code.term? t a with
  | none => simp [hta] at h
  | some ta =>
    cases htb : Code.term? t b with
    | none => simp [hta, htb] at h
    | some tb =>
      simp only [hta, htb, bind, Option.bind] at h
      rw [rel_ofTerm h]
      simp only [Term.denote]
      split
      · rename_i hc; simp only [hc, ite_true] at hx; exact (rel_term hta x).1 hx
      · rename_i hc; simp only [hc] at hx; exact (rel_term htb x).1 hx

end

section
variable {M : Model}

theorem holds_ite_tt {c a : TTerm .bool} {b : Bool} (h : (c.raw.denote M).toBool = b) : Holds M (.ite c a tt) ↔ (b = true → Holds M a) := by
  rw [holds_ite, h]; cases b <;> simp [holds_tt]

theorem holds_ite_hit {c a : TTerm .bool} : Holds M (.ite c a tt) ↔ (Holds M c → Holds M a) := by
  rw [holds_ite]; unfold Holds; cases (c.raw.denote M).toBool <;> simp; rfl

/-- A guarded condition `ite c a tt` that both bounds a fact `Q` and implies `R` wherever `c` holds, from one proof
under `c`. -/
theorem holds_ite_split {c a : TTerm .bool} {Q R : Prop} (h : Holds M c → (Holds M a ↔ Q) ∧ (Holds M a → R)) :
    (Holds M (.ite c a tt) ↔ (Holds M c → Q)) ∧ (Holds M (.ite c a tt) → Holds M c → R) := by
  rw [holds_ite_hit]
  exact ⟨imp_congr_right fun hc => (h hc).1, fun ha hc => (h hc).2 (ha hc)⟩

end

end Tazuna.Smt
