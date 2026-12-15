import Tazuna.Semantics.PendingInv
import Tazuna.Semantics.StepReorder
import Tazuna.Semantics.BehaviorTarget

namespace Tazuna.Ir

variable {T : List TypeDecl}

mutual
/-- Whether a value of the type can hold a value of the type declaration `i`. -/
def Ty.mentions (i : Nat) : Ty → Bool
  | .adt j a vs => j == i || Ty.mentionsL i a || Ty.mentionsLL i vs
  | .list t | .bag t => Ty.mentions i t
  | .tuple ts => Ty.mentionsL i ts
  | .fn ps r => Ty.mentionsL i ps || Ty.mentions i r
  | .table k w => Ty.mentions i k || Ty.mentions i w
  | .dsl _ a => Ty.mentionsL i a
  | .int | .str | .param _ | .point _ | .id | .span | .bool => false
def Ty.mentionsL (i : Nat) : List Ty → Bool
  | [] => false
  | t :: ts => Ty.mentions i t || Ty.mentionsL i ts
def Ty.mentionsLL (i : Nat) : List (Alt Ty) → Bool
  | [] => false
  | ⟨_, fs⟩ :: vs => Ty.mentionsFields i fs || Ty.mentionsLL i vs
def Ty.mentionsFields (i : Nat) : List (Field Ty) → Bool
  | [] => false
  | ⟨_, t⟩ :: fs => Ty.mentions i t || Ty.mentionsFields i fs
end

def Alts.index {vs : List (Alt Ty)} (x : Ty.alts T vs) : Nat := (Alts.view x).1.val

section
variable (i : Nat) (okV : Nat → Prop)

mutual
/-- Every value of the type declaration `i` that the value holds, or that a function returns at arguments for which
this holds, is built with a constructor `okV` allows. A kept function is read by its meaning; a request by the events
its `on_response` returns at any response of a type that cannot hold such a value. A request's `on_response` runs only in a
later step, so a request is not read. -/
def Ok : (t : Ty) → t.den T → Prop
  | .int, _ | .str, _ | .param _, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => True
  | .list t, xs => ∀ x ∈ Ty.listItems xs, Ok t x
  | .bag t, xs => ∀ x ∈ Ty.bagItems xs, Ok t x
  | .table k w, x => ∀ e ∈ Ty.entries x, Ok k e.1 ∧ Ok w e.2
  | .tuple ts, x => Oks ts x
  | .adt j _ vs, x => (j = i → okV (Alts.index x)) ∧ OkAlts vs x
  | .fn ps r, f => ∀ xs, Oks ps xs → Ok r (f xs)
  | .dsl .closure [t], f => Ok t (Closure.eval (Fun.toClosure (t := t) f))
  | .dsl .request [e], x => match (x : RequestV T e) with
    | .external _ => True
    | .own (.command _ _ j _ f) => Ty.mentions i j = false →
        ∀ y, ∀ z ∈ Ty.listItems ((f.eval : (Ty.fn [Ty.result Ty.nil j] (.list e)).den T) y), Ok e z
    | .own (.query _ _ o _ f) => Ty.mentions i o = false →
        ∀ y, ∀ z ∈ Ty.listItems ((f.eval : (Ty.fn [o] (.list e)).den T) y), Ok e z
  | .dsl .requestClosure [.fn ps r], f => ∀ xs, Oks ps xs → Ok r (Closure.eval (RequestFun.toClosure (ps := ps) (r := r) f) xs)
  | .dsl _ _, _ => True
def Oks : (ts : List Ty) → Ty.dens T ts → Prop
  | [], _ => True
  | t :: ts, (x, xs) => Ok t x ∧ Oks ts xs
def OkAlts : (vs : List (Alt Ty)) → Ty.alts T vs → Prop
  | [], e => nomatch e
  | ⟨_, fs⟩ :: _, .inl x => OkFields fs x
  | _ :: vs, .inr y => OkAlts vs y
def OkFields : (ts : List (Field Ty)) → Ty.fdens T ts → Prop
  | [], _ => True
  | ⟨_, t⟩ :: ts, (x, xs) => Ok t x ∧ OkFields ts xs
end

theorem OkFields_iff : (fs : List (Field Ty)) → (x : Ty.fdens T fs) →
    (OkFields i okV fs x ↔ Oks i okV (fs.map Field.ty) (Fields.toDens x))
  | [], _ => Iff.rfl
  | ⟨_, _⟩ :: fs, (_, xs) => and_congr Iff.rfl (OkFields_iff fs xs)

variable {i okV}

mutual
theorem ok_free : (t : Ty) → t.mentions i = false → (x : t.den T) → Ok i okV t x
  | .int, _, _ | .str, _, _ | .param _, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => trivial
  | .list t, h, _ => fun x _ => ok_free t (by simpa [Ty.mentions] using h) x
  | .bag t, h, _ => fun x _ => ok_free t (by simpa [Ty.mentions] using h) x
  | .table k w, h, _ => by
    simp only [Ty.mentions, Bool.or_eq_false_iff] at h
    exact fun e _ => ⟨ok_free k h.1 e.1, ok_free w h.2 e.2⟩
  | .tuple ts, h, x => oks_free ts (by simpa [Ty.mentions] using h) x
  | .adt j _ vs, h, x => by
    simp only [Ty.mentions, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    exact ⟨fun e => absurd e h.1.1, okAlts_free vs h.2 x⟩
  | .fn ps r, h, f => by
    simp only [Ty.mentions, Bool.or_eq_false_iff] at h
    exact fun xs _ => ok_free r h.2 (f xs)
  | .dsl k a, h, x => by
    simp only [Ty.mentions] at h
    cases k <;> try trivial
    case closure =>
      match a, h, x with
      | [t], h, f => exact ok_free t (by simpa [Ty.mentionsL] using h) _
      | [], _, _ | _ :: _ :: _, _, _ => trivial
    case request =>
      match a, h, x with
      | [e], h, x =>
        have he : e.mentions i = false := by simpa [Ty.mentionsL] using h
        match x with
        | .external _ => trivial
        | .own (.command ..) | .own (.query ..) => exact fun _ _ z _ => ok_free e he z
      | [], _, _ | _ :: _ :: _, _, _ => trivial
    case requestClosure =>
      match a, h, x with
      | [.fn ps r], h, f =>
        have hr : r.mentions i = false := by
          simp only [Ty.mentionsL, Ty.mentions, Bool.or_eq_false_iff] at h; exact h.1.2
        exact fun xs _ => ok_free r hr _
      | [], _, _ => trivial
      | _ :: _ :: _, _, _ => simp [Ok]
      | [.int], _, _ | [.str], _, _ | [.list _], _, _
      | [.tuple _], _, _ | [.adt ..], _, _ | [.param _], _, _
      | [.bag _], _, _ | [.table ..], _, _ | [.point _], _, _
      | [.id], _, _ | [.dsl ..], _, _ | [.span], _, _ | [.bool], _, _ => trivial
theorem oks_free : (ts : List Ty) → Ty.mentionsL i ts = false → (xs : Ty.dens T ts) → Oks i okV ts xs
  | [], _, _ => trivial
  | t :: ts, h, (x, xs) => by
    simp only [Ty.mentionsL, Bool.or_eq_false_iff] at h
    exact ⟨ok_free t h.1 x, oks_free ts h.2 xs⟩
theorem okAlts_free : (vs : List (Alt Ty)) → Ty.mentionsLL i vs = false → (x : Ty.alts T vs) → OkAlts i okV vs x
  | [], _, e => nomatch e
  | ⟨_, fs⟩ :: _, h, .inl x => by
    simp only [Ty.mentionsLL, Bool.or_eq_false_iff] at h
    exact okFields_free fs h.1 x
  | _ :: vs, h, .inr y => by
    simp only [Ty.mentionsLL, Bool.or_eq_false_iff] at h
    exact okAlts_free vs h.2 y
theorem okFields_free : (fs : List (Field Ty)) → Ty.mentionsFields i fs = false → (xs : Ty.fdens T fs) → OkFields i okV fs xs
  | [], _, _ => trivial
  | ⟨_, t⟩ :: fs, h, (x, xs) => by
    simp only [Ty.mentionsFields, Bool.or_eq_false_iff] at h
    exact ⟨ok_free t h.1 x, okFields_free fs h.2 xs⟩
end

theorem Var.ok : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → (ρ : Ty.dens T Γ) → Oks i okV Γ ρ → Ok i okV t (v.get ρ)
  | _ :: _, _, .here, (_, _), h => h.1
  | _ :: _, _, .there v, (_, _), h => Var.ok v _ h.2

theorem Dens.ok_append : {a b : List Ty} → (xs : Ty.dens T a) → (ys : Ty.dens T b) → Oks i okV a xs → Oks i okV b ys →
    Oks i okV (a ++ b) (Dens.append xs ys)
  | [], _, (), _, _, h => h
  | _ :: _, _, (_, xs), ys, h, h' => ⟨h.1, Dens.ok_append xs ys h.2 h'⟩

theorem Dens.ok_get : {ts : List Ty} → (xs : Ty.dens T ts) → (k : Fin ts.length) → Oks i okV ts xs →
    Ok i okV (ts.get k) (Dens.get xs k)
  | _ :: _, (_, _), ⟨0, _⟩, h => h.1
  | _ :: _, (_, xs), ⟨k + 1, hk⟩, h => Dens.ok_get xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ h.2

theorem Dens.ok_field : {ts : List Ty} → {t : Ty} → (xs : Ty.dens T ts) → (k : Nat) → (hk : ts[k]? = some t) →
    Oks i okV ts xs → Ok i okV t (Dens.field xs k hk)
  | [], _, _, _, hk, _ => nomatch hk
  | u :: _, t, (x, _), 0, hk, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; exact h.1
  | _ :: _, _, (_, xs), k + 1, hk, h => Dens.ok_field xs k _ h.2

theorem Alts.okAlts_inj : {vs : List (Alt Ty)} → (v : Fin vs.length) → (x : Ty.dens T (vs.get v).tys) →
    Oks i okV (vs.get v).tys x → OkAlts i okV vs (Alts.inj v x)
  | ⟨_, fs⟩ :: _, ⟨0, _⟩, x, h => by
    show OkFields i okV fs _
    rw [OkFields_iff]; erw [Fields.toDens_ofDens]; exact h
  | _ :: _, ⟨k + 1, hk⟩, x, h => Alts.okAlts_inj (vs := _) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x h

theorem Alts.index_inj {vs : List (Alt Ty)} (v : Fin vs.length) (x : Ty.dens T (vs.get v).tys) :
    Alts.index (Alts.inj v x) = v.val := by
  simp [Alts.index, Alts.view_inj]

theorem Alts.ok_view : {vs : List (Alt Ty)} → (x : Ty.alts T vs) → OkAlts i okV vs x →
    Oks i okV (vs.get (Alts.view x).1).tys (Alts.view x).2
  | [], e, _ => nomatch e
  | _ :: _, .inl _, h => (OkFields_iff _ _ _ _).1 h
  | _ :: _, .inr y, h => Alts.ok_view y h

theorem Alts.ok_proj : {vs : List (Alt Ty)} → (x : Ty.alts T vs) → (v : Fin vs.length) → {y : Ty.dens T (vs.get v).tys} →
    Alts.proj x v = some y → OkAlts i okV vs x → Oks i okV (vs.get v).tys y
  | _ :: _, .inl _, ⟨0, _⟩, _, hp, h => by
    simp only [Alts.proj, Option.some.injEq] at hp; subst hp; exact (OkFields_iff _ _ _ _).1 h
  | _ :: _, .inr y, ⟨k + 1, hk⟩, _, hp, h => Alts.ok_proj y ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hp h
  | _ :: _, .inl _, ⟨_ + 1, _⟩, _, hp, _ => by cases hp
  | _ :: _, .inr _, ⟨0, _⟩, _, hp, _ => by cases hp

mutual
theorem Pat.ok_match {t : Ty} {Δ : List Ty} : (p : Pat T t Δ) → (x : t.den T) → {δ : Ty.dens T Δ} → p.match x = some δ →
    Ok i okV t x → Oks i okV Δ δ
  | .wild, _, _, _, _ => trivial
  | .bind, _, _, hm, h => by cases hm; exact ⟨h, trivial⟩
  | .int _, _, _, _, _ | .str _, _, _, _, _ | .bool _, _, _, _, _ => trivial
  | .tuple ps, x, _, hm, h => Pats.ok_match ps x hm h
  | .ctor v ps, x, _, hm, h => by
    simp only [Pat.match, Option.bind_eq_some_iff] at hm
    obtain ⟨y, hy, hm⟩ := hm
    exact Pats.ok_match ps y hm (Alts.ok_proj x v hy h.2)
  | .as p, x, _, hm, h => by
    simp only [Pat.match, Option.map_eq_some_iff] at hm
    obtain ⟨δ, hδ, rfl⟩ := hm
    exact Dens.ok_append (b := [t]) δ (x, ()) (Pat.ok_match p x hδ h) ⟨h, trivial⟩
theorem Pats.ok_match {ts : List Ty} {Δ : List Ty} : (ps : Pats T ts Δ) → (xs : Ty.dens T ts) → {δ : Ty.dens T Δ} →
    Pats.match ps xs = some δ → Oks i okV ts xs → Oks i okV Δ δ
  | .nil, (), _, _, _ => trivial
  | .cons p ps, (x, xs), _, hm, h => by
    simp only [Pats.match, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := hm
    exact Dens.ok_append a b (Pat.ok_match p x ha h.1) (Pats.ok_match ps xs hb h.2)
end

end

/-- Whether a function is `request_external_command` or `request_external_query`: the request's `on_response` runs in a later step. -/
def requestPrim {G Γ ps : List Ty} {r : Ty} (f : Expr T G Γ (.fn ps r)) : Bool :=
  match f with
  | .prim p _ _ _ => p == .requestExternalCommand || p == .requestExternalQuery
  | _ => false

section
variable {G : List Ty} (i : Nat) (tbl : GlobalTable (List Nat) G)

mutual
/-- The constructors of the declaration `i` an expression can build when it runs, by `tbl` for each global: those
written in it (a record update builds the type's one constructor), nested functions included, except in the
arguments of a request. -/
def ExprAt.evs {Γ : List Ty} {t : Ty} : Expr T G Γ t → List Nat
  | .int _ | .str _ | .var _ | .prim .. | .bool _ => []
  | .global v => v.entry tbl
  | @ExprAt.ctor _ _ _ _ j _ _ v es _ => (if j = i then [v.val] else []) ++ ExprsAt.evs es
  | .tuple es _ => ExprsAt.evs es
  | .field _ _ _ e _ | .index e _ _ | .not e | .neg e | .lam e => ExprAt.evs e
  | @ExprAt.update _ _ _ _ j _ _ e p _ => (if j = i then [0] else []) ++ ExprAt.evs e ++ PatchAt.evs p
  | .call f args => if requestPrim f then [] else ExprAt.evs f ++ ExprsAt.evs args
  | .let_ e body | .bin _ e body _ => ExprAt.evs e ++ ExprAt.evs body
  | .case e cs _ _ => ExprAt.evs e ++ ClausesAt.evs cs
  | .list items _ => ItemsAt.evs items
  | .close _ env _ _ _ body | .closeRequest _ env _ _ _ _ body => ExprsAt.evs env ++ ExprAt.evs body
def ExprsAt.evs {Γ ts : List Ty} : Exprs T G Γ ts → List Nat
  | .nil => []
  | .cons e es => ExprAt.evs e ++ ExprsAt.evs es
def ItemsAt.evs {Γ : List Ty} {t : Ty} : Items T G Γ t → List Nat
  | .nil => []
  | .cons e es => ExprAt.evs e ++ ItemsAt.evs es
def PatchAt.evs {Γ ts : List Ty} : Patch T G Γ ts → List Nat
  | .nil => []
  | .keep rest => PatchAt.evs rest
  | .set e rest => ExprAt.evs e ++ PatchAt.evs rest
def ClausesAt.evs {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses T G Γ t r sh ne → List Nat
  | .nil => []
  | .cons _ body rest => ExprAt.evs body ++ ClausesAt.evs rest
  | .guarded _ g body rest => ExprAt.evs g ++ ExprAt.evs body ++ ClausesAt.evs rest
end

end

/-- For each global, innermost first, the constructors of the declaration `i` its body can build when it runs. -/
def Defs.evs (i : Nat) : {G : List Ty} → Defs T G → GlobalTable (List Nat) G
  | _, .nil => ()
  | _, .snoc defs _ body => (body.evs i (defs.evs i), defs.evs i)

def Defs.evsAt (i : Nat) {G : List Ty} {t : Ty} (D : Defs T G) (v : Var G t) : List Nat := v.entry (D.evs i)

def Closure.evs {t : Ty} (i : Nat) (f : Closure T t) : List Nat := f.source.body.evs i (f.source.defs.evs i)

section
variable {i : Nat} {okV : Nat → Prop}

theorem ok_insert {k v : Ty} (key : k.den T) (val : v.den T) (t : (Ty.table k v).den T) (hk : Ok i okV k key)
    (hv : Ok i okV v val) (ht : ∀ e ∈ Ty.entries t, Ok i okV k e.1 ∧ Ok i okV v e.2) :
    ∀ e ∈ Ty.entries (Builtin.tableInsert key val t), Ok i okV k e.1 ∧ Ok i okV v e.2 := by
  intro e he
  simp only [Ty.entries, Builtin.tableInsert, Builtin.tableRemove, List.mem_append, List.mem_filter,
    List.mem_singleton] at he
  rcases he with ⟨he, -⟩ | rfl
  · exact ht e he
  · exact ⟨hk, hv⟩

theorem Prim.den_ok (hi : UserDecl i) (p : Prim) (pl : PrimAt p) (args : List Ty) (h : p.ok args = true) :
    Ok i okV (p.ty.inst args) (p.den T pl args h) := by
  have hi := hi.ge
  have hne : ∀ j, j < 16 → ∀ (Q : Prop), j = i → Q := fun j hj Q e => absurd e (by omega)
  cases p
  all_goals simp only [Prim.ty, Prim.sig, List.map, Ty.inst, Ty.insts]
  all_goals first
    | exact fun _ _ => ok_free _ (by simp [Ty.mentions, Ty.mentionsL]; omega) _
    | (simp only [Ok]; intro _ _; trivial)
    | skip
  case bagFromList => exact fun ⟨xs, ()⟩ hx => hx.1
  case bagInsert =>
    rintro ⟨xs, x, ⟨⟩⟩ ⟨hb, hx, -⟩ y hy
    cases hy with
    | head => exact hx
    | tail _ hy => exact hb y hy
  case bagFilter =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, -, -⟩ y hy
    exact hb y (List.mem_filter.1 hy).1
  case bagMap =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, hf, -⟩ y hy
    change y ∈ List.map (fun x => f (x, ())) xs at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hf (x, ()) ⟨hb x hx, trivial⟩
  case bagMinBy | bagMaxBy =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, -, -⟩
    refine ⟨hne 1 (by omega) _, ?_⟩
    change OkAlts i okV _ (Ty.ofPick (Builtin.pick _ (fun x => f (x, ())) xs))
    cases hp : Builtin.pick _ (fun x => f (x, ())) xs with
    | ok w => exact ⟨hb w (pick_mem _ _ _ hp), trivial⟩
    | error b => cases b <;> exact ⟨⟨hne 3 (by omega) _, trivial⟩, trivial⟩
  case tableNew => intro _ _ e he; cases he
  case tableFromList =>
    rintro ⟨pairs, ⟨⟩⟩ ⟨hp, -⟩
    dsimp only [Prim.den]
    refine foldl_inv (fun t => ∀ e ∈ Ty.entries t, Ok i okV _ e.1 ∧ Ok i okV _ e.2) (Oks i okV [_, _]) _ ?_ pairs _ hp
      (fun e he => by cases he)
    rintro t ⟨k, v, ⟨⟩⟩ ht hkv
    exact ok_insert k v t hkv.1 hkv.2.1 ht
  case tableInsert =>
    rintro ⟨t, k, v, ⟨⟩⟩ ⟨ht, hk, hv, -⟩
    exact ok_insert k v t hk hv ht
  case tableRemove =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩ e he
    exact ht e (List.mem_filter.1 he).1
  case tableGet =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩
    refine ⟨hne 1 (by omega) _, ?_⟩
    change OkAlts i okV _ (match lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
      | .some v => Ty.ok (e := Ty.nil) v | .none => Ty.error (e := Ty.nil) (.inl ()))
    cases hl : lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
    | some v =>
      obtain ⟨e, he, rfl⟩ := lookupBy_mem _ _ _ hl
      exact ⟨(ht e he).2, trivial⟩
    | none => exact ⟨⟨hne 0 (by omega) _, trivial⟩, trivial⟩
  case tableKeys =>
    rintro ⟨t, ⟨⟩⟩ ⟨ht, -⟩ y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact (ht e he).1
  case tableValues =>
    rintro ⟨t, ⟨⟩⟩ ⟨ht, -⟩ y hy
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact (ht e he).2
  case tableFilter =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨ht, -, -⟩ e he
    exact ht e (List.mem_filter.1 he).1
  case tableMap =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨ht, hf, -⟩ e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact ⟨(ht e' he').1, hf (e'.1, e'.2, ()) ⟨(ht e' he').1, (ht e' he').2, trivial⟩⟩
  case require =>
    rintro ⟨b, rej, next, ⟨⟩⟩ ⟨-, hr, hn, -⟩
    dsimp only [Prim.den]
    have key : ∀ c : Bool, Ok i okV (Ty.inst args ((Ty.param 0).result (Ty.param 1)))
        (if c = true then next () else Ty.error rej) := fun c => by
      cases c
      · exact ⟨hne 1 (by omega) _, hr, trivial⟩
      · exact hn () trivial
    exact key _
  case tableLookup =>
    rintro ⟨t, k, rej, next, ⟨⟩⟩ ⟨ht, -, hr, hn, -⟩
    change Ok i okV _ (match lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with | .some v => next (v, ()) | .none => Ty.error rej)
    cases hl : lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
    | some v =>
      obtain ⟨e, he, rfl⟩ := lookupBy_mem _ _ _ hl
      exact hn (e.2, ()) ⟨(ht e he).2, trivial⟩
    | none => exact ⟨hne 1 (by omega) _, hr, trivial⟩
  case requestCommand =>
    rintro ⟨c, payload, oa, ⟨⟩⟩ ⟨-, -, ho, -⟩
    intro hj y z hz
    have hm : Ty.mentionsL i [Ty.result Ty.nil ((Ty.param 3).inst args)] = false := by
      simp only [Ty.mentionsL, Ty.mentions, Ty.result, Ty.nil, Ty.mentionsLL, Ty.mentionsFields, hj]; simp; omega
    exact ho y (oks_free _ hm y) z hz
  case requestQuery =>
    rintro ⟨q, payload, oa, ⟨⟩⟩ ⟨-, -, ho, -⟩
    intro hj y z hz
    have hm : Ty.mentionsL i [(Ty.param 3).inst args] = false := by simp only [Ty.mentionsL, hj]; rfl
    exact ho y (oks_free _ hm y) z hz
end

section
variable {i : Nat} {okV : Nat → Prop} {G : List Ty} (D : Defs T G) (look : {t : Ty} → Var G t → t.den T)

theorem requestPrim_ok {Γ ps : List Ty} {r : Ty} (f : Expr T G Γ (.fn ps r)) (hf : requestPrim f = true)
    (ρ : Ty.dens T Γ) (xs : Ty.dens T ps) : Ok i okV r (f.eval D look ρ xs) := by
  unfold requestPrim at hf
  split at hf
  · rename_i _ _ q targs hq _
    cases q <;> (try (exfalso; revert hf; decide))
    all_goals
      obtain ⟨a, b, c, ⟨⟩⟩ := xs
      exact trivial
  · cases hf

end

theorem BinOp.free {i : Nat} {a b c : Ty} : BinOp a b c → c.mentions i = false
  | .add | .sub | .mul | .div | .mod | .concat | .lt | .le | .gt | .ge | .and | .or | .eq _ | .ne _ => rfl

section
variable {i : Nat} {okV : Nat → Prop} (hi : UserDecl i) {G : List Ty} (D : Defs T G)
  (hg : ∀ {t : Ty} (v : Var G t), (∀ k ∈ D.evsAt i v, okV k) → Ok i okV t (D.get v))
include hi hg
set_option linter.unusedSectionVars false

mutual
theorem ExprAt.ok {Γ : List Ty} {t : Ty} : (e : Expr T G Γ t) → (∀ k ∈ e.evs i (D.evs i), okV k) → (ρ : Ty.dens T Γ) →
    Oks i okV Γ ρ → Ok i okV t (e.eval D D.get ρ)
  | .int _, _, _, _ | .str _, _, _, _ | .bool _, _, _, _ => trivial
  | .var v, _, ρ, hρ => Var.ok v ρ hρ
  | .global v, hs, _, _ => hg v hs
  | @ExprAt.ctor _ _ _ _ j _ _ v es _, hs, ρ, hρ => by
    refine ⟨fun e => ?_, Alts.okAlts_inj v _ (ExprsAt.ok es (sub_r hs) ρ hρ)⟩
    simp only [ExprAt.eval, Alts.index_inj]
    exact hs v.val (List.mem_append_left _ (by simp [e]))
  | .field _ k hk e _, hs, ρ, hρ => by
    have he := Alts.ok_view _ (ExprAt.ok e hs ρ hρ).2
    simp only [ExprAt.eval]
    exact Dens.ok_field _ k _ he
  | .index e k _, hs, ρ, hρ => Dens.ok_get _ k (ExprAt.ok e hs ρ hρ)
  | @ExprAt.update _ _ _ _ j _ _ e p _, hs, ρ, hρ => by
    have hx := ExprAt.ok e (sub_r (sub_l hs)) ρ hρ
    simp only [ExprAt.eval]
    refine ⟨fun h => ?_, Alts.okAlts_inj ⟨0, by simp⟩ _ (PatchAt.ok p (sub_r hs) ρ hρ _ ?_)⟩
    · rw [Alts.index_inj]
      exact hs 0 (List.mem_append_left _ (List.mem_append_left _ (by simp [h])))
    · revert hx
      generalize ExprAt.eval D D.get e ρ = x
      match x with
      | .inl y => exact fun h => (OkFields_iff _ _ _ _).1 h.2
  | .call f args, hs, ρ, hρ => by
    simp only [ExprAt.evs] at hs
    split at hs
    · exact requestPrim_ok D D.get f (by assumption) ρ _
    · exact (ExprAt.ok f (sub_l hs) ρ hρ) _ (ExprsAt.ok args (sub_r hs) ρ hρ)
  | .lam body, hs, ρ, hρ => fun xs hxs => ExprAt.ok body hs _ (Dens.ok_append xs ρ hxs hρ)
  | .let_ e body, hs, ρ, hρ => ExprAt.ok body (sub_r hs) _ ⟨ExprAt.ok e (sub_l hs) ρ hρ, hρ⟩
  | .case e cs hc _, hs, ρ, hρ => ClausesAt.ok cs (sub_r hs) ρ hρ _ (ExprAt.ok e (sub_l hs) ρ hρ) _
  | .list items _, hs, ρ, hρ => ItemsAt.ok items hs ρ hρ
  | .tuple es _, hs, ρ, hρ => ExprsAt.ok es hs ρ hρ
  | .bin op _ _ _, _, _, _ => ok_free _ op.free _
  | .not _, _, _, _ => ok_free _ rfl _
  | .neg _, _, _, _ => trivial
  | .prim p args h pl, _, _, _ => Prim.den_ok hi p pl args h
  | .close site env hΓ hF ht body, hs, ρ, hρ => by
    show Ok i okV _ (ExprAt.eval D D.get body (Ty.up _ hΓ (Ty.down _ hΓ (ExprsAt.eval D D.get env ρ))))
    erw [Ty.up_down]
    exact ExprAt.ok body (sub_r hs) _ (ExprsAt.ok env (sub_l hs) ρ hρ)
  | .closeRequest _ env hΓ hF _ _ body, hs, ρ, hρ => by
    intro xs hxs
    show Ok i okV _ (ExprAt.eval D D.get body (Ty.up _ hΓ (Ty.down _ hΓ (ExprsAt.eval D D.get env ρ))) xs)
    erw [Ty.up_down]
    exact ExprAt.ok body (sub_r hs) _ (ExprsAt.ok env (sub_l hs) ρ hρ) xs hxs
theorem ExprsAt.ok {Γ ts : List Ty} : (es : Exprs T G Γ ts) → (∀ k ∈ ExprsAt.evs i (D.evs i) es, okV k) →
    (ρ : Ty.dens T Γ) → Oks i okV Γ ρ → Oks i okV ts (ExprsAt.eval D D.get es ρ)
  | .nil, _, _, _ => trivial
  | .cons e es, hs, ρ, hρ => ⟨ExprAt.ok e (sub_l hs) ρ hρ, ExprsAt.ok es (sub_r hs) ρ hρ⟩
theorem ItemsAt.ok {Γ : List Ty} {t : Ty} : (items : Items T G Γ t) → (∀ k ∈ ItemsAt.evs i (D.evs i) items, okV k) →
    (ρ : Ty.dens T Γ) → Oks i okV Γ ρ → ∀ x ∈ ItemsAt.eval D D.get items ρ, Ok i okV t x
  | .nil, _, _, _, _, hx => by cases hx
  | .cons e es, hs, ρ, hρ, x, hx => by
    cases hx with
    | head => exact ExprAt.ok e (sub_l hs) ρ hρ
    | tail _ hx => exact ItemsAt.ok es (sub_r hs) ρ hρ x hx
theorem PatchAt.ok {Γ ts : List Ty} : (p : Patch T G Γ ts) → (∀ k ∈ PatchAt.evs i (D.evs i) p, okV k) →
    (ρ : Ty.dens T Γ) → Oks i okV Γ ρ → (xs : Ty.dens T ts) → Oks i okV ts xs →
    Oks i okV ts (PatchAt.eval D D.get p ρ xs)
  | .nil, _, _, _, (), _ => trivial
  | .keep rest, hs, ρ, hρ, (_, xs), hx => ⟨hx.1, PatchAt.ok rest hs ρ hρ xs hx.2⟩
  | .set e rest, hs, ρ, hρ, (_, xs), hx => ⟨ExprAt.ok e (sub_l hs) ρ hρ, PatchAt.ok rest (sub_r hs) ρ hρ xs hx.2⟩
theorem ClausesAt.ok {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : Clauses T G Γ t r sh ne) →
    (∀ k ∈ ClausesAt.evs i (D.evs i) cs, okV k) → (ρ : Ty.dens T Γ) → Oks i okV Γ ρ → (x : t.den T) → Ok i okV t x →
    (h : ∃ s ∈ sh, Shape.Matches t s x) → Ok i okV r (ClausesAt.eval D D.get cs ρ x h)
  | .nil, _, _, _, _, _, h => False.elim (by simp at h)
  | .cons p body rest, hs, ρ, hρ, x, hx, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      exact ExprAt.ok body (sub_l hs) _ (Dens.ok_append δ ρ (Pat.ok_match p x hm hx) hρ)
    · exact ClausesAt.ok rest (sub_r hs) ρ hρ x hx _
  | .guarded p guard body rest, hs, ρ, hρ, x, hx, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      split
      · exact ExprAt.ok body (sub_r (sub_l hs)) _ (Dens.ok_append δ ρ (Pat.ok_match p x hm hx) hρ)
      · exact ClausesAt.ok rest (sub_r hs) ρ hρ x hx h
    · exact ClausesAt.ok rest (sub_r hs) ρ hρ x hx h
end

end

theorem Defs.ok {i : Nat} {okV : Nat → Prop} (hi : UserDecl i) : {G : List Ty} → (D : Defs T G) → {t : Ty} →
    (v : Var G t) → (∀ k ∈ D.evsAt i v, okV k) → Ok i okV t (D.get v)
  | _ :: _, .snoc defs _ body, _, .here, hu => ExprAt.ok hi defs (fun v h => Defs.ok hi defs v h) body hu () trivial
  | _ :: _, .snoc defs _ _, _, .there v, hu => Defs.ok hi defs v hu

theorem Closure.ok_eval {i : Nat} {okV : Nat → Prop} (hi : UserDecl i) {t : Ty} (f : Closure T t)
    (hf : ∀ k ∈ f.evs i, okV k) (henv : Oks (T := T) i okV f.Γ (Ty.up _ f.source.hΓ f.env)) : Ok i okV t f.eval :=
  ExprAt.ok hi f.source.defs (Defs.ok hi f.source.defs) f.source.body hf _ henv

namespace ServiceV
variable (v : ServiceV T)

def quiet (i : Nat) : Bool :=
  !v.data.mentions i && !v.caller.mentions i &&
  v.machines.all (fun m => !m.key.mentions i && !m.state.mentions i && !(Ty.tuple m.entry.Γ).mentions i) &&
  v.commands.all (fun x => !x.payload.mentions i && !x.rejection.mentions i && !(Ty.tuple x.decide.Γ).mentions i) &&
  v.queries.all (fun q => !q.result.mentions i) &&
  v.ownCommands.all (fun x => !x.payload.mentions i && !x.rejection.mentions i && !(Ty.tuple x.decide.Γ).mentions i) &&
  v.ownQueries.all (fun q => !q.result.mentions i) &&
  v.reactions.all (fun x => !(Ty.tuple x.react.Γ).mentions i) &&
  v.subscriptions.all (fun sub => !sub.event.mentions i && !(Ty.tuple sub.wrap.Γ).mentions i)

def cascadeEvs (i : Nat) : List Nat :=
  v.machines.flatMap (·.entry.evs i) ++ v.reactions.flatMap (·.react.evs i) ++
    v.ownCommands.flatMap (·.decide.evs i)

end ServiceV

structure Quiet (i : Nat) (v : ServiceV T) : Prop where
  data : v.data.mentions i = false
  caller : v.caller.mentions i = false
  machines : ∀ m ∈ v.machines,
    m.key.mentions i = false ∧ m.state.mentions i = false ∧ (Ty.tuple m.entry.Γ).mentions i = false
  commands : ∀ x ∈ v.commands,
    x.payload.mentions i = false ∧ x.rejection.mentions i = false ∧ (Ty.tuple x.decide.Γ).mentions i = false
  queries : ∀ q ∈ v.queries, q.result.mentions i = false
  ownCommands : ∀ x ∈ v.ownCommands,
    x.payload.mentions i = false ∧ x.rejection.mentions i = false ∧ (Ty.tuple x.decide.Γ).mentions i = false
  ownQueries : ∀ q ∈ v.ownQueries, q.result.mentions i = false
  reactions : ∀ x ∈ v.reactions, (Ty.tuple x.react.Γ).mentions i = false
  subscriptions : ∀ sub ∈ v.subscriptions, sub.event.mentions i = false ∧ (Ty.tuple sub.wrap.Γ).mentions i = false

theorem quiet_facts {v : ServiceV T} {i : Nat} (h : v.quiet i = true) : Quiet i v := by
  simp only [ServiceV.quiet, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h4'⟩, h5'⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, fun m hm => by have := h3 m hm; simp_all, fun x hx => by have := h4 x hx; simp_all,
    fun q hq => by have := h5 q hq; simp_all, fun x hx => by have := h4' x hx; simp_all,
    fun q hq => by have := h5' q hq; simp_all, fun x hx => by have := h6 x hx; simp_all,
    fun x hx => by have := h7 x hx; simp_all⟩

section
variable {i : Nat} {okV : Nat → Prop}

theorem altIndex_up {k : Nat} {a : List Ty} (vs : List (Alt Ty)) (h : (Ty.adt k a vs).isStructureFree = true)
    (x : (Ty.adt k a vs).den0) : Alts.index (T := T) (Ty.up _ h x) = altIndex vs x :=
  view_up k a vs h x

theorem ok_variant {V : Option String} {ns : List Nat} {a : List Ty} {vs : List (Alt Ty)} : (t : Ty) →
    (h : t.isStructureFree = true) → (x : t.den0) → t = .adt i a vs → Ok (T := T) i (· ∈ ns) t (Ty.up t h x) →
    (ns.any fun n => variantName vs n == V) = false → variantOf t x ≠ V
  | _, h, x, rfl, hok, hns, hv => by
    have hm := hok.1 rfl
    rw [altIndex_up vs h x] at hm
    simp only [variantOf] at hv
    have := List.any_eq_false.1 hns _ hm
    simp [hv] at this

theorem oks_up_cons {t : Ty} {ts : List Ty} (h : (Ty.tuple (t :: ts)).isStructureFree = true) (x : t.den0)
    (xs : (Ty.tuple ts).den0) (hx : ∀ h' : t.isStructureFree = true, Ok (T := T) i okV t (Ty.up t h' x))
    (hxs : ∀ h' : (Ty.tuple ts).isStructureFree = true, Oks (T := T) i okV ts (Ty.up (.tuple ts) h' xs)) :
    Oks (T := T) i okV (t :: ts) (Ty.up (.tuple (t :: ts)) h (x, xs)) := by
  have ht : t.isStructureFree = true := by simp_all [Ty.isStructureFree, Ty.isStructureFrees]
  have hts : (Ty.tuple ts).isStructureFree = true := by simp_all [Ty.isStructureFree, Ty.isStructureFrees]
  erw [Ty.up_tuple t ts h ht hts]
  exact ⟨hx ht, hxs hts⟩

theorem down_list {t : Ty} (h : (Ty.list t).isStructureFree = true) (ht : t.isStructureFree = true) (xs : List (t.den T)) :
    Ty.down (.list t) h xs = xs.map (Ty.down t ht) := by
  unfold Ty.down; exact cast_list _ _ xs

theorem fn_events {ps : List Ty} {e : Ty} (f : Fun T (.fn ps (.list e))) (hps : (Ty.tuple ps).isStructureFree = true)
    (xs : (Ty.tuple ps).den0) (hf : ∀ z ∈ Ty.listItems (f.eval (Ty.up _ hps xs)), Ok i okV e z) :
    ∀ ev ∈ @id (List e.den0) (f.fn xs), ∀ h : e.isStructureFree = true, Ok (T := T) i okV e (Ty.up e h ev) := by
  intro ev hev he
  have hr : (Ty.list e).isStructureFree = true := he
  have e1 : @id (List e.den0) (f.fn xs) = (@id (List (e.den T)) (f.eval (Ty.up _ hps xs))).map (Ty.down e he) := by
    rw [Fun.fn_app f hps hr]
    exact down_list hr he _
  rw [e1] at hev
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hev
  rw [Ty.up_down]
  exact hf z hz

end

namespace Step

variable {v : ServiceV T} {i : Nat} {okV : Nat → Prop}

abbrev RequestOk (i : Nat) (okV : Nat → Prop) (req : RequestV T v.event) : Prop := Ok i okV (.dsl .request [v.event]) req

structure AccOk (i : Nat) (okV : Nat → Prop) (b : Bool) (a : Acc v) : Prop where
  events : ∀ ev ∈ a.events, ∀ h : v.event.isStructureFree = true, Ok (T := T) i okV v.event (Ty.up _ h ev)
  own : ∀ o ∈ a.own, RequestOk i okV (RequestV.own o.1)
  out : b = true → a.out = [] ∨ a.events ≠ []

theorem accOk_start (b : Bool) (s : State v) : AccOk i okV b ({ state := s } : Acc v) :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ => .inl rfl⟩

theorem start_ok {b : Bool} : (a : Acc v) → (reqs : List (Requester × RequestV T v.event)) → (hok : ∀ x ∈ reqs, ReqOk v x.2) →
    AccOk i okV b a → (∀ x ∈ reqs, RequestOk i okV x.2) → (b = true → a.events ≠ []) → AccOk i okV b (start a reqs hok)
  | _, [], _, ha, _, _ => ha
  | a, (_, .external _) :: reqs, _, ha, he, hb =>
    start_ok (a.request _ _ _) reqs _ ⟨ha.events, ha.own, fun hb' => .inr (hb hb')⟩
      (fun y hy => he y (List.mem_cons_of_mem _ hy)) hb
  | a, (snd, .own o) :: reqs, _, ha, he, hb =>
    start_ok _ reqs _ ⟨ha.events, fun o' ho => (List.mem_append.1 ho).elim (ha.own o')
        fun h => by rw [List.mem_singleton.1 h]; exact he (snd, .own o) List.mem_cons_self, ha.out⟩
      (fun y hy => he y (List.mem_cons_of_mem _ hy)) hb

section
variable (hi : UserDecl i) (hq : Quiet i v) (hc : ∀ k ∈ v.cascadeEvs i, okV k)
include hi hq hc

theorem enter_ok {m : MachineV T v.data v.event} (hm : m ∈ v.machines) (data : v.data.den0) (now : Int)
    (key : m.key.den0) (st : m.state.den0) : ∀ x ∈ (enter m data now key st).2, RequestOk i okV x.2 := by
  intro x hx
  simp only [enter, List.mem_map] at hx
  obtain ⟨req, heff, rfl⟩ := hx
  obtain ⟨hk, hs, hΓ⟩ := hq.machines m hm
  have hf := m.entry.ok_eval (okV := okV) hi (fun k hk' => hc k (by
    simp only [ServiceV.cascadeEvs, List.mem_append, List.mem_flatMap]
    exact .inl (.inl ⟨m, hm, hk'⟩))) (oks_free _ hΓ _)
  have hy := hf (Ty.up _ m.entry.hps (.inl (data, key, st, now, ()), ())) (oks_free _ (by
    simp [Ty.machineContext, Ty.mentionsL, Ty.mentions, Ty.mentionsLL, Ty.mentionsFields, hk, hs, hq.data]; (have := hi.ge; omega)) _)
  exact hy req heff

theorem reaction_ok {x : ReactionV T v.data v.event} (hx : x ∈ v.reactions) (ev : v.event.den0)
    (hev : ∀ h : v.event.isStructureFree = true, Ok (T := T) i okV v.event (Ty.up _ h ev)) (data : v.data.den0) (now : Int) :
    ∀ req ∈ x.requestsAt ev data now, RequestOk i okV req := by
  have hf := x.react.ok_eval (okV := okV) hi (fun k hk' => hc k (by
    simp only [ServiceV.cascadeEvs, List.mem_append, List.mem_flatMap]
    exact .inl (.inr ⟨x, hx, hk'⟩))) (oks_free _ (hq.reactions x hx) _)
  refine hf _ (oks_up_cons _ _ _ (fun _ => ok_free _ (by
    simp [Ty.reactionContext, Ty.mentionsL, Ty.mentions, Ty.mentionsLL, Ty.mentionsFields, hq.data]; (have := hi.ge; omega)) _)
    (fun _ => oks_up_cons _ _ _ hev (fun _ => trivial)))

theorem react_ok (s : State v) (ev : v.event.den0)
    (hev : ∀ h : v.event.isStructureFree = true, Ok (T := T) i okV v.event (Ty.up _ h ev)) :
    ∀ x ∈ (react s ev).2, RequestOk i okV x.2 := by
  let data := v.apply.fn (.inl (s.data, s.now, ()), ev, ())
  have hm := mem_reactMachines_effs data s.now ev s.machines
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨sm, hsm, h⟩ := hm x h
    simp only [machineStep, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, ⟨k, -, rfl⟩, h⟩ := h
    revert h
    unfold reactKey
    split
    · split
      · exact enter_ok hi hq hc (PerMachine.fst_mem hsm) _ _ _ _ x
      · intro h; cases h
    · exact enter_ok hi hq hc (PerMachine.fst_mem hsm) _ _ _ _ x
  · simp only [List.mem_flatMap, List.mem_map] at h
    obtain ⟨y, hy, req, heff, rfl⟩ := h
    exact reaction_ok hi hq hc hy ev hev data s.now req heff

theorem applyEvents_ok [Runnable v] {b : Bool} : (evs : List v.event.den0) →
    (∀ ev ∈ evs, ∀ h : v.event.isStructureFree = true, Ok (T := T) i okV v.event (Ty.up _ h ev)) →
    (a : Acc v) → AccOk i okV b a → AccOk i okV b (applyEvents a evs)
  | [], _, _, ha => ha
  | ev :: evs, hevs, a, ha => by
    rw [applyEvents_cons]
    refine applyEvents_ok evs (fun y hy => hevs y (by simp [hy])) _ ?_
    refine start_ok _ _ _ ?_ (react_ok hi hq hc a.state ev (hevs ev (by simp))) (fun _ => by simp [Acc.applied])
    refine ⟨fun e he => ?_, ha.own, fun _ => .inr (by simp [Acc.applied])⟩
    rcases List.mem_append.1 he with he | he
    · exact ha.events e he
    · simp only [List.mem_singleton] at he; subst he; exact hevs _ (by simp)

omit hi hq hc in
theorem result_events {ps : List Ty} {e j : Ty} (f : Fun T (.fn ps (.result (.list e) j)))
    (hps : (Ty.tuple ps).isStructureFree = true) (xs : (Ty.tuple ps).den0)
    (hf : Ok i okV (.result (.list e) j) (f.eval (Ty.up _ hps xs))) {evs : List e.den0}
    (h : f.fn xs = .inl (evs, ())) : ∀ ev ∈ evs, ∀ he : e.isStructureFree = true, Ok (T := T) i okV e (Ty.up e he ev) := by
  have hr : (Ty.result (.list e) j).isStructureFree = true := by
    have := f.ht; simp only [Ty.isStructureFree, Bool.and_eq_true] at this; exact this.2
  have hfs : (Ty.tuple [.list e]).isStructureFree = true := by simp_all [Ty.result, Ty.isStructureFree, Ty.isStructureFreess, Ty.isStructureFreeFields, Ty.isStructureFrees]
  have hy : f.eval (Ty.up _ hps xs) = Ty.up _ hr (.inl (evs, ())) := by
    rw [← h, Fun.fn_app f hps hr, Ty.up_down]
  rw [hy] at hf
  have hl : (Ty.list e).isStructureFree = true := by simp_all [Ty.isStructureFree, Ty.isStructureFrees]
  erw [Ty.up_inl 1 _ [⟨_, .list e⟩] [⟨"Error", [⟨none, j⟩]⟩] hr hfs, Ty.up_tuple (.list e) [] hfs hl rfl] at hf
  intro ev hev he
  have := hf.2.1
  erw [Ty.up_list e hl he] at this
  exact this _ (List.mem_map_of_mem hev)

theorem execCommand_ok [Runnable v] {b : Bool} (a : Acc v) (ha : AccOk i okV b a) {side : Side}
    (x : CommandEntry T v.data v.event side) (hcm : Ty.mentionsL i [side.commandContext v.data x.payload] = false)
    (hΓ : (Ty.tuple x.decide.Γ).mentions i = false) (hd : ∀ k ∈ x.decide.evs i, okV k)
    (cx : (side.commandContext v.data x.payload).den0) {r : Ran v x.rejection} (h : execCommand a x cx = .ok r) (a' : Acc v)
    (ha' : r = .accepted a' ∨ ∃ j, r = .rejected a' j) : AccOk i okV b a' := by
  have hf := x.decide.ok_eval (okV := okV) hi hd (oks_free _ hΓ _)
  have hps : (Ty.tuple [side.commandContext v.data x.payload]).isStructureFree = true := by
    have := x.decide.ht; simp only [Ty.isStructureFree, Bool.and_eq_true] at this; exact this.1
  have ha1 : AccOk i okV b ({ a with state := { a.state with fresh := a.state.fresh + 1 } } : Acc v) :=
    ⟨ha.events, ha.own, ha.out⟩
  simp only [execCommand] at h
  split at h
  · rename_i evs hdec
    split at h
    · cases h
    · cases h
      rcases ha' with h | ⟨_, h⟩ <;> cases h
      refine applyEvents_ok hi hq hc evs (result_events x.decide hps _ (hf _ (oks_free _ hcm _)) hdec) _ ha1
  · cases h; rcases ha' with h | ⟨_, h⟩ <;> cases h; exact ha1

theorem runCommand_ok [Runnable v] {b : Bool} (a : Acc v) (ha : AccOk i okV b a) (x : OwnCommandV T v.data v.event)
    (hx : x ∈ v.ownCommands) (hd : ∀ k ∈ x.decide.evs i, okV k)
    (payload : x.payload.den0) (onResponse : Fun T (Ty.fn [Ty.result Ty.nil x.rejection] (.list v.event)))
    (hoa : ∀ y, ∀ z ∈ Ty.listItems (onResponse.eval y), Ok i okV v.event z) {a' : Acc v}
    (h : runCommand a x payload onResponse = .ok a') : AccOk i okV b a' := by
  have hps : (Ty.tuple [Ty.result Ty.nil x.rejection]).isStructureFree = true := by
    have := onResponse.ht; simp only [Ty.isStructureFree, Bool.and_eq_true] at this; exact this.1
  simp only [runCommand, bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i r hr
    have hi1 := execCommand_ok hi hq hc a ha x (by simp [Side.commandContext, Ty.ownCommandContext, Ty.mentionsL, Ty.mentions, Ty.mentionsLL,
        Ty.mentionsFields, (hq.ownCommands x hx).1, hq.data]; (have := hi.ge; omega)) (hq.ownCommands x hx).2.2 hd _ hr
    split at h
    · cases h; exact applyEvents_ok hi hq hc _ (fn_events onResponse hps _ (hoa _)) _ (hi1 _ (.inl rfl))
    · cases h; exact applyEvents_ok hi hq hc _ (fn_events onResponse hps _ (hoa _)) _ (hi1 _ (.inr ⟨_, rfl⟩))

theorem runQuery_ok [Runnable v] {b : Bool} (a : Acc v) (ha : AccOk i okV b a) (x : OwnQueryV T v.data)
    (payload : x.payload.den0) (onResponse : Fun T (Ty.fn [x.result] (.list v.event)))
    (hoa : ∀ y, ∀ z ∈ Ty.listItems (onResponse.eval y), Ok i okV v.event z) {a' : Acc v}
    (h : runQuery a x payload onResponse = .ok a') : AccOk i okV b a' := by
  have hps : (Ty.tuple [x.result]).isStructureFree = true := by
    have := onResponse.ht; simp only [Ty.isStructureFree, Bool.and_eq_true] at this; exact this.1
  simp only [runQuery] at h
  split at h
  · cases h
  · cases h
    refine applyEvents_ok hi hq hc _ (fn_events onResponse hps _ (hoa _)) _ ?_
    exact ⟨ha.events, ha.own, ha.out⟩

end

section
variable (hi : UserDecl i) (hq : Quiet i v) (hc : ∀ k ∈ v.cascadeEvs i, okV k)
include hi hq hc

theorem runOwn_ok [Runnable v] {b : Bool} (a : Acc v) (ha : AccOk i okV b a) (req : OwnSend v)
    (he : RequestOk i okV (RequestV.own req.1)) {a' : Acc v} (h : runOwn a req = .ok a') : AccOk i okV b a' := by
  obtain ⟨req, _⟩ := req
  replace h := runOwn_cases h
  rcases h with ⟨x, hmem, _, _, onResponse, rfl, h⟩ | ⟨x, hmem, _, _, onResponse, rfl, h⟩
  · have hrej := (hq.ownCommands x hmem).2.1
    refine runCommand_ok hi hq hc a ha x hmem (fun k hk => hc k ?_) _ _ (he hrej) h
    simp only [ServiceV.cascadeEvs, List.mem_append, List.mem_flatMap]
    exact .inr ⟨x, hmem, hk⟩
  · exact runQuery_ok hi hq hc a ha x _ _ (he (hq.ownQueries x hmem)) h

theorem finish_ok [Runnable v] {b : Bool} (s0 : State v) (x : Acc v) (hx : AccOk i okV b x) :
    (∀ ev ∈ (finish s0 x).events, ∀ h : v.event.isStructureFree = true, Ok (T := T) i okV v.event (Ty.up _ h ev)) ∧
      (b = true → (finish s0 x).out = [] ∨ (finish s0 x).events ≠ []) := by
  unfold finish ended
  split
  · exact ⟨fun _ h => (by cases h), fun _ => .inl rfl⟩
  · rename_i a ha
    split
    · exact ⟨fun _ h => (by cases h), fun _ => .inl rfl⟩
    · have h := settle_keeps (AccOk i okV b) (fun a req rest hown ha a1 h1 =>
        runOwn_ok hi hq hc { a with own := rest } ⟨ha.events, fun o ho => ha.own o (by rw [hown]; exact List.mem_cons_of_mem _ ho),
          ha.out⟩ req (ha.own req (by rw [hown]; exact List.mem_cons_self)) h1) _ x hx _ ha
      exact ⟨h.events, h.out⟩

theorem fire_ok (s : State v) (t : Option (TimerRef v)) {r : State v × List (Requester × RequestV T v.event)} :
    fire s t = some r → ∀ x ∈ r.2, RequestOk i okV x.2 := fun h x hx => by
  obtain ⟨ms, hms, k, st, hx⟩ := mem_fire_eff h x hx
  exact enter_ok hi hq hc (PerMachine.fst_mem hms) _ _ _ _ x hx

end

def EntryOk (P : List (AnySite T)) (i : Nat) (okV : Nat → Prop) : Input v → Prop
  | .command k _ _ => ∀ n ∈ (v.commands.get k).decide.evs i, okV n
  | .query .. => True
  | .response _ ⟨t, _⟩ => t.mentions i = false ∧ ∀ s ∈ sitesOf P (.fn [t] (.list v.event)),
      (Ty.tuple s.1).mentions i = false ∧ ∀ n ∈ s.2.body.evs i (s.2.defs.evs i), okV n
  | .event k _ => ∀ n ∈ (v.subscriptions.get k).wrap.evs i, okV n
  | .clock _ | .timer _ => True

def _root_.Tazuna.Ir.Input.isClock : Input v → Bool
  | .clock _ | .timer _ => true
  | _ => false

theorem step_events [Runnable v] (hi : UserDecl i) (hq : Quiet i v) (hc : ∀ k ∈ v.cascadeEvs i, okV k) {P : List (AnySite T)}
    (s : State v) (hs : PendingInv P s) (x : Input v) (hx : EntryOk P i okV x) :
    (∀ ev ∈ (step v s x).events, ∀ h : v.event.isStructureFree = true, Ok (T := T) i okV v.event (Ty.up _ h ev)) ∧
      (x.isClock = false → (step v s x).out = [] ∨ (step v s x).events ≠ []) := by
  have fin : ∀ (s0 : State v) (y : Acc v), AccOk i okV true y →
      (∀ ev ∈ (finish s0 y).events, ∀ h : v.event.isStructureFree = true, Ok i okV v.event (Ty.up _ h ev)) ∧
        (x.isClock = false → (finish s0 y).out = [] ∨ (finish s0 y).events ≠ []) := fun s0 y hy =>
    let h := finish_ok hi hq hc s0 y hy
    ⟨h.1, fun _ => h.2 rfl⟩
  refine step_cases (fun _ _ => ⟨nofun, fun _ => .inl rfl⟩) (fun a hb => ?_)
  have hca := cascade_inv hb
  cases x with
  | command k caller payload =>
    have hmem : v.commands.get k ∈ v.commands := List.get_mem _ _
    have key : ∀ p : Ty, p.mentions i = false → Ty.mentionsL i [Ty.commandContext v.data v.caller p] = false :=
      fun p hp => by
        simp [Ty.commandContext, Ty.mentionsL, Ty.mentions, Ty.mentionsLL, Ty.mentionsFields, hp, hq.data, hq.caller]
        (have := hi.ge; omega)
    exact fin _ _ (execCommand_ok hi hq hc _ (accOk_start true s) (v.commands.get k) (key _ (hq.commands _ hmem).1)
      (hq.commands _ hmem).2.2 hx _ hca.2 _ (.inl rfl))
  | query => exact hca.elim
  | response to w =>
    obtain ⟨t, value⟩ := w
    obtain ⟨p, h, hp, -, rfl⟩ := hca
    refine fin _ _ ?_
    have hpm := List.mem_of_find?_eq_some hp
    have hsite := mem_sitesOf_self (hs.reach p hpm).1
    subst h
    obtain ⟨ht, hsites⟩ := hx
    obtain ⟨hΓ, hev⟩ := hsites _ hsite
    have hps : (Ty.tuple [responseTy p.request.result p.request.rejection]).isStructureFree = true := by
      have := p.request.onResponse.ht; simp only [Ty.isStructureFree, Bool.and_eq_true] at this; exact this.1
    have hf := p.request.onResponse.ok_eval (okV := okV) hi hev (oks_free _ hΓ _)
    exact applyEvents_ok hi hq hc _ (fn_events _ hps _ (hf _ (oks_free _ (by
      simp only [Ty.mentionsL, ht]; rfl) _))) _ (accOk_start true _)
  | event k value =>
    obtain rfl := hca
    refine fin _ _ (applyEvents_ok hi hq hc _ ?_ _ (accOk_start true _))
    intro ev hev he
    simp only [List.mem_singleton] at hev
    subst hev
    have hsub : v.subscriptions.get k ∈ v.subscriptions := List.get_mem _ _
    obtain ⟨hevt, hΓ⟩ := hq.subscriptions _ hsub
    have hps : (Ty.tuple [(v.subscriptions.get k).event]).isStructureFree = true := by
      have := (v.subscriptions.get k).wrap.ht; simp only [Ty.isStructureFree, Bool.and_eq_true] at this; exact this.1
    erw [Fun.fn_app _ hps he, Ty.up_down]
    exact Closure.ok_eval hi _ hx (oks_free _ hΓ _) _ (oks_free _ (by simp only [Ty.mentionsL, hevt]; rfl) _)
  | clock advance =>
    obtain ⟨s', reqs, -, hr, rfl⟩ := hca
    exact ⟨(finish_ok hi hq hc (b := false) _ _
      (start_ok _ reqs _ (accOk_start false s') (fire_ok hi hq hc _ _ hr) (fun h => by cases h))).1, fun h' => by cases h'⟩
  | timer t =>
    obtain ⟨s', reqs, -, hr, rfl⟩ := hca
    exact ⟨(finish_ok hi hq hc (b := false) _ _
      (start_ok _ reqs _ (accOk_start false s') (fire_ok hi hq hc _ _ hr) (fun h => by cases h))).1, fun h' => by cases h'⟩

end Step

section
variable (i : Nat) (ok : Nat → Bool)

mutual
/-- Whether a pattern can match a value whose values of the declaration `i` are built with constructors `ok` allows. -/
def Pat.live {t : Ty} {Δ : List Ty} : Pat T t Δ → Bool
  | @Pat.ctor _ j _ _ _ v ps => (j != i || ok v.val) && Pats.live ps
  | .tuple ps => Pats.live ps
  | .as p => Pat.live p
  | .wild | .bind | .int _ | .str _ | .bool _ => true
def Pats.live {ts : List Ty} {Δ : List Ty} : Pats T ts Δ → Bool
  | .nil => true
  | .cons p ps => Pat.live p && Pats.live ps
end

variable {G : List Ty} (D : Defs T G)

def ExprAt.okIn {Γ : List Ty} {t : Ty} (e : Expr T G Γ t) : Bool := (e.evs i (D.evs i)).all ok

mutual
/-- The kept functions an expression writes when its variables hold only allowed values, with those of every global it
reads (`ExprAt.uses`): a `let` or a `case` whose subject builds only allowed constructors keeps them allowed, and such a
`case` takes only the clauses an allowed value can match. -/
def ExprAt.liveSites {Γ : List Ty} {t : Ty} : Expr T G Γ t → List (AnySite T)
  | .let_ e body => if e.okIn i ok D then e.uses sitesC D ++ ExprAt.liveSites body else ExprAt.uses sitesC D (.let_ e body)
  | .case e cs hc pl => if e.okIn i ok D then e.uses sitesC D ++ ClausesAt.liveSites cs else ExprAt.uses sitesC D (.case e cs hc pl)
  | e => e.uses sitesC D
def ClausesAt.liveSites {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses T G Γ t r sh ne → List (AnySite T)
  | .nil => []
  | .cons p body rest => (if p.live i ok then ExprAt.liveSites body else []) ++ ClausesAt.liveSites rest
  | .guarded p g body rest => (if p.live i ok then g.uses sitesC D ++ ExprAt.liveSites body else []) ++
    ClausesAt.liveSites rest
end

def ExprAt.liveUses {Γ : List Ty} {t : Ty} : Expr T G Γ t → List (AnySite T)
  | .lam body => ExprAt.liveSites i ok D body
  | e => e.uses sitesC D

mutual
/-- Whether every value of the declaration `i` the expression's value holds is built with an allowed constructor,
whatever its variables hold: what a constructor, a `let`, a `case`, a list or a function returns, a global that builds
only allowed ones, or any value of a type that cannot hold one. -/
def ExprAt.pure {Γ : List Ty} {t : Ty} : Expr T G Γ t → Bool
  | @ExprAt.ctor _ _ _ _ j _ _ v es _ => (j != i || ok v.val) && ExprsAt.pure es
  | .tuple es _ => ExprsAt.pure es
  | .list items _ => ItemsAt.pure items
  | .let_ _ body => ExprAt.pure body
  | .lam body => ExprAt.pure body
  | .case _ cs _ _ => ClausesAt.pure cs
  | .global v => !t.mentions i || (D.evsAt i v).all ok
  | _ => !t.mentions i
def ExprsAt.pure {Γ ts : List Ty} : Exprs T G Γ ts → Bool
  | .nil => true
  | .cons e es => ExprAt.pure e && ExprsAt.pure es
def ItemsAt.pure {Γ : List Ty} {t : Ty} : Items T G Γ t → Bool
  | .nil => true
  | .cons e es => ExprAt.pure e && ItemsAt.pure es
def ClausesAt.pure {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : Clauses T G Γ t r sh ne → Bool
  | .nil => true
  | .cons _ body rest => ExprAt.pure body && ClausesAt.pure rest
  | .guarded _ _ body rest => ExprAt.pure body && ClausesAt.pure rest
end

def ExprAt.pureFn {Γ : List Ty} {t : Ty} : Expr T G Γ t → Bool
  | .lam body => ExprAt.pure i ok D body
  | _ => false

end

def RequestFun.liveUses (i : Nat) (ok : Nat → Bool) {ps : List Ty} {r : Ty} (f : RequestFun T ps r) : List (AnySite T) :=
  f.source.body.liveUses i ok f.source.defs

theorem Alts.index_inr {fs : Alt Ty} {vs : List (Alt Ty)} (y : Ty.alts T vs) :
    Alts.index (vs := fs :: vs) (.inr y) = Alts.index y + 1 := by
  simp only [Alts.index, Alts.view]

theorem Alts.index_proj : {vs : List (Alt Ty)} → (x : Ty.alts T vs) → (v : Fin vs.length) →
    {y : Ty.dens T (vs.get v).tys} → Alts.proj x v = some y → Alts.index x = v.val
  | _ :: _, .inl _, ⟨0, _⟩, _, _ => rfl
  | _ :: _, .inr y, ⟨k + 1, hk⟩, _, hp => by
    rw [Alts.index_inr, Alts.index_proj y ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hp]
  | _ :: _, .inl _, ⟨_ + 1, _⟩, _, hp => by cases hp
  | _ :: _, .inr _, ⟨0, _⟩, _, hp => by cases hp

section
variable {i : Nat} {okV : Nat → Prop} {ok : Nat → Bool}

mutual
theorem Pat.live_of_match (hok : ∀ k, okV k → ok k = true) {t : Ty} {Δ : List Ty} :
    (p : Pat T t Δ) → (x : t.den T) → {δ : Ty.dens T Δ} → p.match x = some δ → Ok i okV t x → p.live i ok = true
  | @Pat.ctor _ j _ _ _ v ps, x, _, hm, hx => by
    simp only [Pat.match, Option.bind_eq_some_iff] at hm
    obtain ⟨y, hy, hm⟩ := hm
    simp only [Pat.live, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
    refine ⟨?_, Pats.live_of_match hok ps y hm (Alts.ok_proj x v hy hx.2)⟩
    by_cases hj : j = i
    · have := hx.1 hj
      rw [Alts.index_proj x v hy] at this
      exact .inr (hok _ this)
    · exact .inl hj
  | .tuple ps, x, _, hm, hx => by
    simp only [Pat.live]
    exact Pats.live_of_match hok ps x hm hx
  | .as p, x, _, hm, hx => by
    simp only [Pat.match, Option.map_eq_some_iff] at hm
    obtain ⟨δ, hδ, -⟩ := hm
    simp only [Pat.live]
    exact Pat.live_of_match hok p x hδ hx
  | .wild, _, _, _, _ | .bind, _, _, _, _ | .int _, _, _, _, _ | .str _, _, _, _, _ | .bool _, _, _, _, _ => rfl
theorem Pats.live_of_match (hok : ∀ k, okV k → ok k = true) {ts : List Ty} {Δ : List Ty} :
    (ps : Pats T ts Δ) → (xs : Ty.dens T ts) → {δ : Ty.dens T Δ} → Pats.match ps xs = some δ → Oks i okV ts xs →
    Pats.live i ok ps = true
  | .nil, _, _, _, _ => rfl
  | .cons p ps, (x, xs), _, hm, h => by
    simp only [Pats.match, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨a, ha, b, hb, -⟩ := hm
    simp only [Pats.live, Bool.and_eq_true]
    exact ⟨Pat.live_of_match hok p x ha h.1, Pats.live_of_match hok ps xs hb h.2⟩
end

variable {G : List Ty} {D : Defs T G} (hi : UserDecl i) (hok : ∀ k, ok k = true → okV k)
include hi hok

set_option linter.unusedSectionVars false

mutual
theorem ExprAt.ok_pure {Γ : List Ty} {t : Ty} : (e : Expr T G Γ t) → ExprAt.pure i ok D e = true → (ρ : Ty.dens T Γ) →
    Ok i okV t (e.eval D D.get ρ)
  | @ExprAt.ctor _ _ _ _ j _ _ v es _, h, ρ => by
    simp only [ExprAt.pure, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
    refine ⟨fun e => ?_, Alts.okAlts_inj v _ (ExprsAt.ok_pure es h.2 ρ)⟩
    simp only [ExprAt.eval, Alts.index_inj]
    exact hok _ (h.1.resolve_left (fun hn => hn e))
  | .tuple es _, h, ρ => ExprsAt.ok_pure es h ρ
  | .list items _, h, ρ => ItemsAt.ok_pure items h ρ
  | .let_ _ body, h, _ => ExprAt.ok_pure body h _
  | .lam body, h, _ => fun _ _ => ExprAt.ok_pure body h _
  | .case _ cs _ _, h, ρ => ClausesAt.ok_pure cs h ρ _ _
  | .global v, h, _ => by
    simp only [ExprAt.pure, Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with h | h
    · exact ok_free _ h _
    · exact Defs.ok hi D v (fun k hk => hok k (List.all_eq_true.1 h k hk))
  | .int _, _, _ | .str _, _, _ | .neg _, _, _ | .bool _, _, _ => trivial
  | .var _, h, _ | .field .., h, _ | .index .., h, _ | .update .., h, _ | .call .., h, _ | .bin .., h, _
  | .not _, h, _ | .prim .., h, _ | .close .., h, _ | .closeRequest .., h, _ =>
    ok_free _ (by simpa [ExprAt.pure] using h) _
theorem ExprsAt.ok_pure {Γ ts : List Ty} : (es : Exprs T G Γ ts) → ExprsAt.pure i ok D es = true → (ρ : Ty.dens T Γ) →
    Oks i okV ts (ExprsAt.eval D D.get es ρ)
  | .nil, _, _ => trivial
  | .cons e es, h, ρ => by
    simp only [ExprsAt.pure, Bool.and_eq_true] at h
    exact ⟨ExprAt.ok_pure e h.1 ρ, ExprsAt.ok_pure es h.2 ρ⟩
theorem ItemsAt.ok_pure {Γ : List Ty} {t : Ty} : (items : Items T G Γ t) → ItemsAt.pure i ok D items = true →
    (ρ : Ty.dens T Γ) → ∀ x ∈ ItemsAt.eval D D.get items ρ, Ok i okV t x
  | .nil, _, _, _, hx => by cases hx
  | .cons e es, h, ρ, x, hx => by
    simp only [ItemsAt.pure, Bool.and_eq_true] at h
    cases hx with
    | head => exact ExprAt.ok_pure e h.1 ρ
    | tail _ hx => exact ItemsAt.ok_pure es h.2 ρ x hx
theorem ClausesAt.ok_pure {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : Clauses T G Γ t r sh ne) →
    ClausesAt.pure i ok D cs = true → (ρ : Ty.dens T Γ) → (x : t.den T) → (h : ∃ s ∈ sh, Shape.Matches t s x) →
    Ok i okV r (ClausesAt.eval D D.get cs ρ x h)
  | .nil, _, _, _, h => False.elim (by simp at h)
  | .cons p body rest, hp, ρ, x, h => by
    simp only [ClausesAt.pure, Bool.and_eq_true] at hp
    simp only [ClausesAt.eval]
    split
    · exact ExprAt.ok_pure body hp.1 _
    · exact ClausesAt.ok_pure rest hp.2 ρ x _
  | .guarded p g body rest, hp, ρ, x, h => by
    simp only [ClausesAt.pure, Bool.and_eq_true] at hp
    simp only [ClausesAt.eval]
    split
    · split
      · exact ExprAt.ok_pure body hp.1 _
      · exact ClausesAt.ok_pure rest hp.2 ρ x h
    · exact ClausesAt.ok_pure rest hp.2 ρ x h
end

theorem ExprAt.ok_pureFn {Γ ps : List Ty} {r : Ty} (e : Expr T G Γ (.fn ps r)) (h : ExprAt.pureFn i ok D e = true)
    (ρ : Ty.dens T Γ) (xs : Ty.dens T ps) : Ok i okV r (e.eval D D.get ρ xs) := by
  revert h
  unfold ExprAt.pureFn
  split
  · rename_i h1 h2
    simp only [Ty.fn.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    cases eq_of_heq h2
    intro h
    exact ExprAt.ok_pure hi hok _ h _
  · intro h; cases h

end

section
variable {i : Nat} {okV : Nat → Prop} {ok : Nat → Bool}
  {P : List (AnySite T)} {G : List Ty} {D : Defs T G}
  (hg : ∀ {t : Ty} (v : Var G t), (∀ s ∈ D.usesAt sitesC v, s ∈ P) → Reach P t (D.get v))
  (hi : UserDecl i) (hok : ∀ k, okV k ↔ ok k = true)
include hg hi hok

set_option linter.unusedSectionVars false

theorem ExprAt.okIn_ok {Γ : List Ty} {t : Ty} (e : Expr T G Γ t) (h : e.okIn i ok D = true) (ρ : Ty.dens T Γ)
    (hρ : Oks i okV Γ ρ) : Ok i okV t (e.eval D D.get ρ) :=
  ExprAt.ok hi D (Defs.ok hi D) e (fun k hk => (hok k).2 (List.all_eq_true.1 h k hk)) ρ hρ

theorem ExprAt.reach_uses {Γ : List Ty} {t : Ty} (e : Expr T G Γ t) (hs : ∀ s ∈ e.uses sitesC D, s ∈ P)
    (ρ : Ty.dens T Γ) (hρ : Reaches P Γ ρ) : Reach P t (e.eval D D.get ρ) := by
  simp only [ExprAt.uses, ExprAt.usesWith, sitesC] at hs
  exact ExprAt.reach P D D.get hg e (sub_l hs) (fun j hj s h => sub_r hs s (List.mem_flatMap.2 ⟨j, hj, h⟩)) ρ hρ

mutual
theorem ExprAt.reach_live {Γ : List Ty} {t : Ty} : (e : Expr T G Γ t) → (∀ s ∈ ExprAt.liveSites i ok D e, s ∈ P) →
    (ρ : Ty.dens T Γ) → Reaches P Γ ρ → Oks i okV Γ ρ →
    Reach P t (e.eval D D.get ρ)
  | .let_ e body, hs, ρ, hρ, hoρ => by
    simp only [ExprAt.liveSites] at hs
    by_cases hk : e.okIn i ok D = true
    · simp only [hk, ite_true] at hs
      have hx := ExprAt.reach_uses hg hi hok e (sub_l hs) ρ hρ
      simp only [ExprAt.eval]
      exact ExprAt.reach_live body (sub_r hs) _ ⟨hx, hρ⟩ ⟨ExprAt.okIn_ok hg hi hok e hk ρ hoρ, hoρ⟩
    · simp only [hk] at hs
      exact ExprAt.reach_uses hg hi hok _ hs ρ hρ
  | .case e cs hc _, hs, ρ, hρ, hoρ => by
    simp only [ExprAt.liveSites] at hs
    by_cases hk : e.okIn i ok D = true
    · simp only [hk, ite_true] at hs
      have hx := ExprAt.reach_uses hg hi hok e (sub_l hs) ρ hρ
      simp only [ExprAt.eval]
      exact ClausesAt.reach_live cs (sub_r hs) ρ hρ hoρ _ hx (ExprAt.okIn_ok hg hi hok e hk ρ hoρ) _
    · simp only [hk] at hs
      exact ExprAt.reach_uses hg hi hok _ hs ρ hρ
  | .int _, hs, ρ, hρ, _ | .str _, hs, ρ, hρ, _ | .var _, hs, ρ, hρ, _
  | .global _, hs, ρ, hρ, _ | .ctor .., hs, ρ, hρ, _ | .field .., hs, ρ, hρ, _
  | .index .., hs, ρ, hρ, _ | .update .., hs, ρ, hρ, _ | .call .., hs, ρ, hρ, _
  | .lam _, hs, ρ, hρ, _ | .list _ _, hs, ρ, hρ, _ | .tuple _ _, hs, ρ, hρ, _
  | .bin .., hs, ρ, hρ, _ | .not _, hs, ρ, hρ, _ | .neg _, hs, ρ, hρ, _
  | .prim .., hs, ρ, hρ, _ | .close .., hs, ρ, hρ, _ | .closeRequest .., hs, ρ, hρ, _ | .bool _, hs, ρ, hρ, _ =>
    ExprAt.reach_uses hg hi hok _ hs ρ hρ
theorem ClausesAt.reach_live {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} :
    (cs : Clauses T G Γ t r sh ne) → (∀ s ∈ ClausesAt.liveSites i ok D cs, s ∈ P) →
    (ρ : Ty.dens T Γ) →
    Reaches P Γ ρ → Oks i okV Γ ρ → (x : t.den T) → Reach P t x → Ok i okV t x →
    (h : ∃ s ∈ sh, Shape.Matches t s x) → Reach P r (ClausesAt.eval D D.get cs ρ x h)
  | .nil, _, _, _, _, _, _, _, h => False.elim (by simp at h)
  | .cons p body rest, hs, ρ, hρ, hoρ, x, hx, hox, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      have hl := Pat.live_of_match (fun k => (hok k).1) p x hm hox
      simp only [ClausesAt.liveSites, hl, ite_true] at hs
      exact ExprAt.reach_live body (sub_l hs) _
        (Dens.reach_append P δ ρ (Pat.reach_match P p x hm hx) hρ)
        (Dens.ok_append δ ρ (Pat.ok_match p x hm hox) hoρ)
    · simp only [ClausesAt.liveSites] at hs
      exact ClausesAt.reach_live rest (sub_r hs) ρ hρ hoρ x hx hox _
  | .guarded p guard body rest, hs, ρ, hρ, hoρ, x, hx, hox, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      have hl := Pat.live_of_match (fun k => (hok k).1) p x hm hox
      simp only [ClausesAt.liveSites, hl, ite_true] at hs
      split
      · exact ExprAt.reach_live body (sub_r (sub_l hs)) _
          (Dens.reach_append P δ ρ (Pat.reach_match P p x hm hx) hρ)
          (Dens.ok_append δ ρ (Pat.ok_match p x hm hox) hoρ)
      · exact ClausesAt.reach_live rest (sub_r hs) ρ hρ hoρ x hx hox h
    · simp only [ClausesAt.liveSites] at hs
      exact ClausesAt.reach_live rest (sub_r hs) ρ hρ hoρ x hx hox h
end

end

theorem RequestFun.reach_live {i : Nat} {okV : Nat → Prop} {ok : Nat → Bool} (hi : UserDecl i)
    (hok : ∀ k, okV k ↔ ok k = true) {P' : List (AnySite T)} {ps : List Ty} {r : Ty}
    (f : RequestFun T ps r) (hP' : ∀ s ∈ f.liveUses i ok, s ∈ P')
    (hΓ : (Ty.tuple f.Γ).mentions i = false) (xs : (Ty.tuple ps).den0) (hxs : Oks (T := T) i okV ps (Ty.up _ f.hps xs)) :
    Tazuna.Ir.Reach P' r (f.apply xs) := by
  have hg : ∀ {t : Ty} (v : Var f.source.G t), (∀ s ∈ f.source.defs.usesAt sitesC v, s ∈ P') →
      Tazuna.Ir.Reach P' t (f.source.defs.get v) := fun v h => Defs.reach P' f.source.defs v h
  unfold RequestFun.apply Closure.eval
  unfold RequestFun.liveUses at hP'
  revert hP'
  generalize f.source.body = body
  intro hP'
  have hρ : Reaches P' f.Γ (Ty.up _ f.source.hΓ f.env) := reach_isStructureFree P' (.tuple f.Γ) f.source.hΓ _
  have hps : Reaches P' ps (Ty.up _ f.hps xs) := reach_isStructureFree P' (.tuple ps) f.hps _
  have hdflt : (∀ s ∈ body.uses sitesC f.source.defs, s ∈ P') → Tazuna.Ir.Reach P' r
      (body.eval f.source.defs f.source.defs.get (Ty.up _ f.source.hΓ f.env) (Ty.up _ f.hps xs)) := fun h => by
    simp only [ExprAt.uses, ExprAt.usesWith, sitesC] at h
    exact ExprAt.reach P' f.source.defs f.source.defs.get hg body (sub_l h)
      (fun j hj s hs => sub_r h s (List.mem_flatMap.2 ⟨j, hj, hs⟩)) _ hρ _ hps
  unfold ExprAt.liveUses at hP'
  revert hP' hdflt
  split
  · rename_i h1 h2
    simp only [Ty.fn.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    cases eq_of_heq h2
    intro hP' _
    simp only [ExprAt.eval]
    exact ExprAt.reach_live hg hi hok _ hP' _ (Dens.reach_append P' (Ty.up _ f.hps xs) _ hps hρ)
      (Dens.ok_append _ _ hxs (oks_free _ hΓ _))
  · intro hP' hdflt
    exact hdflt hP'

/-- The declaration of a custom type of the program's own whose variants hold no value of it, and the variant a value
of it is. -/
def stateIndex : (t : Ty) → t.den0 → Option (Nat × Nat)
  | .adt j _ vs, x => if decide (UserDecl j) && !Ty.mentionsLL j vs then some (j, altIndex vs x) else none
  | _, _ => none

/-- For a machine whose state is such a type `j` (`stateIndex`): `j` and the states a step without a clock line can
enter, its `initial` and those its `on` builds, where `on` returns only states it builds (`ExprAt.pureFn`) and no other
value its `entry` reads can hold a state. -/
def MachineV.enters {d e : Ty} (m : MachineV T d e) : Option (Nat × List Nat) :=
  (stateIndex m.state m.initial).bind fun (j, k) =>
    let ns := k :: m.on.evs j
    if !m.key.mentions j && !d.mentions j && !(Ty.tuple m.entry.Γ).mentions j &&
        m.on.source.body.pureFn j (fun n => ns.contains n) m.on.source.defs then some (j, ns) else none

/-- The kept functions a machine's `entry` can write in a step: every one at a clock line, where a timer may enter
any state; else those it writes for the states the step can enter (`MachineV.enters`). -/
def MachineV.liveSites {d e : Ty} (m : MachineV T d e) (clock : Bool) : List (AnySite T) :=
  match clock, m.enters with
  | false, some (j, ns) => m.entry.liveUses j (fun n => ns.contains n)
  | _, _ => m.entry.uses sitesC

theorem stateIndex_some : {t : Ty} → {x : t.den0} → {j k : Nat} → stateIndex t x = some (j, k) →
    UserDecl j ∧ ∀ (okV : Nat → Prop), okV k → ∀ h : t.isStructureFree = true, Ok (T := T) j okV t (Ty.up t h x)
  | .adt j' a vs, x, j, k, hs => by
    simp only [stateIndex] at hs
    split at hs
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
      refine ⟨hc.1, fun okV hk h => ⟨fun _ => by rw [altIndex_up vs h x]; exact hk, ?_⟩⟩
      exact okAlts_free vs hc.2 _
    · cases hs
  | .int, _, _, _, hs | .str, _, _, _, hs | .param _, _, _, _, hs | .point _, _, _, _, hs | .id, _, _, _, hs
  | .list _, _, _, _, hs | .bag _, _, _, _, hs | .table .., _, _, _, hs | .tuple _, _, _, _, hs
  | .fn .., _, _, _, hs | .dsl .., _, _, _, hs => by cases hs

theorem MachineV.enters_some {d e : Ty} {m : MachineV T d e} {j : Nat} {ns : List Nat} (h : m.enters = some (j, ns)) :
    UserDecl j ∧ (∀ hs : m.state.isStructureFree = true, Ok (T := T) j (· ∈ ns) m.state (Ty.up _ hs m.initial)) ∧
      m.key.mentions j = false ∧ d.mentions j = false ∧ (Ty.tuple m.entry.Γ).mentions j = false ∧
      m.on.source.body.pureFn j (fun n => ns.contains n) m.on.source.defs = true := by
  unfold MachineV.enters at h
  obtain ⟨⟨j', k⟩, hs, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨hk, hr⟩, hΓ⟩, hp⟩ := hc
    obtain ⟨hUser, hok⟩ := stateIndex_some hs
    exact ⟨hUser, hok _ (List.mem_cons_self ..), hk, hr, hΓ, hp⟩
  · cases h

theorem MachineV.on_enters {d e : Ty} {m : MachineV T d e} {j : Nat} {ns : List Nat} (hm : m.enters = some (j, ns))
    (xs : (Ty.tuple [Ty.machineContext d m.key m.state, e]).den0) {s : m.state.den0}
    (h : m.on.fn xs = .inr (.inl (s, ()))) (hs : m.state.isStructureFree = true) : Ok (T := T) j (· ∈ ns) m.state (Ty.up _ hs s) := by
  obtain ⟨hUser, -, -, -, -, hp⟩ := MachineV.enters_some hm
  have hps : (Ty.tuple [Ty.machineContext d m.key m.state, e]).isStructureFree = true := by
    have := m.on.ht; simp only [Ty.isStructureFree, Bool.and_eq_true] at this; exact this.1
  have hr : (Ty.next m.state).isStructureFree = true := by
    have := m.on.ht; simp only [Ty.isStructureFree, Bool.and_eq_true] at this; exact this.2
  have hok := ExprAt.ok_pureFn (okV := (· ∈ ns)) hUser (fun k hk => List.mem_of_elem_eq_true hk) m.on.source.body hp
    (Ty.up _ m.on.source.hΓ m.on.env) (Ty.up _ hps xs)
  have hy : m.on.eval (Ty.up _ hps xs) = Ty.up _ hr (.inr (.inl (s, ()))) := by
    rw [← h, Fun.fn_app m.on hps hr, Ty.up_down]
  change Ok j _ _ (m.on.eval (Ty.up _ hps xs)) at hok
  rw [hy] at hok
  have hvs : (Ty.adt 5 [m.state] [⟨"Enter", [⟨none, m.state⟩]⟩]).isStructureFree = true := by simp_all [Ty.next, Ty.isStructureFree, Ty.isStructureFreess, Ty.isStructureFreeFields]
  have hfs : (Ty.tuple [m.state]).isStructureFree = true := by simp_all [Ty.isStructureFree, Ty.isStructureFrees]
  erw [Ty.up_inr 5 [m.state] [] [⟨"Enter", [⟨none, m.state⟩]⟩] hr hvs, Ty.up_inl 5 [m.state] [⟨_, m.state⟩] [] hvs hfs,
    Ty.up_tuple m.state [] hfs hs rfl] at hok
  exact hok.2.1

theorem MachineV.reach_live_entryAt {d e : Ty} (m : MachineV T d e) {P' : List (AnySite T)} {j : Nat} {ns : List Nat}
    (he : m.enters = some (j, ns))
    (hP' : ∀ s ∈ m.entry.liveUses j (fun n => ns.contains n), s ∈ P') (key : m.key.den0) (st : m.state.den0)
    (data : d.den0) (now : Int) (hst : ∀ h : m.state.isStructureFree = true, Ok (T := T) j (· ∈ ns) m.state (Ty.up _ h st)) :
    ∀ req ∈ m.entryAt key st data now, req.Reach P' := by
  obtain ⟨hUser, -, hk, hr, hΓ, -⟩ := MachineV.enters_some he
  have hx := RequestFun.reach_live hUser (fun k => ⟨List.elem_eq_true_of_mem, List.mem_of_elem_eq_true⟩)
    m.entry hP' hΓ (.inl (data, key, st, now, ()), ()) (by
      refine oks_up_cons _ _ _ (fun hc => ?_) (fun _ => trivial)
      have hfs : (Ty.tuple [d, m.key, m.state, .point .ms]).isStructureFree = true := by
        simp_all [Ty.machineContext, Ty.isStructureFree, Ty.isStructureFreess, Ty.isStructureFreeFields, Ty.isStructureFrees]
      erw [Ty.up_inl 7 _ [⟨_, d⟩, ⟨_, m.key⟩, ⟨_, m.state⟩, ⟨_, .point .ms⟩] [] hc hfs]
      refine ⟨fun h8 => absurd h8 (by (have := hUser.ge; omega)), ?_⟩
      show OkFields _ _ _ _
      rw [OkFields_iff]; erw [Fields.toDens_ofDens]
      exact oks_up_cons _ _ _ (fun _ => ok_free _ hr _) (fun _ => oks_up_cons _ _ _ (fun _ => ok_free _ hk _) (fun _ =>
        oks_up_cons _ _ _ hst (fun _ => oks_up_cons _ _ _ (fun _ => trivial) (fun _ => trivial)))))
  exact hx

def ServiceV.liveSites (v : ServiceV T) (i : Nat) (ok : Nat → Bool) (clock : Bool) : List (AnySite T) :=
  v.machines.flatMap (·.liveSites clock) ++ v.reactions.flatMap (·.react.liveUses i ok)

namespace Step

variable {v : ServiceV T} {i : Nat} {okV : Nat → Prop} {ok : Nat → Bool}
  {P : List (AnySite T)}

section
variable (hi : UserDecl i) (hq : Quiet i v) (hc : ∀ k ∈ v.cascadeEvs i, okV k) (hv : v.Reach P)
  (hok : ∀ k, okV k ↔ ok k = true) {clock : Bool} {P' : List (AnySite T)} (hP' : ∀ s ∈ v.liveSites i ok clock, s ∈ P')
include hi hq hc hv hok hP'

set_option linter.unusedSectionVars false

theorem enter_live {m : MachineV T v.data v.event} (hm : m ∈ v.machines) (data : v.data.den0) (now : Int)
    (key : m.key.den0) (st : m.state.den0) (hst : clock = false → ∀ j ns, m.enters = some (j, ns) →
      ∀ h : m.state.isStructureFree = true, Ok (T := T) j (· ∈ ns) m.state (Ty.up _ h st)) :
    RequestsReach P' (enter m data now key st).2 := by
  intro x hx
  simp only [enter, List.mem_map] at hx
  obtain ⟨req, heff, rfl⟩ := hx
  have hin : ∀ s ∈ m.liveSites clock, s ∈ P' := fun s hs => hP' s (by
    simp only [ServiceV.liveSites, List.mem_append, List.mem_flatMap]; exact .inl ⟨m, hm, hs⟩)
  revert hin
  unfold MachineV.liveSites
  split
  · rename_i j ns hen
    intro hin
    exact MachineV.reach_live_entryAt m hen hin key st data now (hst rfl j ns hen) req heff
  · intro hin
    exact MachineV.reach_entryAt P' m hin key st data now req heff

theorem react_live (s : State v) (ev : v.event.den0)
    (hev : ∀ h : v.event.isStructureFree = true, Ok (T := T) i okV v.event (Ty.up _ h ev)) : RequestsReach P' (react s ev).2 := by
  let data := v.apply.fn (.inl (s.data, s.now, ()), ev, ())
  have hm := mem_reactMachines_effs data s.now ev s.machines
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · obtain ⟨sm, hsm, h⟩ := hm x h
    simp only [machineStep, List.mem_flatMap, List.mem_map] at h
    obtain ⟨_, ⟨k, -, rfl⟩, h⟩ := h
    revert h
    unfold reactKey
    split
    · split
      · rename_i hon
        exact enter_live hi hq hc hv hok hP' (PerMachine.fst_mem hsm) _ _ _ _
          (fun _ _ _ hen hs => MachineV.on_enters hen _ hon hs) x
      · intro h; cases h
    · exact enter_live hi hq hc hv hok hP' (PerMachine.fst_mem hsm) _ _ _ _
        (fun _ _ _ hen hs => (MachineV.enters_some hen).2.1 hs) x
  · simp only [List.mem_flatMap, List.mem_map] at h
    obtain ⟨y, hy, req, heff, rfl⟩ := h
    have hr := RequestFun.reach_live hi hok y.react (fun s hs => hP' s (by
      simp only [ServiceV.liveSites, List.mem_append, List.mem_flatMap]; exact .inr ⟨y, hy, hs⟩))
      (hq.reactions y hy) (.inl (data, s.now, ()), ev, ()) (oks_up_cons _ _ _ (fun _ => ok_free _ (by
        simp [Ty.reactionContext, Ty.mentionsL, Ty.mentions, Ty.mentionsLL, Ty.mentionsFields, hq.data]; (have := hi.ge; omega)) _)
        (fun _ => oks_up_cons _ _ _ hev (fun _ => trivial)))
    exact hr req heff

theorem applyEvents_live [Runnable v] : (evs : List v.event.den0) →
    (∀ ev ∈ evs, ∀ h : v.event.isStructureFree = true, Ok (T := T) i okV v.event (Ty.up _ h ev)) →
    (a : Acc v) → QueueOk P' a → QueueOk P' (applyEvents a evs)
  | [], _, _, ha => ha
  | ev :: evs, hevs, a, ha => by
    rw [applyEvents_cons]
    exact applyEvents_live evs (fun y hy => hevs y (by simp [hy])) _
      (start_queue _ _ _ ha (react_live hi hq hc hv hok hP' a.state ev (hevs ev (by simp))))

theorem execCommand_live [Runnable v] (a : Acc v) (hqa : QueueOk P' a) {side : Side}
    (x : CommandEntry T v.data v.event side) (hcm : Ty.mentionsL i [side.commandContext v.data x.payload] = false)
    (hΓ : (Ty.tuple x.decide.Γ).mentions i = false) (hd : ∀ k ∈ x.decide.evs i, okV k)
    (cx : (side.commandContext v.data x.payload).den0) {r : Ran v x.rejection}
    (h : execCommand a x cx = .ok r) (a' : Acc v) (ha' : r = .accepted a' ∨ ∃ j, r = .rejected a' j) :
    QueueOk P' a' := by
  have hf := x.decide.ok_eval (okV := okV) hi hd (oks_free _ hΓ _)
  have hps : (Ty.tuple [side.commandContext v.data x.payload]).isStructureFree = true := by
    have := x.decide.ht; simp only [Ty.isStructureFree, Bool.and_eq_true] at this; exact this.1
  simp only [execCommand] at h
  split at h
  · rename_i evs hdec
    split at h
    · cases h
    · cases h
      rcases ha' with h | ⟨_, h⟩ <;> cases h
      exact applyEvents_live hi hq hc hv hok hP' evs (result_events x.decide hps _ (hf _ (oks_free _ hcm _))
        hdec) { a with state := { a.state with fresh := a.state.fresh + 1 } } hqa
  · cases h; rcases ha' with h | ⟨_, h⟩ <;> cases h; exact hqa

theorem runOwn_live [Runnable v] (a : Acc v) (hqa : QueueOk P' a) (req : OwnSend v)
    (he : RequestOk i okV (RequestV.own req.1)) {a' : Acc v} (h : runOwn a req = .ok a') : QueueOk P' a' := by
  obtain ⟨req, _⟩ := req
  replace h := runOwn_cases h
  rcases h with ⟨x, hmem, _, _, onResponse, rfl, h⟩ | ⟨x, hmem, _, _, onResponse, rfl, h⟩
  · have hrej := (hq.ownCommands x hmem).2.1
    have hd : ∀ k ∈ x.decide.evs i, okV k := fun k hk => hc k (by
      simp only [ServiceV.cascadeEvs, List.mem_append, List.mem_flatMap]
      exact .inr ⟨x, hmem, hk⟩)
    have hps : (Ty.tuple [Ty.result Ty.nil x.rejection]).isStructureFree = true := by
      have := onResponse.ht; simp only [Ty.isStructureFree, Bool.and_eq_true] at this; exact this.1
    simp only [runCommand, bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    · rename_i r hr
      have hcm : Ty.mentionsL i [Ty.ownCommandContext v.data x.payload] = false := by
        simp [Ty.ownCommandContext, Ty.mentionsL, Ty.mentions, Ty.mentionsLL, Ty.mentionsFields,
          (hq.ownCommands x hmem).1, hq.data]; (have := hi.ge; omega)
      have hl := execCommand_live hi hq hc hv hok hP' a hqa x hcm (hq.ownCommands x hmem).2.2 hd _ hr
      split at h
      · cases h; exact applyEvents_live hi hq hc hv hok hP' _ (fn_events _ hps _ (he hrej _)) _ (hl _ (.inl rfl))
      · cases h
        exact applyEvents_live hi hq hc hv hok hP' _ (fn_events _ hps _ (he hrej _)) _ (hl _ (.inr ⟨_, rfl⟩))
  · have hps : (Ty.tuple [x.result]).isStructureFree = true := by
      have := onResponse.ht; simp only [Ty.isStructureFree, Bool.and_eq_true] at this; exact this.1
    simp only [runQuery] at h
    split at h
    · cases h
    · cases h
      exact applyEvents_live hi hq hc hv hok hP' _ (fn_events _ hps _ (he (hq.ownQueries x hmem) _)) a hqa

def LiveOk (i : Nat) (okV : Nat → Prop) (P' : List (AnySite T)) (a : Acc v) : Prop := AccOk i okV false a ∧ QueueOk P' a

theorem liveOk_runOwn [Runnable v] (a : Acc v) (ha : LiveOk i okV P' a) (req : OwnSend v)
    (he : RequestOk i okV (RequestV.own req.1)) {a' : Acc v} (h : runOwn a req = .ok a') : LiveOk i okV P' a' :=
  ⟨runOwn_ok hi hq hc a ha.1 req he h, runOwn_live hi hq hc hv hok hP' a ha.2 req he h⟩

theorem fire_live (hcl : clock = true) (s : State v) (t : Option (TimerRef v))
    {r : State v × List (Requester × RequestV T v.event)} : fire s t = some r → RequestsReach P' r.2 := fun h x hx => by
  obtain ⟨ms, hms, k, st, hx⟩ := mem_fire_eff h x hx
  exact enter_live hi hq hc hv hok hP' (PerMachine.fst_mem hms) _ _ _ _
    (fun h => absurd (hcl.symm.trans h) (by decide)) x hx

end

end Step

/-- The declaration of the service's event type, a custom type of the spec's own; none for any other type. -/
def eventDecl (v : ServiceV T) : Option Nat :=
  match v.event with
  | .adt i _ _ => if UserDecl i then some i else none
  | _ => none

theorem eventDecl_some {v : ServiceV T} {i : Nat} (h : eventDecl v = some i) : UserDecl i ∧ ∃ a vs, v.event = .adt i a vs := by
  unfold eventDecl at h
  split at h
  · rename_i j a vs he
    split at h
    · rename_i hle; cases h; exact ⟨hle, a, vs, he⟩
    · cases h
  · cases h

/-- The sites that make the events a step writes: each command's and own command's `decide`, and each `on_response`.
A subscription's `wrap` is none: the event it makes of an event line's value is applied, never written. -/
def eventSites (P : List (AnySite T)) (v : ServiceV T) : List (AnySite T) :=
  v.commands.map (·.decide.asSite) ++ v.ownCommands.map (·.decide.asSite) ++
    P.filter fun s => match s.t with
      | .fn [_] r => r == .list v.event
      | _ => false

/-- The constructors of the declaration `i` a site's body can build. -/
def AnySite.evs (i : Nat) (s : AnySite T) : List Nat := s.source.body.evs i (s.source.defs.evs i)

/-- Whether a site neither captures nor takes a value that can hold one of the declaration `i`, so each such value it
returns is one its body builds. -/
def AnySite.quiet (i : Nat) (s : AnySite T) : Bool :=
  !(Ty.tuple s.Γ).mentions i && match s.t with
    | .fn ps _ => !Ty.mentionsL i ps
    | _ => true

/-- The variants of `t` whose index `keep` keeps, in their order; every variant of a type that is no custom type. -/
def variantsWhere (keep : Nat → Bool) : Ty → List (Option String)
  | .adt _ _ vs => ((List.range vs.length).filter keep).map (variantName vs)
  | t => variantsOf t

/-- The variants of the service's events a step can write, in their order: of an event type of the spec's own whose
event sites (`eventSites`) are all quiet, those the sites' bodies build; otherwise every variant. -/
def writtenVariants (P : List (AnySite T)) (v : ServiceV T) : List (Option String) :=
  match eventDecl v with
  | some i =>
    if (eventSites P v).all (·.quiet i) then variantsWhere (fun k => ((eventSites P v).flatMap (·.evs i)).contains k) v.event
    else variantsOf v.event
  | none => variantsOf v.event

theorem variantOf_where {i : Nat} {ns : List Nat} : (t : Ty) → (h : t.isStructureFree = true) → (x : t.den0) →
    (∃ a vs, t = .adt i a vs) → Ok (T := T) i (· ∈ ns) t (Ty.up t h x) → variantOf t x ∈ variantsWhere (fun k => ns.contains k) t := by
  intro t h x ⟨a, vs, he⟩ hok
  subst he
  have hm := hok.1 rfl
  rw [altIndex_up vs h x] at hm
  exact List.mem_map.2 ⟨altIndex vs x, List.mem_filter.2 ⟨List.mem_range.2 (altIndex_lt vs x), by simpa using hm⟩, rfl⟩

namespace Step

variable {v : ServiceV T} {P : List (AnySite T)} {i : Nat} {okV : Nat → Prop}

/-- What makes the events a site returns built only with constructors `okV` allows. -/
structure SiteOk (i : Nat) (okV : Nat → Prop) (s : AnySite T) : Prop where
  env : (Ty.tuple s.Γ).mentions i = false
  params : ∀ ps r, s.t = .fn ps r → Ty.mentionsL i ps = false
  evs : ∀ k ∈ s.evs i, okV k

/-- `a`'s events after `pre` are built only with constructors `okV` allows. -/
def EventsOk (i : Nat) (okV : Nat → Prop) (pre : List v.event.den0) (a : Acc v) : Prop :=
  ∃ rest, a.events = pre ++ rest ∧ ∀ ev ∈ rest, ∀ h : v.event.isStructureFree = true, Ok (T := T) i okV v.event (Ty.up _ h ev)

theorem start_events : (a : Acc v) → (reqs : List (Requester × RequestV T v.event)) → (hok : ∀ x ∈ reqs, ReqOk v x.2) →
    (start a reqs hok).events = a.events
  | _, [], _ => rfl
  | _, (_, .external _) :: reqs, _ => start_events _ reqs _
  | _, (_, .own _) :: reqs, _ => start_events _ reqs _

theorem applyEvents_eventsOk [Runnable v] {pre : List v.event.den0} : (evs : List v.event.den0) →
    (∀ ev ∈ evs, ∀ h : v.event.isStructureFree = true, Ok (T := T) i okV v.event (Ty.up _ h ev)) →
    (a : Acc v) → EventsOk i okV pre a → EventsOk i okV pre (applyEvents a evs)
  | [], _, _, ha => ha
  | ev :: evs, hevs, a, ⟨rest, he, hr⟩ => by
    rw [applyEvents_cons]
    refine applyEvents_eventsOk evs (fun y hy => hevs y (List.mem_cons_of_mem _ hy)) _ ⟨rest ++ [ev], ?_, fun y hy => ?_⟩
    · rw [start_events]; simp [Acc.applied, he]
    · rcases List.mem_append.1 hy with hy | hy
      · exact hr y hy
      · rw [List.mem_singleton.1 hy]; exact hevs _ List.mem_cons_self

section
variable (hi : UserDecl i)
include hi

theorem fn_eventsOk {ps : List Ty} {e : Ty} (f : Fun T (.fn ps (.list e))) (hs : SiteOk i okV f.asSite)
    (xs : (Ty.tuple ps).den0) : ∀ ev ∈ @id (List e.den0) (f.fn xs), ∀ h : e.isStructureFree = true, Ok (T := T) i okV e (Ty.up e h ev) := by
  have hps : (Ty.tuple ps).isStructureFree = true := by
    have := f.ht; simp only [Ty.isStructureFree, Bool.and_eq_true] at this; exact this.1
  exact fn_events f hps xs (f.ok_eval hi hs.evs (oks_free _ hs.env _) _ (oks_free _ (hs.params ps _ rfl) _))

theorem execCommand_eventsOk [Runnable v] {pre : List v.event.den0} (a : Acc v) (ha : EventsOk i okV pre a) {side : Side}
    (x : CommandEntry T v.data v.event side) (hs : SiteOk i okV x.decide.asSite)
    (cx : (side.commandContext v.data x.payload).den0) {r : Ran v x.rejection} (h : execCommand a x cx = .ok r) (a' : Acc v)
    (ha' : r = .accepted a' ∨ ∃ j, r = .rejected a' j) : EventsOk i okV pre a' := by
  have hf := x.decide.ok_eval hi hs.evs (oks_free _ hs.env _)
  have hps : (Ty.tuple [side.commandContext v.data x.payload]).isStructureFree = true := by
    have := x.decide.ht; simp only [Ty.isStructureFree, Bool.and_eq_true] at this; exact this.1
  have ha1 : EventsOk i okV pre ({ a with state := { a.state with fresh := a.state.fresh + 1 } } : Acc v) := ha
  simp only [execCommand] at h
  split at h
  · rename_i evs hdec
    split at h
    · cases h
    · cases h
      rcases ha' with h | ⟨_, h⟩ <;> cases h
      exact applyEvents_eventsOk evs (result_events x.decide hps _ (hf _ (oks_free _ (hs.params _ _ rfl) _)) hdec) _ ha1
  · cases h; rcases ha' with h | ⟨_, h⟩ <;> cases h; exact ha1

variable (hS : ∀ s ∈ eventSites P v, SiteOk i okV s)
include hS

omit hi in
theorem onResponse_site {t : Ty} {f : Fun T (.fn [t] (.list v.event))} (h : f.asSite ∈ P) : SiteOk i okV f.asSite :=
  hS _ (List.mem_append_right _ (List.mem_filter.2 ⟨h, by simp [Closure.asSite]⟩))

theorem runOwn_eventsOk [Runnable v] {pre : List v.event.den0} (a : Acc v) (ha : EventsOk i okV pre a) (req : OwnSend v)
    (hr : req.1.Reach P) {a' : Acc v} (h : runOwn a req = .ok a') : EventsOk i okV pre a' := by
  obtain ⟨req, _⟩ := req
  replace h := runOwn_cases h
  rcases h with ⟨x, hmem, _, _, onResponse, rfl, h⟩ | ⟨x, hmem, _, _, onResponse, rfl, h⟩
  · have hd : SiteOk i okV x.decide.asSite :=
      hS _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨x, hmem, rfl⟩)))
    simp only [runCommand, bind, Except.bind] at h
    split at h
    · cases h
    split at h
    · cases h
    · rename_i r hr'
      split at h
      · cases h
        exact applyEvents_eventsOk _ (fn_eventsOk hi onResponse (onResponse_site hS hr.1) _) _
          (execCommand_eventsOk hi a ha x hd _ hr' _ (.inl rfl))
      · cases h
        exact applyEvents_eventsOk _ (fn_eventsOk hi onResponse (onResponse_site hS hr.1) _) _
          (execCommand_eventsOk hi a ha x hd _ hr' _ (.inr ⟨_, rfl⟩))
  · simp only [runQuery] at h
    split at h
    · cases h
    · cases h
      exact applyEvents_eventsOk _ (fn_eventsOk hi onResponse (onResponse_site hS hr.1) _) _ ha

theorem finish_eventsOk [Runnable v] (hP : SitesUnique P) (hv : v.Reach P) {pre : List v.event.den0} (s0 : State v)
    (a : Acc v) (hp : PendingInv P a.state) (hq : QueueOk P a) (he : EventsOk i okV pre a) :
    (finish s0 a).events = [] ∨ ∃ rest, (finish s0 a).events = pre ++ rest ∧
      ∀ ev ∈ rest, ∀ h : v.event.isStructureFree = true, Ok (T := T) i okV v.event (Ty.up _ h ev) := by
  unfold finish ended
  split
  · exact .inl rfl
  · rename_i b hb
    split
    · exact .inl rfl
    · refine .inr (settle_keeps (fun a => PendingInv P a.state ∧ QueueOk P a ∧ EventsOk i okV pre a)
        (fun a req rest hown ha b h => ?_) _ a ⟨hp, hq, he⟩ _ hb).2.2
      have hq' : QueueOk P { a with own := rest } := fun y hy => ha.2.1 y (by rw [hown]; exact List.mem_cons_of_mem _ hy)
      have hr : req.1.Reach P := ha.2.1 req (by rw [hown]; exact List.mem_cons_self)
      exact ⟨runOwn_inv hP hv { a with own := rest } ha.1 req h, runOwn_queue hP hv { a with own := rest } ha.1 hq' req h,
        runOwn_eventsOk hi hS { a with own := rest } ha.2.2 req hr h⟩

/-- Every event a step writes, so every one but the event a subscription's `wrap` makes of an event line's value, is
built only with constructors `okV` allows, where every event site is. -/
theorem step_eventsOk [Runnable v] (hP : SitesUnique P) (hv : v.Reach P) {s : State v} (hs : PendingInv P s) (x : Input v) :
    ∀ ev ∈ x.shownEvents (step v s x).events, ∀ h : v.event.isStructureFree = true, Ok (T := T) i okV v.event (Ty.up _ h ev) := by
  have fin : ∀ (pre : List v.event.den0) (a : Acc v), (∀ rest, x.shownEvents (pre ++ rest) = rest) →
      PendingInv P a.state → QueueOk P a → EventsOk i okV pre a →
      ∀ ev ∈ x.shownEvents (finish s a).events, ∀ h : v.event.isStructureFree = true,
        Ok i okV v.event (Ty.up _ h ev) := fun pre a hpre hp hq he => by
    rcases finish_eventsOk hi hS hP hv s a hp hq he with h | ⟨rest, h, hr⟩
    · rw [h]; intro ev hev; simp [Input.shownEvents] at hev
    · rw [h, hpre]; exact hr
  have none0 : EventsOk i okV ([] : List v.event.den0) ({ state := s } : Acc v) := ⟨[], rfl, fun _ h => by cases h⟩
  refine step_cases (fun _ _ => by intro ev hev; simp [Input.shownEvents] at hev) (fun a hb => ?_)
  have hca := cascade_inv hb
  cases x with
  | command k caller payload =>
    have hd : SiteOk i okV (v.commands.get k).decide.asSite :=
      hS _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩)))
    refine fin [] a (fun _ => rfl) (execCommand_inv hP hv _ hs _ _ hca.2 a (.inl rfl)) ?_
      (execCommand_eventsOk hi _ none0 _ hd _ hca.2 a (.inl rfl))
    rcases execCommand_acc _ _ _ hca.2 a (.inl rfl) with rfl | ⟨evs, rfl⟩
    · exact fun _ h => by cases h
    · exact applyEvents_queue hP hv evs _ (PendingInv.congr hs rfl) (fun _ h => by cases h)
  | query => exact hca.elim
  | response to w =>
    obtain ⟨t, value⟩ := w
    obtain ⟨p, h, hp, -, rfl⟩ := hca
    have hpm := List.mem_of_find?_eq_some hp
    subst h
    have hp0 : PendingInv P (s.filterPending (·.id != to)) := hs.filterPending _
    exact fin [] _ (fun _ => rfl) (applyEvents_inv hP hv _ _ hp0) (applyEvents_queue hP hv _ _ hp0 (fun _ h => by cases h))
      (applyEvents_eventsOk _ (fn_eventsOk hi _ (onResponse_site hS (hs.reach p hpm).1) _) _ ⟨[], rfl, fun _ h => by cases h⟩)
  | event k value =>
    obtain rfl := hca
    refine fin [(v.subscriptions.get k).wrap.fn (value, ())] _ (fun _ => rfl) (applyEvents_inv hP hv _ _ hs)
      (applyEvents_queue hP hv _ _ hs (fun _ h => by cases h)) ⟨[], ?_, fun _ h => by cases h⟩
    rw [applyEvents_cons, applyEvents_nil, start_events]; rfl
  | clock advance =>
    obtain ⟨s', reqs, -, hf, rfl⟩ := hca
    obtain ⟨h1, h2, h3⟩ := fire_inv hv.1 { s with now := s.now + advance } (PendingInv.congr hs rfl) none hf
    exact fin [] _ (fun _ => rfl) (start_inv hP hv _ reqs _ h1 h2 h3) (start_queue _ reqs _ (fun _ h => by cases h) h2)
      ⟨[], by rw [start_events]; rfl, fun _ h => by cases h⟩
  | timer t =>
    obtain ⟨s', reqs, -, hf, rfl⟩ := hca
    obtain ⟨h1, h2, h3⟩ := fire_inv hv.1 { s with now := s.now } (PendingInv.congr hs rfl) (some t) hf
    exact fin [] _ (fun _ => rfl) (start_inv hP hv _ reqs _ h1 h2 h3) (start_queue _ reqs _ (fun _ h => by cases h) h2)
      ⟨[], by rw [start_events]; rfl, fun _ h => by cases h⟩

end

end Step

/-- The variant of every event a step writes is one of `writtenVariants`. -/
theorem step_written {v : ServiceV T} {P : List (AnySite T)} [Runnable v] (hP : SitesUnique P) (hv : v.Reach P) {s : State v}
    (hs : Step.PendingInv P s) (x : Input v) :
    ∀ ev ∈ x.shownEvents (step v s x).events, variantOf v.event ev ∈ writtenVariants P v := by
  intro ev hev
  unfold writtenVariants
  split
  · rename_i i hi
    obtain ⟨hU, a, vs, he⟩ := eventDecl_some hi
    split
    · rename_i hq
      have hS : ∀ s ∈ eventSites P v, Step.SiteOk i (· ∈ (eventSites P v).flatMap (·.evs i)) s := fun s hs => by
        have := List.all_eq_true.1 hq s hs
        simp only [AnySite.quiet, Bool.and_eq_true, Bool.not_eq_true'] at this
        refine ⟨this.1, fun ps r ht => ?_, fun k hk => List.mem_flatMap.2 ⟨s, hs, hk⟩⟩
        have h2 := this.2
        rw [ht] at h2
        simpa using h2
      exact variantOf_where v.event v.event_isStructureFree ev ⟨a, vs, he⟩
        (Step.step_eventsOk hU hS hP hv hs x ev hev _)
    · exact variantOf_mem _ ev
  · exact variantOf_mem _ ev

end Tazuna.Ir
