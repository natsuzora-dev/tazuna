import Tazuna.Semantics.Reach
import Tazuna.Semantics.Uses

namespace Tazuna.Ir

variable {T : Program}

/-- The handle a request names: an external command's when it has a rejection, else an external query's. -/
def ExternalRequestV.site {e : Ty} (r : ExternalRequestV T e) : HandleSite :=
  match r.rejection with
  | some j => .externalCommand r.handle r.payload r.result j
  | none => .externalQuery r.handle r.payload r.result

section
variable (H S : List HandleSite)

/-- A request's handle is one of `H` when external; an own request sends an own command's or own query's handle of
`S`. -/
def RequestV.Sent {e : Ty} : RequestV T e → Prop
  | .external r => r.site ∈ H
  | .own (.command n i j _ _ _) => ∃ rr, .ownCommand n rr e i j ∈ S
  | .own (.query n i o _ _ _) => ∃ rr, .ownQuery n rr i o ∈ S

/-- Every handle the value holds, or a function returns at arguments for which this holds, is one of `H`, and every own
request it holds sends an own command's or own query's handle of `S`. A kept function returns a structure-free value, which holds neither. -/
def Sent : (t : Ty) → t.den T → Prop
  | .int, _ | .str, _ | .param _, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => True
  | .list t, xs => ∀ x ∈ Ty.listItems xs, Sent t x
  | .bag t, xs => ∀ x ∈ Ty.bagItems xs, Sent t x
  | .table k w, x => ∀ e ∈ Ty.entries x, Sent k e.1 ∧ Sent w e.2
  | .tuple ts, x => Dens.All ts (fun t _ x => Sent t x) x
  | .adt _ _, x => Alts.All (fun _ y => Dens.All _ (fun t _ x => Sent t x) y) (Adt.toAlts x)
  | .fn ps r, f => ∀ xs, Dens.All ps (fun t _ x => Sent t x) xs → Sent r (f xs)
  | .dsl .command [r, e, c, i, j], x => .command (x : CommandOf T r e c i j).1.handle r e c i j ∈ H
  | .dsl .query [r, c, i, o], x => .query (x : QueryOf T r c i o).1.handle r c i o ∈ H
  | .dsl .ownCommand [r, e, i, j], x => .ownCommand (x : OwnCommandOf T r e i j).1.handle r e i j ∈ H
  | .dsl .ownQuery [r, i, o], x => .ownQuery (x : OwnQueryOf T r i o).1.handle r i o ∈ H
  | .dsl .externalCommand [i, o, j], x => .externalCommand (x : HandleName) i o j ∈ H
  | .dsl .externalQuery [i, o], x => .externalQuery (x : HandleName × Fun T (Ty.fn [i, o] .bool)).1 i o ∈ H
  | .dsl .request [_], x => RequestV.Sent H S x
  | .dsl .requestClosure [.fn ps r], f =>
    ∀ xs, Dens.All ps (fun t _ x => Sent t x) xs → Sent r (Closure.eval (RequestFun.toClosure (ps := ps) (r := r) f) xs)
  | .dsl _ _, _ => True
termination_by t => t.size T
decreasing_by
  all_goals first
    | decreasing_trivial
    | exact Nat.lt_trans (Ty.size_lt_fn_param ‹_›) (Ty.size_lt_dsl (List.mem_singleton_self _))

/-- `Sent` value by value. -/
abbrev Sents (ts : List Ty) (xs : Ty.dens T ts) : Prop := Dens.All ts (fun t _ x => Sent H S t x) xs

/-- `Sent` of the variant's fields. -/
abbrev SentAlts (vs : List (Alt Ty)) (x : Ty.alts T vs) : Prop := Alts.All (fun v y => Sents H S (vs.get v).tys y) x

/-! One step of `Sent` per former (it is well-founded, so it unfolds only by its equations). -/
section SentStep
variable {H S}
theorem Sent_list {t : Ty} {xs : (Ty.list t).den T} : Sent H S (.list t) xs ↔ ∀ x ∈ Ty.listItems xs, Sent H S t x := by
  simp only [Sent]
theorem Sent_bag {t : Ty} {xs : (Ty.bag t).den T} : Sent H S (.bag t) xs ↔ ∀ x ∈ Ty.bagItems xs, Sent H S t x := by
  simp only [Sent]
theorem Sent_table {k v : Ty} {x : (Ty.table k v).den T} :
    Sent H S (.table k v) x ↔ ∀ e ∈ Ty.entries x, Sent H S k e.1 ∧ Sent H S v e.2 := by simp only [Sent]
theorem Sent_tuple {ts : List Ty} {x : (Ty.tuple ts).den T} : Sent H S (.tuple ts) x ↔ Sents H S ts x := by
  simp only [Sent, Sents]
theorem Sent_adt {n : TypeName} {args : List Ty} {x : (Ty.adt n args).den T} :
    Sent H S (.adt n args) x ↔ SentAlts H S _ (Adt.toAlts x) := by simp only [Sent, SentAlts, Sents]
theorem Sent_fn {ps : List Ty} {r : Ty} {f : (Ty.fn ps r).den T} :
    Sent H S (.fn ps r) f ↔ ∀ xs, Sents H S ps xs → Sent H S r (f xs) := by simp only [Sent, Sents]
theorem Sent_requestClosure {ps : List Ty} {r : Ty} {f : (Ty.dsl .requestClosure [.fn ps r]).den T} :
    Sent H S (.dsl .requestClosure [.fn ps r]) f ↔
      ∀ xs, Sents H S ps xs → Sent H S r (Closure.eval (RequestFun.toClosure (ps := ps) (r := r) f) xs) := by
  simp only [Sent, Sents]
theorem Sent_command {r e c n j : Ty} {x : (Ty.dsl .command [r, e, c, n, j]).den T} :
    Sent H S (.dsl .command [r, e, c, n, j]) x ↔ .command (x : CommandOf T r e c n j).1.handle r e c n j ∈ H := by
  simp only [Sent]
theorem Sent_query {r c n o : Ty} {x : (Ty.dsl .query [r, c, n, o]).den T} :
    Sent H S (.dsl .query [r, c, n, o]) x ↔ .query (x : QueryOf T r c n o).1.handle r c n o ∈ H := by simp only [Sent]
theorem Sent_ownCommand {r e n j : Ty} {x : (Ty.dsl .ownCommand [r, e, n, j]).den T} :
    Sent H S (.dsl .ownCommand [r, e, n, j]) x ↔ .ownCommand (x : OwnCommandOf T r e n j).1.handle r e n j ∈ H := by
  simp only [Sent]
theorem Sent_ownQuery {r n o : Ty} {x : (Ty.dsl .ownQuery [r, n, o]).den T} :
    Sent H S (.dsl .ownQuery [r, n, o]) x ↔ .ownQuery (x : OwnQueryOf T r n o).1.handle r n o ∈ H := by simp only [Sent]
theorem Sent_externalCommand {n o j : Ty} {x : (Ty.dsl .externalCommand [n, o, j]).den T} :
    Sent H S (.dsl .externalCommand [n, o, j]) x ↔ .externalCommand (x : HandleName) n o j ∈ H := by simp only [Sent]
theorem Sent_externalQuery {n o : Ty} {x : (Ty.dsl .externalQuery [n, o]).den T} :
    Sent H S (.dsl .externalQuery [n, o]) x ↔ .externalQuery (x : HandleName × Fun T (Ty.fn [n, o] .bool)).1 n o ∈ H := by
  simp only [Sent]
theorem Sent_request {e : Ty} {x : (Ty.dsl .request [e]).den T} :
    Sent H S (.dsl .request [e]) x ↔ RequestV.Sent H S (x : RequestV T e) := by
  simp only [Sent]
theorem Sent_dsl_true {k : Dsl} {a : List Ty} {x : (Ty.dsl k a).den T}
    (hk : k ≠ .command ∧ k ≠ .query ∧ k ≠ .ownCommand ∧ k ≠ .ownQuery ∧ k ≠ .externalCommand ∧ k ≠ .externalQuery ∧
      k ≠ .request ∧ k ≠ .requestClosure) : Sent H S (.dsl k a) x := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hk
  cases k <;> simp_all [Sent]
end SentStep

variable {H S}

theorem sent_isStructureFree : (t : Ty) → t.isStructureFree T = true → (x : t.den T) → Sent H S t x
  | .int, _, _ | .str, _, _ | .param _, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => by
    simp only [Sent]
  | .list t, h, _ => Sent_list.2 fun x _ => sent_isStructureFree t (by simpa using h) x
  | .bag t, h, _ => Sent_bag.2 fun x _ => sent_isStructureFree t (by simpa using h) x
  | .table k v, h, _ => by
    simp only [Ty.isStructureFree_table, Bool.and_eq_true] at h
    exact Sent_table.2 fun e _ => ⟨sent_isStructureFree k h.1 e.1, sent_isStructureFree v h.2 e.2⟩
  | .tuple ts, h, x => Sent_tuple.2 (sents_all ts (fun t m => sent_isStructureFree t
      (Ty.isStructureFrees_iff.1 (by simpa using h) t m)) x)
  | .adt i args, h, x => Sent_adt.2 (sentAlts_all _ (fun v => sents_all _ (fun t m => sent_isStructureFree t
      ((Ty.isStructureFree_adt_iff).1 h _ (List.get_mem _ v) t m))) _)
  | .fn ps r, h, f => by
    simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at h
    exact Sent_fn.2 fun xs _ => sent_isStructureFree r h.2 (f xs)
  | .dsl k a, h, x => by
    simp only [Ty.isStructureFree_dsl, beq_iff_eq] at h
    subst h
    simp [Sent]
termination_by t => t.size T
where
  sents_all : (ts : List Ty) → (∀ t ∈ ts, ∀ x : t.den T, Sent H S t x) → (xs : Ty.dens T ts) → Sents H S ts xs
    | [], _, () => trivial
    | t :: ts, h, (x, xs) => ⟨h t List.mem_cons_self x, sents_all ts (fun t' m => h t' (List.mem_cons_of_mem _ m)) xs⟩
  sentAlts_all : (vs : List (Alt Ty)) → (∀ v (y : Ty.dens T (vs.get v).tys), Sents H S (vs.get v).tys y) →
      (x : Ty.alts T vs) → SentAlts H S vs x
    | [], _, x => nomatch x
    | _ :: _, h, .inl x => h ⟨0, by simp⟩ x
    | _ :: vs, h, .inr y => sentAlts_all vs (fun v => h v.succ) y

theorem sent_fn_isStructureFree {ps : List Ty} {r : Ty} (hr : r.isStructureFree T = true) (f : (Ty.fn ps r).den T) :
    Sent H S (.fn ps r) f :=
  Sent_fn.2 fun xs _ => sent_isStructureFree r hr (f xs)

theorem sents_isStructureFree (ts : List Ty) (h : Ty.isStructureFrees T ts = true) (xs : Ty.dens T ts) :
    Sents H S ts xs :=
  Sent_tuple.1 (sent_isStructureFree (.tuple ts) (by simpa using h) xs)

theorem Var.sent : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → (ρ : Ty.dens T Γ) → Sents H S Γ ρ → Sent H S t (v.get ρ)
  | _ :: _, _, .here, (_, _), h => h.1
  | _ :: _, _, .there v, (_, _), h => Var.sent v _ h.2

theorem Dens.sent_append : {a b : List Ty} → (xs : Ty.dens T a) → (ys : Ty.dens T b) → Sents H S a xs → Sents H S b ys →
    Sents H S (a ++ b) (Dens.append xs ys)
  | [], _, (), _, _, h => h
  | _ :: _, _, (_, xs), ys, h, h' => ⟨h.1, Dens.sent_append xs ys h.2 h'⟩

theorem Dens.sent_get : {ts : List Ty} → (xs : Ty.dens T ts) → (k : Fin ts.length) → Sents H S ts xs →
    Sent H S (ts.get k) (Dens.get xs k)
  | _ :: _, (_, _), ⟨0, _⟩, h => h.1
  | _ :: _, (_, xs), ⟨k + 1, hk⟩, h => Dens.sent_get xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ h.2

theorem Dens.sent_field : {ts : List Ty} → {t : Ty} → (xs : Ty.dens T ts) → (k : Nat) → (hk : ts[k]? = some t) →
    Sents H S ts xs → Sent H S t (Dens.field xs k hk)
  | [], _, _, _, hk, _ => nomatch hk
  | u :: _, t, (x, _), 0, hk, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; exact h.1
  | _ :: _, _, (_, xs), k + 1, hk, h => Dens.sent_field xs k _ h.2

theorem Alts.sent_inj : {vs : List (Alt Ty)} → (v : Fin vs.length) → (x : Ty.dens T (vs.get v).tys) →
    Sents H S (vs.get v).tys x → SentAlts H S vs (Alts.inj v x)
  | _ :: _, ⟨0, _⟩, _, h => h
  | _ :: vs, ⟨k + 1, hk⟩, x, h => Alts.sent_inj (vs := vs) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x h

theorem Alts.sent_view : {vs : List (Alt Ty)} → (x : Ty.alts T vs) → SentAlts H S vs x →
    Sents H S (vs.get (Alts.view x).1).tys (Alts.view x).2
  | [], e, _ => nomatch e
  | _ :: _, .inl _, h => h
  | _ :: vs, .inr y, h => Alts.sent_view (vs := vs) y h

theorem Alts.sent_proj : {vs : List (Alt Ty)} → (x : Ty.alts T vs) → (v : Fin vs.length) → {y : Ty.dens T (vs.get v).tys} →
    Alts.proj x v = some y → SentAlts H S vs x → Sents H S (vs.get v).tys y
  | _ :: _, .inl _, ⟨0, _⟩, _, hp, h => by
    simp only [Alts.proj, Option.some.injEq] at hp; subst hp; exact h
  | _ :: vs, .inr y, ⟨k + 1, hk⟩, _, hp, h => Alts.sent_proj (vs := vs) y ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hp h
  | _ :: _, .inl _, ⟨_ + 1, _⟩, _, hp, _ => by cases hp
  | _ :: _, .inr _, ⟨0, _⟩, _, hp, _ => by cases hp

theorem Alts.sent_only {a : Alt Ty} {x : Ty.alts T [a]} (h : SentAlts H S [a] x) : Sents H S a.tys (Alts.only x) := by
  match x, h with
  | .inl _, h => exact h

theorem Alts.sent_cast {vs ws : List (Alt Ty)} (e : vs = ws) {x : Ty.alts T vs} (h : SentAlts H S vs x) :
    SentAlts H S ws (cast (congrArg (Ty.alts T) e) x) := by
  subst e; exact h

theorem Sent_ofAlts {n : TypeName} {args : List Ty} {x : Ty.alts T (TypeDecl.altsAt T n args)} (h : SentAlts H S _ x) :
    Sent H S (.adt n args) (Adt.ofAlts x) :=
  Sent_adt.2 (by rw [Adt.toAlts_ofAlts]; exact h)

mutual
theorem Pat.sent_match {t : Ty} {Δ : List Ty} : (p : Pat T t Δ) → (x : t.den T) → {δ : Ty.dens T Δ} → p.match x = some δ →
    Sent H S t x → Sents H S Δ δ
  | .wild, _, _, _, _ => trivial
  | .bind, _, _, hm, h => by cases hm; exact ⟨h, trivial⟩
  | .int _, _, _, _, _ | .str _, _, _, _, _ | .bool _, _, _, _, _ => trivial
  | .tuple ps, x, _, hm, h => Pats.sent_match ps x hm (Sent_tuple.1 h)
  | .ctor v ps, x, _, hm, h => by
    simp only [Pat.match, Option.bind_eq_some_iff] at hm
    obtain ⟨y, hy, hm⟩ := hm
    exact Pats.sent_match ps y hm (Alts.sent_proj (Adt.toAlts x) v hy (Sent_adt.1 h))
  | .as p, x, _, hm, h => by
    simp only [Pat.match, Option.map_eq_some_iff] at hm
    obtain ⟨δ, hδ, rfl⟩ := hm
    exact Dens.sent_append (b := [t]) δ (x, ()) (Pat.sent_match p x hδ h) ⟨h, trivial⟩
theorem Pats.sent_match {ts : List Ty} {Δ : List Ty} : (ps : Pats T ts Δ) → (xs : Ty.dens T ts) → {δ : Ty.dens T Δ} →
    Pats.match ps xs = some δ → Sents H S ts xs → Sents H S Δ δ
  | .nil, (), _, _, _ => trivial
  | .cons p ps, (x, xs), _, hm, h => by
    simp only [Pats.match, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := hm
    exact Dens.sent_append a b (Pat.sent_match p x ha h.1) (Pats.sent_match ps xs hb h.2)
end

theorem sent_insert {k v : Ty} (key : k.den T) (val : v.den T) (t : (Ty.table k v).den T)
    (hk : Sent H S k key)
    (hv : Sent H S v val) (ht : ∀ e ∈ Ty.entries t, Sent H S k e.1 ∧ Sent H S v e.2) :
    ∀ e ∈ Ty.entries (Builtin.tableInsert (Ty.eqV T k) (Ty.eqV_eq k) key val t), Sent H S k e.1 ∧ Sent H S v e.2 := by
  intro e he
  simp only [Ty.entries, Builtin.tableInsert, Builtin.tableRemove, List.mem_append, List.mem_filter,
    List.mem_singleton] at he
  rcases he with ⟨he, -⟩ | rfl
  · exact ht e he
  · exact ⟨hk, hv⟩

theorem Prim.ok_length {p : Prim} {args : List Ty} (h : p.ok T args = true) : args.length = p.sig.tvars.length :=
  (Prim.ok_iff.1 h).1

theorem Prim.sent (p : Prim) (pl : PrimAt p) (args : List Ty) (h : p.ok T args = true)
    (hh : ∀ x ∈ handleOf p args pl.lit, x ∈ H) (hs : p.sends = true → ∀ x ∈ H, x ∈ S) :
    Sent H S (p.ty.inst args) (p.den T pl args h) := by
  cases p
  all_goals simp only [Prim.ty, Prim.sig, List.map, Ty.inst, Ty.insts]
  all_goals first
    | exact sent_fn_isStructureFree rfl _
    | exact Sent_fn.2 fun _ _ => Sent_dsl_true (by decide)
    | refine Sent_fn.2 ?_
  case command =>
    match args, Prim.ok_length h with
    | [a, b, c, d, k], _ => intro _ _; exact Sent_command.2 (hh _ rfl)
  case query =>
    match args, Prim.ok_length h with
    | [a, b, c, d], _ => intro _ _; exact Sent_query.2 (hh _ rfl)
  case ownCommand =>
    match args, Prim.ok_length h with
    | [a, b, c, d], _ => intro _ _; exact Sent_ownCommand.2 (hh _ rfl)
  case ownQuery =>
    match args, Prim.ok_length h with
    | [a, b, c], _ => intro _ _; exact Sent_ownQuery.2 (hh _ rfl)
  case externalCommand =>
    match args, Prim.ok_length h with
    | [a, b, c], _ => intro _ _; exact Sent_externalCommand.2 (hh _ rfl)
  case externalQuery =>
    match args, Prim.ok_length h with
    | [a, b], _ => intro _ _; exact Sent_externalQuery.2 (hh _ rfl)
  case bagFromList => exact fun ⟨xs, ()⟩ hx => Sent_bag.2 (Sent_list.1 hx.1)
  case bagInsert =>
    rintro ⟨xs, x, ⟨⟩⟩ ⟨hb, hx, -⟩
    refine Sent_bag.2 fun y hy => ?_
    cases hy with
    | head => exact hx
    | tail _ hy => exact Sent_bag.1 hb y hy
  case bagFilter =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, -, -⟩
    exact Sent_bag.2 fun y hy => Sent_bag.1 hb y (List.mem_filter.1 hy).1
  case bagMap =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, hf, -⟩
    refine Sent_bag.2 fun y hy => ?_
    change y ∈ List.map (fun x => f (x, ())) xs at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact Sent_fn.1 hf (x, ()) ⟨Sent_bag.1 hb x hx, trivial⟩
  case bagMinBy | bagMaxBy =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, -, -⟩
    refine Sent_adt.2 ?_
    change SentAlts H S _ (Adt.toAlts (Ty.ofPick (Builtin.pick _ (fun x => f (x, ())) xs)))
    cases hp : Builtin.pick _ (fun x => f (x, ())) xs with
    | ok w => exact ⟨Sent_bag.1 hb w (pick_mem _ _ _ hp), trivial⟩
    | error b => cases b <;> exact ⟨sent_isStructureFree _ (by simp [Ty.inst, Ty.pickError, Alt.tys]) _, trivial⟩
  case tableNew => intro _ _; exact Sent_table.2 fun e he => by cases he
  case tableFromList =>
    rintro ⟨pairs, ⟨⟩⟩ ⟨hp, -⟩
    refine Sent_table.2 ?_
    dsimp only [Prim.den]
    refine foldl_inv (fun t => ∀ e ∈ Ty.entries t, Sent H S _ e.1 ∧ Sent H S _ e.2) (Sents H S [_, _]) _ ?_ pairs _
      (fun a ha => Sent_tuple.1 (Sent_list.1 hp a ha)) (fun e he => by cases he)
    rintro t ⟨k, v, ⟨⟩⟩ ht hkv
    exact sent_insert k v t hkv.1 hkv.2.1 ht
  case tableInsert =>
    rintro ⟨t, k, v, ⟨⟩⟩ ⟨ht, hk, hv, -⟩
    exact Sent_table.2 (sent_insert k v t hk hv (Sent_table.1 ht))
  case tableRemove =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩
    exact Sent_table.2 fun e he => Sent_table.1 ht e (List.mem_filter.1 he).1
  case tableGet =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩
    exact Prim.tableGet_ind (Sent H S _) t k (fun e he => Sent_adt.2 ⟨(Sent_table.1 ht e he).2, trivial⟩)
      (Sent_adt.2 ⟨sent_isStructureFree _ (by simp [Ty.insts, Ty.inst, Ty.nil]) _, trivial⟩)
  case tableKeys =>
    rintro ⟨t, ⟨⟩⟩ ⟨ht, -⟩
    refine Sent_bag.2 fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact (Sent_table.1 ht e he).1
  case tableValues =>
    rintro ⟨t, ⟨⟩⟩ ⟨ht, -⟩
    refine Sent_bag.2 fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact (Sent_table.1 ht e he).2
  case tableFilter =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨ht, -, -⟩
    exact Sent_table.2 fun e he => Sent_table.1 ht e (List.mem_filter.1 he).1
  case tableMap =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨ht, hf, -⟩
    refine Sent_table.2 fun e he => ?_
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    have h1 := Sent_table.1 ht e' he'
    exact ⟨h1.1, Sent_fn.1 hf (e'.1, e'.2, ()) ⟨h1.1, h1.2, trivial⟩⟩
  case require =>
    rintro ⟨b, rej, next, ⟨⟩⟩ ⟨-, hr, hn, -⟩
    dsimp only [Prim.den]
    have key : ∀ c : Bool, Sent H S (Ty.inst args ((Ty.param 0).result (Ty.param 1)))
        (if c = true then next () else Ty.error rej) := fun c => by
      cases c
      · exact Sent_adt.2 ⟨hr, trivial⟩
      · exact Sent_fn.1 hn () trivial
    exact key _
  case tableLookup =>
    rintro ⟨t, k, rej, next, ⟨⟩⟩ ⟨ht, -, hr, hn, -⟩
    exact Prim.tableLookup_ind (Sent H S _) t k rej next (fun e he => Sent_fn.1 hn (e.2, ()) ⟨(Sent_table.1 ht e he).2, trivial⟩)
      (Sent_adt.2 ⟨hr, trivial⟩)
  case requestExternalCommand =>
    rintro ⟨n, payload, oa, ⟨⟩⟩ ⟨hn, -, -, -⟩
    exact Sent_request.2 (Sent_externalCommand.1 hn)
  case requestExternalQuery =>
    rintro ⟨n, payload, oa, ⟨⟩⟩ ⟨hn, -, -, -⟩
    exact Sent_request.2 (Sent_externalQuery.1 hn)
  case requestCommand =>
    rintro ⟨c, payload, oa, ⟨⟩⟩ ⟨hc, -, -, -⟩
    exact Sent_request.2 ⟨_, hs rfl _ (Sent_ownCommand.1 hc)⟩
  case requestQuery =>
    rintro ⟨q, payload, oa, ⟨⟩⟩ ⟨hq, -, -, -⟩
    exact Sent_request.2 ⟨_, hs rfl _ (Sent_ownQuery.1 hq)⟩

end

theorem SendSite.handlesIn_mono {w : SendSite T} {H H' : List HandleSite} (h : ∀ x ∈ H', x ∈ H) :
    ∀ x ∈ w.handlesIn H', x ∈ w.handlesIn H := by
  intro x hx
  unfold SendSite.handlesIn at hx ⊢
  split at hx <;> simp_all

section

/-- What a definition's value needs to be `Sent` at `H` and `S`: the handles its body uses, through the definitions it
names too, are of `H`, and each send there sends a handle of `S`. -/
def EntrySent (T : Program) (H S : List HandleSite) {n : Nat} {s : Signature} (h : T.At n s) : Prop :=
  (∀ x ∈ h.row (T.code.reached handlesC), x ∈ H) ∧
    ∀ w ∈ h.row (T.code.reached (sendsC (T.code.reachedOf handlesC))), ∀ x ∈ w.handlesIn H, x ∈ S

theorem EntrySent.narrow {H S : List HandleSite} {n : Nat} {s : Signature} {h : T.At n s} (hs : EntrySent T H S h) :
    EntrySent T (h.row (T.code.reached handlesC)) S h :=
  ⟨fun _ hx => hx, fun w hw x hx => hs.2 w hw x (SendSite.handlesIn_mono hs.1 x hx)⟩

variable {k : Nat}
  (hg : ∀ {t : Ty} (g : T.GlobalBelow k t) (H S : List HandleSite), EntrySent T H S g.2 → Sent H S t (T.look g))
include hg

theorem globalCall_sent {Γ : List Ty} {t : Ty} (e : Expr T.toSignatures k Γ t) {y : (t : Ty) × T.GlobalBelow k t}
    (hy : e.globalCall? = some y) {H S : List HandleSite} (hgy : EntrySent T H S y.2.found) (ρ : Ty.dens T Γ) :
    Sent H S t (e.eval T.look ρ) := by
  unfold ExprAt.globalCall? at hy
  split at hy
  · rename_i v
    cases hy
    exact Sent_fn.1 (hg v H S hgy) () trivial
  · cases hy

theorem sendCall_sent {Γ ps : List Ty} {r : Ty} (f : Expr T.toSignatures k Γ (.fn ps r))
    (args : Exprs T.toSignatures k Γ ps) {w : SendSite T}
    {H S : List HandleSite} (hsa : sendAt (T.code.reachedOf handlesC) f args = some w) (hw : ∀ x ∈ w.handlesIn H, x ∈ S) (ρ : Ty.dens T Γ)
    (hargs : Sents H S ps (ExprsAt.eval T.look args ρ))
    (hglob : ∀ y, args.globalCallAt? 0 = some y → EntrySent T (y.2.found.row (T.code.reached handlesC)) S y.2.found) :
    Sent H S r (ExprAt.eval T.look f ρ (ExprsAt.eval T.look args ρ)) := by
  unfold sendAt at hsa
  split at hsa
  · rename_i hsp
    cases hsa
    unfold sendPrim at hsp
    split at hsp
    · rename_i p ts hp _
      cases p <;> simp only [Prim.sends, reduceCtorEq] at hsp
      case requestCommand =>
        obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, ts = [a, b, c, d] := by
          match ts, Prim.ok_length hp with | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
        rcases args with _ | ⟨n, _ | ⟨i, _ | ⟨oa, _ | ⟨_, _⟩⟩⟩⟩
        simp only [ExprsAt.globalCallAt?, SendSite.handlesIn] at hglob hw
        have h1 : Sent H S _ (ExprAt.eval T.look n ρ) := hargs.1
        simp only [ExprAt.eval, ExprsAt.eval, Prim.den, Prim.sig, Ty.inst, Ty.insts, List.map, Sent,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at h1 ⊢
        refine Sent_request.2 ⟨a, hw _ ?_⟩
        cases hgc : n.globalCall? with
        | none => simpa [hgc, Ty.instss] using h1
        | some y =>
          have h2 := globalCall_sent hg n hgc (hglob y hgc) ρ
          simp only [Ty.inst, Ty.insts, Sent, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.getD_some] at h2
          simpa [hgc, Ty.instss] using h2
      case requestQuery =>
        obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, ts = [a, b, c, d] := by
          match ts, Prim.ok_length hp with | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
        rcases args with _ | ⟨n, _ | ⟨i, _ | ⟨oa, _ | ⟨_, _⟩⟩⟩⟩
        simp only [ExprsAt.globalCallAt?, SendSite.handlesIn] at hglob hw
        have h1 : Sent H S _ (ExprAt.eval T.look n ρ) := hargs.1
        simp only [ExprAt.eval, ExprsAt.eval, Prim.den, Prim.sig, Ty.inst, Ty.insts, List.map, Sent,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at h1 ⊢
        refine Sent_request.2 ⟨a, hw _ ?_⟩
        cases hgc : n.globalCall? with
        | none => simpa [hgc, Ty.instss] using h1
        | some y =>
          have h2 := globalCall_sent hg n hgc (hglob y hgc) ρ
          simp only [Ty.inst, Ty.insts, Sent, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.getD_some] at h2
          simpa [hgc, Ty.instss] using h2
    · cases hsp
  · cases hsa

omit hg in
theorem handleCall_sent {Γ ps : List Ty} {r : Ty} (f : Expr T.toSignatures k Γ (.fn ps r))
    (args : Exprs T.toSignatures k Γ ps) {h : HandleSite}
    {H S : List HandleSite} (hha : handleAt f = some h) (hh : h ∈ H) (ρ : Ty.dens T Γ) :
    Sent H S r (ExprAt.eval T.look f ρ (ExprsAt.eval T.look args ρ)) := by
  unfold handleAt at hha
  split at hha
  · rename_i p ts hp pl
    cases p <;> try (simp [handleOf] at hha; done)
    case externalCommand =>
      obtain ⟨a, b, c, rfl⟩ : ∃ a b c, ts = [a, b, c] := by
        match ts, Prim.ok_length hp with | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
      simp only [handleOf, Option.some.injEq] at hha
      subst hha
      simp only [ExprAt.eval, Prim.den]
      exact Sent_externalCommand.2 (by simpa [Prim.sig, Ty.inst, Ty.insts, Ty.instss, List.map] using hh)
    case externalQuery =>
      obtain ⟨a, b, rfl⟩ : ∃ a b, ts = [a, b] := by
        match ts, Prim.ok_length hp with | [a, b], _ => exact ⟨a, b, rfl⟩
      simp only [handleOf, Option.some.injEq] at hha
      subst hha
      simp only [ExprAt.eval, Prim.den]
      split
      exact Sent_externalQuery.2 (by simpa [Prim.sig, Ty.inst, Ty.insts, Ty.instss, List.map] using hh)
    case command =>
      obtain ⟨a, b, c, d, k, rfl⟩ : ∃ a b c d k, ts = [a, b, c, d, k] := by
        match ts, Prim.ok_length hp with | [a, b, c, d, k], _ => exact ⟨a, b, c, d, k, rfl⟩
      simp only [handleOf, Option.some.injEq] at hha
      subst hha
      simp only [ExprAt.eval, Prim.den]
      split
      exact Sent_command.2 (by simpa [Prim.sig, Ty.inst, Ty.insts, Ty.instss, List.map] using hh)
    case query =>
      obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, ts = [a, b, c, d] := by
        match ts, Prim.ok_length hp with | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
      simp only [handleOf, Option.some.injEq] at hha
      subst hha
      simp only [ExprAt.eval, Prim.den]
      split
      exact Sent_query.2 (by simpa [Prim.sig, Ty.inst, Ty.insts, Ty.instss, List.map] using hh)
    case ownCommand =>
      obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, ts = [a, b, c, d] := by
        match ts, Prim.ok_length hp with | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
      simp only [handleOf, Option.some.injEq] at hha
      subst hha
      simp only [ExprAt.eval, Prim.den]
      split
      exact Sent_ownCommand.2 (by simpa [Prim.sig, Ty.inst, Ty.insts, Ty.instss, List.map] using hh)
    case ownQuery =>
      obtain ⟨a, b, c, rfl⟩ : ∃ a b c, ts = [a, b, c] := by
        match ts, Prim.ok_length hp with | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
      simp only [handleOf, Option.some.injEq] at hha
      subst hha
      simp only [ExprAt.eval, Prim.den]
      split
      exact Sent_ownQuery.2 (by simpa [Prim.sig, Ty.inst, Ty.insts, Ty.instss, List.map] using hh)
  · simp at hha

end

section
variable {k : Nat}
  (hg : ∀ {t : Ty} (g : T.GlobalBelow k t) (H S : List HandleSite), EntrySent T H S g.2 → Sent H S t (T.look g))
  (hk : ∀ {Γ : List Ty} {t : Ty} (s : T.SiteBelow k Γ t) (H S : List HandleSite), EntrySent T H S s.2 →
    ∀ env, Sent H S t (Closure.eval ⟨Γ, s.any, env⟩))
  {H S : List HandleSite}
include hg hk
set_option linter.unusedSectionVars false

attribute [local simp] ExprAt.globals ExprsAt.globals ItemsAt.globals PatchAt.globals ClausesAt.globals
  ExprAt.sites ExprsAt.sites ItemsAt.sites PatchAt.sites ClausesAt.sites

omit hg hk in
theorem globalCallAt_mem {Γ ts : List Ty} {args : Exprs T.toSignatures k Γ ts} {y : (t : Ty) × T.GlobalBelow k t}
    (hy : args.globalCallAt? 0 = some y) :
    y ∈ args.globals := by
  cases args with
  | nil => cases hy
  | cons e es =>
    simp only [ExprsAt.globalCallAt?] at hy
    unfold ExprAt.globalCall? at hy
    split at hy
    · cases hy; simp
    · cases hy

mutual
theorem ExprAt.sent {Γ : List Ty} {t : Ty} : (e : Expr T.toSignatures k Γ t) →
    (∀ x ∈ e.collect handlesV, x ∈ H) → (∀ w ∈ e.collect (sendsV (T.code.reachedOf handlesC)), ∀ x ∈ w.handlesIn H, x ∈ S) →
    (∀ y ∈ e.globals, EntrySent T H S y.2.found) → (∀ s ∈ e.sites, EntrySent T H S s.site.found) → (ρ : Ty.dens T Γ) → Sents H S Γ ρ →
    Sent H S t (e.eval T.look ρ)
  | .int _, _, _, _, _, _, _ | .str _, _, _, _, _, _, _ | .bool _, _, _, _, _, _, _ => by simp only [Sent]
  | .var v, _, _, _, _, ρ, hρ => Var.sent v ρ hρ
  | .global v, _, _, hgl, _, _, _ => hg v H S (hgl ⟨_, v⟩ (by simp))
  | .ctor v es _, hh, hs, hgl, hst, ρ, hρ =>
    Sent_ofAlts (Alts.sent_inj v _ (ExprsAt.sent es (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
      (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ))
  | .field _ k _ e _, hh, hs, hgl, hst, ρ, hρ => by
    have he := Alts.sent_view _ (Sent_adt.1 (ExprAt.sent e (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
      (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ))
    simp only [ExprAt.eval]
    exact Dens.sent_field _ k _ he
  | .index e k _, hh, hs, hgl, hst, ρ, hρ => Dens.sent_get _ k (Sent_tuple.1 (ExprAt.sent e (fun x hx => hh x (by simp [hx]))
      (fun w hw => hs w (by simp [hw])) (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ))
  | .update hfs e p _, hh, hs, hgl, hst, ρ, hρ => by
    have hx := ExprAt.sent e (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
      (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ
    exact Sent_ofAlts (Alts.sent_cast hfs.symm (Alts.sent_inj ⟨0, by simp⟩ _ (PatchAt.sent p
      (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw])) (fun y hy => hgl y (by simp [hy]))
          (fun y hy => hst y (by simp [hy])) ρ hρ _
      (Alts.sent_only (Alts.sent_cast hfs (Sent_adt.1 hx))))))
  | .call f args, hh, hs, hgl, hst, ρ, hρ => by
    have hargs := ExprsAt.sent args (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
      (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ
    show Sent H S _ (ExprAt.eval T.look f ρ (ExprsAt.eval T.look args ρ))
    cases hha : handleAt f with
    | some h => exact handleCall_sent f args hha (hh h (by simp [hha])) ρ
    | none =>
      cases hsa : sendAt (T.code.reachedOf handlesC) f args with
      | some w =>
        have hy' : ∀ y, args.globalCallAt? 0 = some y → EntrySent T H S y.2.found := fun y hy =>
          hgl y (by have := globalCallAt_mem hy; simp [this])
        exact sendCall_sent hg f args hsa (hs w (by simp [hsa])) ρ hargs fun y hy =>
          (hy' y hy).narrow
      | none =>
        have hsp := sendPrim_of_sendAt hsa
        exact Sent_fn.1 (ExprAt.sent f (fun x hx => hh x (by simp [hha, hx])) (fun w hw => hs w (by simp [hsa, hsp, hw]))
          (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ) _ hargs
  | .lam body, hh, hs, hgl, hst, ρ, hρ => Sent_fn.2 fun xs hxs => ExprAt.sent body (fun x hx => hh x (by simp [hx]))
      (fun w hw => hs w (by simp [hw])) (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) _
          (Dens.sent_append xs ρ hxs hρ)
  | .let_ e body, hh, hs, hgl, hst, ρ, hρ => ExprAt.sent body (fun x hx => hh x (by simp [hx]))
      (fun w hw => hs w (by simp [hw])) (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) _
      ⟨ExprAt.sent e (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
          (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy]))
        ρ hρ, hρ⟩
  | .case e cs _ _, hh, hs, hgl, hst, ρ, hρ => ClausesAt.sent cs (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
      (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ _ (ExprAt.sent e (fun x hx => hh x (by simp [hx]))
        (fun w hw => hs w (by simp [hw])) (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ) _
  | .list items _, hh, hs, hgl, hst, ρ, hρ => Sent_list.2 (ItemsAt.sent items (fun x hx => hh x (by simp [hx]))
      (fun w hw => hs w (by simp [hw])) (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ)
  | .tuple es _, hh, hs, hgl, hst, ρ, hρ => Sent_tuple.2 (ExprsAt.sent es (fun x hx => hh x (by simp [hx]))
      (fun w hw => hs w (by simp [hw])) (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ)
  | .bin op _ _ _, _, _, _, _, _, _ => sent_isStructureFree _ (BinOp.result_isStructureFree op) _
  | .not _, _, _, _, _, _, _ => sent_isStructureFree _ rfl _
  | .neg _, _, _, _, _, _, _ => by simp only [Sent]
  | .prim p args h pl, hh, hs, _, _, _, _ =>
    Prim.sent p pl args h (fun x hx => hh x (by simpa using hx))
      (fun hp x hx => hs ⟨none, none⟩ (by simp [hp]) x (by simpa [SendSite.handlesIn] using hx))
  | .close .., _, _, _, _, _, _ => by simp [Sent]
  | .closeRequest s env hps hr, _, _, _, hst, ρ, _ =>
    Sent_requestClosure.2 (Sent_fn.1 (hk s H S (hst ⟨_, _, s⟩ (by simp)) _))
theorem ExprsAt.sent {Γ ts : List Ty} : (es : Exprs T.toSignatures k Γ ts) →
    (∀ x ∈ es.collect handlesV, x ∈ H) → (∀ w ∈ es.collect (sendsV (T.code.reachedOf handlesC)), ∀ x ∈ w.handlesIn H, x ∈ S) →
    (∀ y ∈ es.globals, EntrySent T H S y.2.found) → (∀ s ∈ es.sites, EntrySent T H S s.site.found) → (ρ : Ty.dens T Γ) → Sents H S Γ ρ →
    Sents H S ts (ExprsAt.eval T.look es ρ)
  | .nil, _, _, _, _, _, _ => trivial
  | .cons e es, hh, hs, hgl, hst, ρ, hρ =>
    ⟨ExprAt.sent e (fun x hx => hh x (by simp [hx]))
        (fun w hw => hs w (by simp [hw]))
        (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ,
      ExprsAt.sent es (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
        (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ⟩
theorem ItemsAt.sent {Γ : List Ty} {t : Ty} : (items : Items T.toSignatures k Γ t) →
    (∀ x ∈ items.collect handlesV, x ∈ H) →
    (∀ w ∈ items.collect (sendsV (T.code.reachedOf handlesC)), ∀ x ∈ w.handlesIn H, x ∈ S) →
    (∀ y ∈ items.globals, EntrySent T H S y.2.found) → (∀ s ∈ items.sites, EntrySent T H S s.site.found) → (ρ : Ty.dens T Γ) → Sents H S Γ ρ →
    ∀ x ∈ ItemsAt.eval T.look items ρ, Sent H S t x
  | .nil, _, _, _, _, _, _, _, hx => by cases hx
  | .cons e es, hh, hs, hgl, hst, ρ, hρ, x, hx => by
    cases hx with
    | head =>
      exact ExprAt.sent e (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
        (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ
    | tail _ hx =>
      exact ItemsAt.sent es (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
        (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ x hx
theorem PatchAt.sent {Γ ts : List Ty} : (p : Patch T.toSignatures k Γ ts) →
    (∀ x ∈ p.collect handlesV, x ∈ H) → (∀ w ∈ p.collect (sendsV (T.code.reachedOf handlesC)), ∀ x ∈ w.handlesIn H, x ∈ S) →
    (∀ y ∈ p.globals, EntrySent T H S y.2.found) → (∀ s ∈ p.sites, EntrySent T H S s.site.found) → (ρ : Ty.dens T Γ) → Sents H S Γ ρ →
    (xs : Ty.dens T ts) → Sents H S ts xs → Sents H S ts (PatchAt.eval T.look p ρ xs)
  | .nil, _, _, _, _, _, _, (), _ => trivial
  | .keep rest, hh, hs, hgl, hst, ρ, hρ, (_, xs), hx => ⟨hx.1, PatchAt.sent rest (fun x hx => hh x (by simp [hx]))
      (fun w hw => hs w (by simp [hw])) (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ xs hx.2⟩
  | .set e rest, hh, hs, hgl, hst, ρ, hρ, (_, xs), hx =>
    ⟨ExprAt.sent e (fun x hx => hh x (by simp [hx]))
        (fun w hw => hs w (by simp [hw]))
        (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ,
      PatchAt.sent rest (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
        (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ xs hx.2⟩
theorem ClausesAt.sent {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : Clauses T.toSignatures k Γ t r sh ne) →
    (∀ x ∈ cs.collect handlesV, x ∈ H) → (∀ w ∈ cs.collect (sendsV (T.code.reachedOf handlesC)), ∀ x ∈ w.handlesIn H, x ∈ S) →
    (∀ y ∈ cs.globals, EntrySent T H S y.2.found) → (∀ s ∈ cs.sites, EntrySent T H S s.site.found) → (ρ : Ty.dens T Γ) →
        Sents H S Γ ρ → (x : t.den T) → Sent H S t x →
    (h : ∃ s ∈ sh, Shape.Matches t s x) → Sent H S r (ClausesAt.eval T.look cs ρ x h)
  | .nil, _, _, _, _, _, _, _, _, h => False.elim (by simp at h)
  | .cons p body rest, hh, hs, hgl, hst, ρ, hρ, x, hx, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      exact ExprAt.sent body (fun x hx => hh x (by simp [hx]))
        (fun w hw => hs w (by simp [hw]))
        (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) _
        (Dens.sent_append δ ρ (Pat.sent_match p x hm hx) hρ)
    · exact ClausesAt.sent rest (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
        (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ x hx _
  | .guarded p guard body rest, hh, hs, hgl, hst, ρ, hρ, x, hx, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      split
      · exact ExprAt.sent body (fun x hx => hh x (by simp [hx]))
          (fun w hw => hs w (by simp [hw]))
          (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) _
          (Dens.sent_append δ ρ (Pat.sent_match p x hm hx) hρ)
      · exact ClausesAt.sent rest (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
          (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ x hx h
    · exact ClausesAt.sent rest (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
        (fun y hy => hgl y (by simp [hy])) (fun y hy => hst y (by simp [hy])) ρ hρ x hx h
end

end

theorem entrySent_split {k : Nat} {s : Signature} {h : T.At k s} {H S : List HandleSite} (hs : EntrySent T H S h) :
    let e := (T.code.definition h.place s h.getElem?_place).body
    (∀ x ∈ e.collect handlesV, x ∈ H) ∧
      (∀ w ∈ e.collect (sendsV (T.code.reachedOf handlesC)), ∀ x ∈ w.handlesIn H, x ∈ S) ∧
      (∀ y ∈ e.globals, EntrySent T H S y.2.found) ∧ ∀ r ∈ e.sites, EntrySent T H S r.site.found := by
  simp only [EntrySent, T.code.reached_row (h := h), ExprAt.reachedWith, handlesC, sendsC, List.mem_append, List.mem_flatMap] at hs
  exact ⟨fun x hx => hs.1 x (.inl (.inl hx)), fun w hw => hs.2 w (.inl (.inl hw)),
    fun y hy => ⟨fun x hx => hs.1 x (.inl (.inr ⟨y, hy, hx⟩)), fun w hw => hs.2 w (.inl (.inr ⟨y, hy, hw⟩))⟩,
    fun y hy => ⟨fun x hx => hs.1 x (.inr ⟨y, hy, hx⟩), fun w hw => hs.2 w (.inr ⟨y, hy, hw⟩)⟩⟩

mutual
theorem Program.look_sent {k : Nat} {t : Ty} (g : T.GlobalBelow k t) (H S : List HandleSite) (h : EntrySent T H S g.2) :
    Sent H S t (T.look g) := by
  obtain ⟨h1, h2, h3, h4⟩ := entrySent_split h
  rw [Program.look]
  exact ExprAt.sent (fun g' => Program.look_sent g') (fun s' => Program.site_sent s') (T.code.global g) h1 h2 h3 h4 () trivial
termination_by g.2.place
decreasing_by
  · exact g'.2.place_lt
  · exact s'.2.place_lt
theorem Program.site_sent {k : Nat} {Γ : List Ty} {t : Ty} (s : T.SiteBelow k Γ t) (H S : List HandleSite)
    (h : EntrySent T H S s.2) (env : (Ty.tuple Γ).den0 T) : Sent H S t (Closure.eval ⟨Γ, s.any, env⟩) := by
  obtain ⟨h1, h2, h3, h4⟩ := entrySent_split h
  exact ExprAt.sent (fun g' => Program.look_sent g') (fun s' => Program.site_sent s') (T.code.site s).body h1 h2 h3 h4 _
    (sents_isStructureFree _ (by simpa using s.hΓ) _)
termination_by s.2.place
decreasing_by
  · exact g'.2.place_lt
  · exact s'.2.place_lt
end

theorem Closure.sent {t : Ty} (f : Closure T t) {H S : List HandleSite} (hh : ∀ x ∈ f.row (T.code.reached handlesC), x ∈ H)
    (hs : ∀ w ∈ f.row (T.code.reached (sendsC (T.code.reachedOf handlesC))), ∀ x ∈ w.handlesIn H, x ∈ S) : Sent H S t f.eval :=
  Program.site_sent f.site H S ⟨hh, hs⟩ f.env

end Tazuna.Ir
