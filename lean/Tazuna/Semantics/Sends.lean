import Tazuna.Semantics.Reach
import Tazuna.Semantics.Uses

namespace Tazuna.Ir

/-- The handle a request names: an external command's when it has a rejection, else an external query's. -/
def RequestV.handle {e : Ty} (r : RequestV e) : HandleSite :=
  match r.rejection with
  | some j => .externalCommand (some r.name) r.input r.output j
  | none => .externalQuery (some r.name) r.input r.output

section
variable (H S : List HandleSite)

mutual
/-- Every handle the value holds, or a function returns at arguments for which this holds, is one of `H`, and every own
effect it holds sends a `Sendable` handle of `S`. A kept function returns data, which holds neither. -/
def Sent : (t : Ty) → t.den → Prop
  | .int, _ | .str, _ | .param _, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => True
  | .list t, xs => ∀ x ∈ Ty.listItems xs, Sent t x
  | .bag t, xs => ∀ x ∈ Ty.bagItems xs, Sent t x
  | .table k w, x => ∀ e ∈ Ty.entries x, Sent k e.1 ∧ Sent w e.2
  | .tuple ts, x => Sents ts x
  | .adt _ _ vs, x => SentAlts vs x
  | .fn ps r, f => ∀ xs, Sents ps xs → Sent r (f xs)
  | .dsl .command [r, e, c, i, j, k], x => .command (some (x : CommandOf r e c i j).1.name) r e c i j k ∈ H
  | .dsl .query [r, c, i, o, k], x => .query (some (x : QueryOf r c i o).1.name) r c i o k ∈ H
  | .dsl .externalCommand [_, i, o, j], x => .externalCommand (some (x : String)) i o j ∈ H
  | .dsl .externalQuery [_, i, o], x => .externalQuery (some (x : String × Fun (Ty.fn [i, o] .bool)).1) i o ∈ H
  | .dsl .effect [e], x => match (x : EffectV e) with
    | .request r => r.handle ∈ H
    | .own (.command n c i j _ _) => ∃ rr, .command (some n) rr e c i j Ty.sendable ∈ S
    | .own (.query n c i o _ _) => ∃ rr, .query (some n) rr c i o Ty.sendable ∈ S
  | .dsl .effectClosure [.fn ps r], f =>
    ∀ xs, Sents ps xs → Sent r (Closure.eval (EffectFun.toClosure (ps := ps) (r := r) f) xs)
  | .dsl _ _, _ => True
def Sents : (ts : List Ty) → Ty.dens ts → Prop
  | [], _ => True
  | t :: ts, (x, xs) => Sent t x ∧ Sents ts xs
def SentAlts : (vs : List (Alt Ty)) → Ty.alts vs → Prop
  | [], e => nomatch e
  | ⟨_, fs⟩ :: _, .inl x => SentFields fs x
  | _ :: vs, .inr y => SentAlts vs y
def SentFields : (ts : List (Field Ty)) → Ty.fdens ts → Prop
  | [], _ => True
  | ⟨_, t⟩ :: ts, (x, xs) => Sent t x ∧ SentFields ts xs
end

theorem SentFields_iff : (fs : List (Field Ty)) → (x : Ty.fdens fs) →
    (SentFields H S fs x ↔ Sents H S (fs.map Field.ty) (Fields.toDens x))
  | [], _ => Iff.rfl
  | ⟨_, _⟩ :: fs, (_, xs) => and_congr Iff.rfl (SentFields_iff fs xs)

variable {H S}

mutual
theorem sent_data : (t : Ty) → t.isData = true → (x : t.den) → Sent H S t x
  | .int, _, _ | .str, _, _ | .param _, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => trivial
  | .list t, h, _ => fun x _ => sent_data t (by simpa [Ty.isData] using h) x
  | .bag t, h, _ => fun x _ => sent_data t (by simpa [Ty.isData] using h) x
  | .table k v, h, _ => by
    simp only [Ty.isData, Bool.and_eq_true] at h
    exact fun e _ => ⟨sent_data k h.1 e.1, sent_data v h.2 e.2⟩
  | .tuple ts, h, x => sents_data ts (by simpa [Ty.isData] using h) x
  | .adt _ _ vs, h, x => sentAlts_data vs (by simpa [Ty.isData] using h) x
  | .fn ps r, h, f => by
    simp only [Ty.isData, Bool.and_eq_true] at h
    exact fun xs _ => sent_data r h.2 (f xs)
  | .dsl k a, h, x => by
    simp only [Ty.isData, beq_iff_eq] at h
    subst h
    simp [Sent]
theorem sents_data : (ts : List Ty) → Ty.isDatas ts = true → (xs : Ty.dens ts) → Sents H S ts xs
  | [], _, _ => trivial
  | t :: ts, h, (x, xs) => by
    simp only [Ty.isDatas, Bool.and_eq_true] at h
    exact ⟨sent_data t h.1 x, sents_data ts h.2 xs⟩
theorem sentAlts_data : (vs : List (Alt Ty)) → Ty.isDatass vs = true → (x : Ty.alts vs) → SentAlts H S vs x
  | [], _, e => nomatch e
  | ⟨_, fs⟩ :: _, h, .inl x => by
    simp only [Ty.isDatass, Bool.and_eq_true] at h
    exact sentFields_data fs h.1 x
  | _ :: vs, h, .inr y => by
    simp only [Ty.isDatass, Bool.and_eq_true] at h
    exact sentAlts_data vs h.2 y
theorem sentFields_data : (fs : List (Field Ty)) → Ty.isDataFields fs = true → (xs : Ty.fdens fs) →
    SentFields H S fs xs
  | [], _, _ => trivial
  | ⟨_, t⟩ :: fs, h, (x, xs) => by
    simp only [Ty.isDataFields, Bool.and_eq_true] at h
    exact ⟨sent_data t h.1 x, sentFields_data fs h.2 xs⟩
end

theorem Var.sent : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → (ρ : Ty.dens Γ) → Sents H S Γ ρ → Sent H S t (v.get ρ)
  | _ :: _, _, .here, (_, _), h => h.1
  | _ :: _, _, .there v, (_, _), h => Var.sent v _ h.2

theorem Dens.sent_append : {a b : List Ty} → (xs : Ty.dens a) → (ys : Ty.dens b) → Sents H S a xs → Sents H S b ys →
    Sents H S (a ++ b) (Dens.append xs ys)
  | [], _, (), _, _, h => h
  | _ :: _, _, (_, xs), ys, h, h' => ⟨h.1, Dens.sent_append xs ys h.2 h'⟩

theorem Dens.sent_get : {ts : List Ty} → (xs : Ty.dens ts) → (k : Fin ts.length) → Sents H S ts xs →
    Sent H S (ts.get k) (Dens.get xs k)
  | _ :: _, (_, _), ⟨0, _⟩, h => h.1
  | _ :: _, (_, xs), ⟨k + 1, hk⟩, h => Dens.sent_get xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ h.2

theorem Dens.sent_field : {ts : List Ty} → {t : Ty} → (xs : Ty.dens ts) → (k : Nat) → (hk : ts[k]? = some t) →
    Sents H S ts xs → Sent H S t (Dens.field xs k hk)
  | [], _, _, _, hk, _ => nomatch hk
  | u :: _, t, (x, _), 0, hk, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; exact h.1
  | _ :: _, _, (_, xs), k + 1, hk, h => Dens.sent_field xs k _ h.2

theorem Alts.sent_inj : {vs : List (Alt Ty)} → (v : Fin vs.length) → (x : Ty.dens (vs.get v).tys) →
    Sents H S (vs.get v).tys x → SentAlts H S vs (Alts.inj v x)
  | ⟨_, fs⟩ :: _, ⟨0, _⟩, x, h => by
    show SentFields H S fs _
    rw [SentFields_iff]; erw [Fields.toDens_ofDens]; exact h
  | _ :: _, ⟨k + 1, hk⟩, x, h => Alts.sent_inj (vs := _) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x h

theorem Alts.sent_view : {vs : List (Alt Ty)} → (x : Ty.alts vs) → SentAlts H S vs x →
    Sents H S (vs.get (Alts.view x).1).tys (Alts.view x).2
  | [], e, _ => nomatch e
  | _ :: _, .inl _, h => (SentFields_iff _ _ _ _).1 h
  | _ :: _, .inr y, h => Alts.sent_view y h

theorem Alts.sent_proj : {vs : List (Alt Ty)} → (x : Ty.alts vs) → (v : Fin vs.length) → {y : Ty.dens (vs.get v).tys} →
    Alts.proj x v = some y → SentAlts H S vs x → Sents H S (vs.get v).tys y
  | _ :: _, .inl _, ⟨0, _⟩, _, hp, h => by
    simp only [Alts.proj, Option.some.injEq] at hp; subst hp; exact (SentFields_iff _ _ _ _).1 h
  | _ :: _, .inr y, ⟨k + 1, hk⟩, _, hp, h => Alts.sent_proj y ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hp h
  | _ :: _, .inl _, ⟨_ + 1, _⟩, _, hp, _ => by cases hp
  | _ :: _, .inr _, ⟨0, _⟩, _, hp, _ => by cases hp

mutual
theorem Pat.sent_match {t : Ty} {Δ : List Ty} : (p : Pat t Δ) → (x : t.den) → {δ : Ty.dens Δ} → p.match x = some δ →
    Sent H S t x → Sents H S Δ δ
  | .wild, _, _, _, _ => trivial
  | .bind, _, _, hm, h => by cases hm; exact ⟨h, trivial⟩
  | .int _, _, _, _, _ | .str _, _, _, _, _ | .bool _, _, _, _, _ => trivial
  | .tuple ps, x, _, hm, h => Pats.sent_match ps x hm h
  | .ctor v ps, x, _, hm, h => by
    simp only [Pat.match, Option.bind_eq_some_iff] at hm
    obtain ⟨y, hy, hm⟩ := hm
    exact Pats.sent_match ps y hm (Alts.sent_proj x v hy h)
  | .as p, x, _, hm, h => by
    simp only [Pat.match, Option.map_eq_some_iff] at hm
    obtain ⟨δ, hδ, rfl⟩ := hm
    exact Dens.sent_append (b := [t]) δ (x, ()) (Pat.sent_match p x hδ h) ⟨h, trivial⟩
theorem Pats.sent_match {ts : List Ty} {Δ : List Ty} : (ps : Pats ts Δ) → (xs : Ty.dens ts) → {δ : Ty.dens Δ} →
    Pats.match ps xs = some δ → Sents H S ts xs → Sents H S Δ δ
  | .nil, (), _, _, _ => trivial
  | .cons p ps, (x, xs), _, hm, h => by
    simp only [Pats.match, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := hm
    exact Dens.sent_append a b (Pat.sent_match p x ha h.1) (Pats.sent_match ps xs hb h.2)
end

theorem sent_insert {k v : Ty} (key : k.den) (val : v.den) (t : (Ty.table k v).den) (hk : Sent H S k key)
    (hv : Sent H S v val) (ht : ∀ e ∈ Ty.entries t, Sent H S k e.1 ∧ Sent H S v e.2) :
    ∀ e ∈ Ty.entries (Builtin.tableInsert key val t), Sent H S k e.1 ∧ Sent H S v e.2 := by
  intro e he
  simp only [Ty.entries, Builtin.tableInsert, Builtin.tableRemove, List.mem_append, List.mem_filter,
    List.mem_singleton] at he
  rcases he with ⟨he, -⟩ | rfl
  · exact ht e he
  · exact ⟨hk, hv⟩

theorem Prim.ok_length {p : Prim} {args : List Ty} (h : p.ok args = true) : args.length = p.sig.tvars.length :=
  (Prim.ok_iff.1 h).1

/-- A primitive's value holds only handles of `H` and sends only `Sendable` handles of `S`, given that a handle it
makes as a value, with no name, is one of `H` (so none, as `H`'s handles have names) and that a send it is, taken as a
value, may send any handle of `H`. -/
theorem Prim.sent (p : Prim) (pl : SpecPlace) (args : List Ty) (h : p.ok args = true)
    (hh : ∀ x ∈ handleOf p args none, x ∈ H ∧ x.name.isSome = true) (hs : p.sends = true → ∀ x ∈ H, x ∈ S) :
    Sent H S (p.ty.inst args) (p.den pl args h) := by
  have hnone : ∀ x, handleOf p args none = some x → False := fun x hx => by
    have := (hh x hx).2
    unfold handleOf at hx
    split at hx <;> simp only [Option.some.injEq, reduceCtorEq] at hx <;> subst hx <;> simp [HandleSite.name] at this
  cases p
  all_goals simp only [Prim.ty, Prim.sig, List.map, Ty.inst, Ty.insts, Ty.sendable]
  all_goals first
    | (intro _ _; simp [Sent]; done)
    | skip
  case command =>
    exfalso
    match args, Prim.ok_length h with
    | [a, b, c, d, k, w], _ => exact hnone _ rfl
  case query =>
    exfalso
    match args, Prim.ok_length h with
    | [a, b, c, d, w], _ => exact hnone _ rfl
  case externalCommand =>
    exfalso
    match args, Prim.ok_length h with
    | [a, b, c, o], _ => exact hnone _ rfl
  case externalQuery =>
    exfalso
    match args, Prim.ok_length h with
    | [a, b, o], _ => exact hnone _ rfl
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
    change SentAlts H S _ (Ty.ofPick (Builtin.pick _ (fun x => f (x, ())) xs))
    cases hp : Builtin.pick _ (fun x => f (x, ())) xs with
    | ok w => exact ⟨hb w (pick_mem _ _ _ hp), trivial⟩
    | error b => cases b <;> exact ⟨trivial, trivial⟩
  case tableNew => intro _ _ e he; cases he
  case tableFromList =>
    rintro ⟨pairs, ⟨⟩⟩ ⟨hp, -⟩
    dsimp only [Prim.den]
    refine foldl_inv (fun t => ∀ e ∈ Ty.entries t, Sent H S _ e.1 ∧ Sent H S _ e.2) (Sents H S [_, _]) _ ?_ pairs _ hp
      (fun e he => by cases he)
    rintro t ⟨k, v, ⟨⟩⟩ ht hkv
    exact sent_insert k v t hkv.1 hkv.2.1 ht
  case tableInsert =>
    rintro ⟨t, k, v, ⟨⟩⟩ ⟨ht, hk, hv, -⟩
    exact sent_insert k v t hk hv ht
  case tableRemove =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩ e he
    exact ht e (List.mem_filter.1 he).1
  case tableGet =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩
    change SentAlts H S _ (match lookupBy (Ty.deq ((Ty.param 0).inst args)) k t.1 with
      | .some v => Ty.ok (e := Ty.nil) v | .none => Ty.error (e := Ty.nil) (.inl ()))
    cases hl : lookupBy (Ty.deq ((Ty.param 0).inst args)) k t.1 with
    | some v =>
      obtain ⟨e, he, rfl⟩ := lookupBy_mem _ _ _ hl
      exact ⟨(ht e he).2, trivial⟩
    | none => exact ⟨trivial, trivial⟩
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
    have key : ∀ c : Bool, Sent H S (Ty.inst args ((Ty.param 0).result (Ty.param 1)))
        (if c = true then next () else Ty.error rej) := fun c => by
      cases c
      · exact ⟨hr, trivial⟩
      · exact hn () trivial
    exact key _
  case tableLookup =>
    rintro ⟨t, k, rej, next, ⟨⟩⟩ ⟨ht, -, hr, hn, -⟩
    change Sent H S _ (match lookupBy (Ty.deq ((Ty.param 0).inst args)) k t.1 with | .some v => next (v, ()) | .none => Ty.error rej)
    cases hl : lookupBy (Ty.deq ((Ty.param 0).inst args)) k t.1 with
    | some v =>
      obtain ⟨e, he, rfl⟩ := lookupBy_mem _ _ _ hl
      exact hn (e.2, ()) ⟨(ht e he).2, trivial⟩
    | none => exact ⟨hr, trivial⟩
  case requestCommand =>
    rintro ⟨n, input, oa, ⟨⟩⟩ ⟨hn, -, -, -⟩
    exact hn
  case requestQuery =>
    rintro ⟨n, input, oa, ⟨⟩⟩ ⟨hn, -, -, -⟩
    exact hn
  case sendCommand =>
    rintro ⟨c, input, oa, ⟨⟩⟩ ⟨hc, -, -, -⟩
    exact ⟨_, hs rfl _ hc⟩
  case sendQuery =>
    rintro ⟨q, input, oa, ⟨⟩⟩ ⟨hq, -, -, -⟩
    exact ⟨_, hs rfl _ hq⟩

end

theorem SendSite.handlesIn_mono {w : SendSite} {H H' : List HandleSite} (h : ∀ x ∈ H', x ∈ H) :
    ∀ x ∈ w.handlesIn H', x ∈ w.handlesIn H := by
  intro x hx
  unfold SendSite.handlesIn at hx ⊢
  split at hx <;> simp_all

section
variable {G : List Ty} (D : Defs G)

/-- What a global's value needs to be `Sent` at `H` and `S`: the handles its body uses, through the globals it calls
too, are of `H` and named, and each send there sends a handle of `S`. -/
def GlobalSent (H S : List HandleSite) (y : AnyVar G) : Prop :=
  (∀ x ∈ D.usesAt handlesC y.2, x ∈ H ∧ x.name.isSome = true) ∧ (∀ w ∈ D.usesAt sendsC y.2, ∀ x ∈ w.handlesIn H, x ∈ S)

theorem GlobalSent.mono {H H' S : List HandleSite} {y : AnyVar G} (h : GlobalSent D H S y)
    (hH : ∀ x ∈ D.usesAt handlesC y.2, x ∈ H') (hH' : ∀ x ∈ H', x ∈ H) : GlobalSent D H' S y :=
  ⟨fun x hx => ⟨hH x hx, (h.1 x hx).2⟩, fun w hw x hx => h.2 w hw x (SendSite.handlesIn_mono hH' x hx)⟩

variable (hg : ∀ {t : Ty} (y : Var G t) (H S : List HandleSite), GlobalSent D H S ⟨t, y⟩ → Sent H S t (y.get D.eval))
include hg

theorem globalCall_sent {Γ : List Ty} {t : Ty} (e : Expr G Γ t) {y : AnyVar G} (hy : e.globalCall? = some y)
    {H S : List HandleSite} (hgy : GlobalSent D H S y) (ρ : Ty.dens Γ) : Sent H S t (e.eval D D.eval ρ) := by
  unfold ExprAt.globalCall? at hy
  split at hy
  · rename_i v
    cases hy
    exact hg v H S hgy () trivial
  · cases hy

theorem sendCall_sent {Γ ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps) {w : SendSite}
    {H S : List HandleSite} (hsa : sendAt D f args = some w) (hw : ∀ x ∈ w.handlesIn H, x ∈ S) (ρ : Ty.dens Γ)
    (hargs : Sents H S ps (ExprsAt.eval D D.eval args ρ))
    (hglob : ∀ y, args.globalCallAt? 0 = some y → GlobalSent D (D.usesAt handlesC y.2) S y) :
    Sent H S r (ExprAt.eval D D.eval f ρ (ExprsAt.eval D D.eval args ρ)) := by
  unfold sendAt at hsa
  split at hsa
  · rename_i hsp
    cases hsa
    unfold sendPrim at hsp
    split at hsp
    · rename_i p ts hp _
      cases p <;> simp only [Prim.sends, reduceCtorEq] at hsp
      case sendCommand =>
        obtain ⟨a, b, c, d, k, rfl⟩ : ∃ a b c d k, ts = [a, b, c, d, k] := by
          match ts, Prim.ok_length hp with | [a, b, c, d, k], _ => exact ⟨a, b, c, d, k, rfl⟩
        rcases args with _ | ⟨n, _ | ⟨i, _ | ⟨oa, _ | ⟨_, _⟩⟩⟩⟩
        simp only [ExprsAt.globalCallAt?, SendSite.handlesIn] at hglob hw
        have h1 : Sent H S _ (ExprAt.eval D D.eval n ρ) := hargs.1
        simp only [ExprAt.eval, ExprsAt.eval, Prim.den, Prim.sig, Ty.inst, Ty.insts, Ty.instss, List.map, Sent,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Ty.sendable] at h1 ⊢
        refine ⟨a, hw _ ?_⟩
        cases hgc : n.globalCall? with
        | none => simpa [hgc, Ty.instss] using h1
        | some y =>
          have h2 := globalCall_sent D hg n hgc (hglob y hgc) ρ
          simp only [Ty.inst, Ty.insts, Ty.instss, Sent, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.getD_some, Ty.sendable] at h2
          simpa [hgc, Ty.instss] using h2
      case sendQuery =>
        obtain ⟨a, b, c, d, k, rfl⟩ : ∃ a b c d k, ts = [a, b, c, d, k] := by
          match ts, Prim.ok_length hp with | [a, b, c, d, k], _ => exact ⟨a, b, c, d, k, rfl⟩
        rcases args with _ | ⟨n, _ | ⟨i, _ | ⟨oa, _ | ⟨_, _⟩⟩⟩⟩
        simp only [ExprsAt.globalCallAt?, SendSite.handlesIn] at hglob hw
        have h1 : Sent H S _ (ExprAt.eval D D.eval n ρ) := hargs.1
        simp only [ExprAt.eval, ExprsAt.eval, Prim.den, Prim.sig, Ty.inst, Ty.insts, Ty.instss, List.map, Sent,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, Ty.sendable] at h1 ⊢
        refine ⟨a, hw _ ?_⟩
        cases hgc : n.globalCall? with
        | none => simpa [hgc, Ty.instss] using h1
        | some y =>
          have h2 := globalCall_sent D hg n hgc (hglob y hgc) ρ
          simp only [Ty.inst, Ty.insts, Ty.instss, Sent, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.getD_some, Ty.sendable] at h2
          simpa [hgc, Ty.instss] using h2
    · cases hsp
  · cases hsa

omit hg in
theorem lit?_str {G Γ : List Ty} {t : Ty} {e : Expr G Γ t} {n : String} (h : e.lit? = some n) :
    ∃ (ht : t = .str) (s : Str), s.1 = n ∧ ht ▸ e = .str s := by
  cases e <;> simp [ExprAt.lit?] at h
  subst h; exact ⟨rfl, _, rfl, rfl⟩

omit hg in
theorem handleCall_sent {Γ ps : List Ty} {r : Ty} (f : Expr G Γ (.fn ps r)) (args : Exprs G Γ ps) {h : HandleSite}
    {H S : List HandleSite} (hha : handleAt f args = some h) (hh : h ∈ H ∧ h.name.isSome = true) (ρ : Ty.dens Γ) :
    Sent H S r (ExprAt.eval D D.eval f ρ (ExprsAt.eval D D.eval args ρ)) := by
  unfold handleAt at hha
  simp only at hha
  split at hha
  · rename_i p ts hp _ args
    cases p <;> try (simp [handleOf] at hha; done)
    case externalCommand =>
      obtain ⟨a, b, c, o, rfl⟩ : ∃ a b c o, ts = [a, b, c, o] := by
        match ts, Prim.ok_length hp with | [a, b, c, o], _ => exact ⟨a, b, c, o, rfl⟩
      rcases args with _ | ⟨e, _ | ⟨_, _⟩⟩
      simp only [handleOf, Option.some.injEq] at hha
      subst hha
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hh.2
      obtain ⟨ht, n, rfl, he⟩ := lit?_str hn
      have he' : e = .str n := he
      subst he'
      simpa [ExprAt.lit?, ExprAt.eval, ExprsAt.eval, Prim.den, Prim.sig, Ty.inst, Ty.insts, Ty.instss, List.map, Sent,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] using hh.1
    case externalQuery =>
      obtain ⟨a, b, o, rfl⟩ : ∃ a b o, ts = [a, b, o] := by
        match ts, Prim.ok_length hp with | [a, b, o], _ => exact ⟨a, b, o, rfl⟩
      rcases args with _ | ⟨e, _ | ⟨e2, _ | ⟨_, _⟩⟩⟩
      simp only [handleOf, Option.some.injEq] at hha
      subst hha
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hh.2
      obtain ⟨ht, n, rfl, he⟩ := lit?_str hn
      have he' : e = .str n := he
      subst he'
      simpa [ExprAt.lit?, ExprAt.eval, ExprsAt.eval, Prim.den, Prim.sig, Ty.inst, Ty.insts, Ty.instss, List.map, Sent,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] using hh.1
    case command =>
      obtain ⟨a, b, c, d, k, w, rfl⟩ : ∃ a b c d k w, ts = [a, b, c, d, k, w] := by
        match ts, Prim.ok_length hp with | [a, b, c, d, k, w], _ => exact ⟨a, b, c, d, k, w, rfl⟩
      rcases args with _ | ⟨e, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨_, _⟩⟩⟩⟩⟩⟩
      simp only [handleOf, Option.some.injEq] at hha
      subst hha
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hh.2
      obtain ⟨ht, n, rfl, he⟩ := lit?_str hn
      have he' : e = .str n := he
      subst he'
      simpa [ExprAt.lit?, ExprAt.eval, ExprsAt.eval, Prim.den, Prim.sig, Ty.inst, Ty.insts, Ty.instss, List.map, Sent,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] using hh.1
    case query =>
      obtain ⟨a, b, c, d, w, rfl⟩ : ∃ a b c d w, ts = [a, b, c, d, w] := by
        match ts, Prim.ok_length hp with | [a, b, c, d, w], _ => exact ⟨a, b, c, d, w, rfl⟩
      rcases args with _ | ⟨e, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨_, _⟩⟩⟩⟩⟩
      simp only [handleOf, Option.some.injEq] at hha
      subst hha
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hh.2
      obtain ⟨ht, n, rfl, he⟩ := lit?_str hn
      have he' : e = .str n := he
      subst he'
      simpa [ExprAt.lit?, ExprAt.eval, ExprsAt.eval, Prim.den, Prim.sig, Ty.inst, Ty.insts, Ty.instss, List.map, Sent,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] using hh.1
  · simp at hha

end

section
variable {G : List Ty} (D : Defs G)
  (hg : ∀ {t : Ty} (y : Var G t) (H S : List HandleSite), GlobalSent D H S ⟨t, y⟩ → Sent H S t (y.get D.eval))
  {H S : List HandleSite}
include hg
set_option linter.unusedSectionVars false

omit hg in
theorem globalCallAt_mem {Γ ts : List Ty} {args : Exprs G Γ ts} {y : AnyVar G} (hy : args.globalCallAt? 0 = some y) :
    y ∈ args.collect globalsV := by
  cases args with
  | nil => cases hy
  | cons e es =>
    simp only [ExprsAt.globalCallAt?] at hy
    unfold ExprAt.globalCall? at hy
    split at hy
    · cases hy; simp
    · cases hy

mutual
/-- An expression's value is `Sent` at `H` and `S` where the handles written in it are of `H` and named, each send
written in it sends a handle of `S`, and so do the globals it names. -/
theorem ExprAt.sent {Γ : List Ty} {t : Ty} : (e : Expr G Γ t) →
    (∀ x ∈ e.collect handlesV, x ∈ H ∧ x.name.isSome = true) → (∀ w ∈ e.collect (sendsV D), ∀ x ∈ w.handlesIn H, x ∈ S) →
    (∀ y ∈ e.collect globalsV, GlobalSent D H S y) → (ρ : Ty.dens Γ) → Sents H S Γ ρ →
    Sent H S t (e.eval D D.eval ρ)
  | .int _, _, _, _, _, _ | .str _, _, _, _, _, _ | .bool _, _, _, _, _, _ => trivial
  | .var v, _, _, _, ρ, hρ => Var.sent v ρ hρ
  | .global v, _, _, hgl, _, _ => hg v H S (hgl ⟨_, v⟩ (by simp))
  | .ctor v es _, hh, hs, hgl, ρ, hρ =>
    Alts.sent_inj v _ (ExprsAt.sent es (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
      (fun y hy => hgl y (by simp [hy])) ρ hρ)
  | .field _ k _ e _, hh, hs, hgl, ρ, hρ => by
    have he := Alts.sent_view _ (ExprAt.sent e (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
      (fun y hy => hgl y (by simp [hy])) ρ hρ)
    simp only [ExprAt.eval]
    exact Dens.sent_field _ k _ he
  | .index e k _, hh, hs, hgl, ρ, hρ => Dens.sent_get _ k (ExprAt.sent e (fun x hx => hh x (by simp [hx]))
      (fun w hw => hs w (by simp [hw])) (fun y hy => hgl y (by simp [hy])) ρ hρ)
  | .update e p _, hh, hs, hgl, ρ, hρ => by
    have hx := ExprAt.sent e (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
      (fun y hy => hgl y (by simp [hy])) ρ hρ
    simp only [ExprAt.eval]
    refine Alts.sent_inj ⟨0, by simp⟩ _ (PatchAt.sent p (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
      (fun y hy => hgl y (by simp [hy])) ρ hρ _ ?_)
    revert hx
    generalize ExprAt.eval D D.eval e ρ = x
    match x with
    | .inl y => exact fun h => (SentFields_iff _ _ _ _).1 h
  | .call f args, hh, hs, hgl, ρ, hρ => by
    have hargs := ExprsAt.sent args (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
      (fun y hy => hgl y (by simp [hy])) ρ hρ
    show Sent H S _ (ExprAt.eval D D.eval f ρ (ExprsAt.eval D D.eval args ρ))
    cases hha : handleAt f args with
    | some h => exact handleCall_sent D f args hha (hh h (by simp [hha])) ρ
    | none =>
      cases hsa : sendAt D f args with
      | some w =>
        have hy' : ∀ y, args.globalCallAt? 0 = some y → GlobalSent D H S y := fun y hy =>
          hgl y (by have := globalCallAt_mem hy; simp [this])
        exact sendCall_sent D hg f args hsa (hs w (by simp [hsa])) ρ hargs fun y hy =>
          (hy' y hy).mono D (fun x hx => hx) (fun x hx => ((hy' y hy).1 x hx).1)
      | none =>
        have hsp := sendPrim_of_sendAt hsa
        exact ExprAt.sent f (fun x hx => hh x (by simp [hha, hx])) (fun w hw => hs w (by simp [hsa, hsp, hw]))
          (fun y hy => hgl y (by simp [hy])) ρ hρ _ hargs
  | .lam body, hh, hs, hgl, ρ, hρ => fun xs hxs => ExprAt.sent body (fun x hx => hh x (by simp [hx]))
      (fun w hw => hs w (by simp [hw])) (fun y hy => hgl y (by simp [hy])) _ (Dens.sent_append xs ρ hxs hρ)
  | .let_ e body, hh, hs, hgl, ρ, hρ => ExprAt.sent body (fun x hx => hh x (by simp [hx]))
      (fun w hw => hs w (by simp [hw])) (fun y hy => hgl y (by simp [hy])) _
      ⟨ExprAt.sent e (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw])) (fun y hy => hgl y (by simp [hy]))
        ρ hρ, hρ⟩
  | .case e cs _ _, hh, hs, hgl, ρ, hρ => ClausesAt.sent cs (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
      (fun y hy => hgl y (by simp [hy])) ρ hρ _ (ExprAt.sent e (fun x hx => hh x (by simp [hx]))
        (fun w hw => hs w (by simp [hw])) (fun y hy => hgl y (by simp [hy])) ρ hρ) _
  | .list items _, hh, hs, hgl, ρ, hρ => ItemsAt.sent items (fun x hx => hh x (by simp [hx]))
      (fun w hw => hs w (by simp [hw])) (fun y hy => hgl y (by simp [hy])) ρ hρ
  | .tuple es _, hh, hs, hgl, ρ, hρ => ExprsAt.sent es (fun x hx => hh x (by simp [hx]))
      (fun w hw => hs w (by simp [hw])) (fun y hy => hgl y (by simp [hy])) ρ hρ
  | .bin op _ _ _, _, _, _, _, _ => sent_data _ (BinOp.data op) _
  | .not _, _, _, _, _, _ | .neg _, _, _, _, _, _ => trivial
  | .prim p args h pl, hh, hs, _, _, _ =>
    Prim.sent p pl args h (fun x hx => hh x (by simpa using hx))
      (fun hp x hx => hs ⟨none, none⟩ (by simp [hp]) x (by simpa [SendSite.handlesIn] using hx))
  | .close .., _, _, _, _, _ => by simp [Sent]
  | .closeEffect _ env hΓ _ _ _ body, hh, hs, hgl, ρ, hρ => by
    intro xs hxs
    show Sent H S _ (ExprAt.eval D D.eval body (Ty.up _ hΓ (Ty.down _ hΓ (ExprsAt.eval D D.eval env ρ))) xs)
    erw [Ty.up_down]
    exact ExprAt.sent body (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
      (fun y hy => hgl y (by simp [hy])) _ (ExprsAt.sent env (fun x hx => hh x (by simp [hx]))
        (fun w hw => hs w (by simp [hw])) (fun y hy => hgl y (by simp [hy])) ρ hρ) xs hxs
theorem ExprsAt.sent {Γ ts : List Ty} : (es : Exprs G Γ ts) →
    (∀ x ∈ es.collect handlesV, x ∈ H ∧ x.name.isSome = true) → (∀ w ∈ es.collect (sendsV D), ∀ x ∈ w.handlesIn H, x ∈ S) →
    (∀ y ∈ es.collect globalsV, GlobalSent D H S y) → (ρ : Ty.dens Γ) → Sents H S Γ ρ →
    Sents H S ts (ExprsAt.eval D D.eval es ρ)
  | .nil, _, _, _, _, _ => trivial
  | .cons e es, hh, hs, hgl, ρ, hρ =>
    ⟨ExprAt.sent e (fun x hx => hh x (by simp [hx]))
        (fun w hw => hs w (by simp [hw]))
        (fun y hy => hgl y (by simp [hy])) ρ hρ,
      ExprsAt.sent es (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
        (fun y hy => hgl y (by simp [hy])) ρ hρ⟩
theorem ItemsAt.sent {Γ : List Ty} {t : Ty} : (items : Items G Γ t) →
    (∀ x ∈ items.collect handlesV, x ∈ H ∧ x.name.isSome = true) →
    (∀ w ∈ items.collect (sendsV D), ∀ x ∈ w.handlesIn H, x ∈ S) →
    (∀ y ∈ items.collect globalsV, GlobalSent D H S y) → (ρ : Ty.dens Γ) → Sents H S Γ ρ →
    ∀ x ∈ ItemsAt.eval D D.eval items ρ, Sent H S t x
  | .nil, _, _, _, _, _, _, hx => by cases hx
  | .cons e es, hh, hs, hgl, ρ, hρ, x, hx => by
    cases hx with
    | head =>
      exact ExprAt.sent e (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
        (fun y hy => hgl y (by simp [hy])) ρ hρ
    | tail _ hx =>
      exact ItemsAt.sent es (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
        (fun y hy => hgl y (by simp [hy])) ρ hρ x hx
theorem PatchAt.sent {Γ ts : List Ty} : (p : Patch G Γ ts) →
    (∀ x ∈ p.collect handlesV, x ∈ H ∧ x.name.isSome = true) → (∀ w ∈ p.collect (sendsV D), ∀ x ∈ w.handlesIn H, x ∈ S) →
    (∀ y ∈ p.collect globalsV, GlobalSent D H S y) → (ρ : Ty.dens Γ) → Sents H S Γ ρ →
    (xs : Ty.dens ts) → Sents H S ts xs → Sents H S ts (PatchAt.eval D D.eval p ρ xs)
  | .nil, _, _, _, _, _, (), _ => trivial
  | .keep rest, hh, hs, hgl, ρ, hρ, (_, xs), hx => ⟨hx.1, PatchAt.sent rest (fun x hx => hh x (by simp [hx]))
      (fun w hw => hs w (by simp [hw])) (fun y hy => hgl y (by simp [hy])) ρ hρ xs hx.2⟩
  | .set e rest, hh, hs, hgl, ρ, hρ, (_, xs), hx =>
    ⟨ExprAt.sent e (fun x hx => hh x (by simp [hx]))
        (fun w hw => hs w (by simp [hw]))
        (fun y hy => hgl y (by simp [hy])) ρ hρ,
      PatchAt.sent rest (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
        (fun y hy => hgl y (by simp [hy])) ρ hρ xs hx.2⟩
theorem ClausesAt.sent {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : Clauses G Γ t r sh ne) →
    (∀ x ∈ cs.collect handlesV, x ∈ H ∧ x.name.isSome = true) → (∀ w ∈ cs.collect (sendsV D), ∀ x ∈ w.handlesIn H, x ∈ S) →
    (∀ y ∈ cs.collect globalsV, GlobalSent D H S y) → (ρ : Ty.dens Γ) → Sents H S Γ ρ → (x : t.den) → Sent H S t x →
    (h : ∃ s ∈ sh, Shape.Matches t s x) → Sent H S r (ClausesAt.eval D D.eval cs ρ x h)
  | .nil, _, _, _, _, _, _, _, h => False.elim (by simp at h)
  | .cons p body rest, hh, hs, hgl, ρ, hρ, x, hx, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      exact ExprAt.sent body (fun x hx => hh x (by simp [hx]))
        (fun w hw => hs w (by simp [hw]))
        (fun y hy => hgl y (by simp [hy])) _
        (Dens.sent_append δ ρ (Pat.sent_match p x hm hx) hρ)
    · exact ClausesAt.sent rest (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
        (fun y hy => hgl y (by simp [hy])) ρ hρ x hx _
  | .guarded p guard body rest, hh, hs, hgl, ρ, hρ, x, hx, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      split
      · exact ExprAt.sent body (fun x hx => hh x (by simp [hx]))
          (fun w hw => hs w (by simp [hw]))
          (fun y hy => hgl y (by simp [hy])) _
          (Dens.sent_append δ ρ (Pat.sent_match p x hm hx) hρ)
      · exact ClausesAt.sent rest (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
          (fun y hy => hgl y (by simp [hy])) ρ hρ x hx h
    · exact ClausesAt.sent rest (fun x hx => hh x (by simp [hx])) (fun w hw => hs w (by simp [hw]))
        (fun y hy => hgl y (by simp [hy])) ρ hρ x hx h
end

end

/-- A global's value is `Sent` wherever what its body uses is, at each `H` and `S`. -/
theorem Defs.sent : {G : List Ty} → (D : Defs G) → {t : Ty} → (y : Var G t) → (H S : List HandleSite) →
    GlobalSent D H S ⟨t, y⟩ → Sent H S t (y.get D.eval)
  | _ :: _, .snoc defs _ body, _, .here, H, S, hy => by
    simp only [GlobalSent, Defs.usesAt, Defs.uses, Var.entry_here, ExprAt.usesWith, handlesC, sendsC,
      List.mem_append, List.mem_flatMap] at hy
    exact ExprAt.sent defs (fun y H S h => Defs.sent defs y H S h) body (fun x hx => hy.1 x (.inl hx))
      (fun w hw => hy.2 w (.inl hw))
      (fun y' hy' => ⟨fun x hx => hy.1 x (.inr ⟨y', hy', hx⟩), fun w hw => hy.2 w (.inr ⟨y', hy', hw⟩)⟩) () trivial
  | _ :: _, .snoc defs _ _, _, .there v, H, S, hy =>
    Defs.sent defs v H S (by simpa [GlobalSent, Defs.usesAt, Defs.uses, Var.entry_there] using hy)

/-- A closure's value is `Sent` at `H` and `S` where the handles its body uses, through the globals it calls too, are
of `H` and named, and each send there sends a handle of `S`: what it captured is data. -/
theorem Closure.sent {t : Ty} (f : Closure t) {H S : List HandleSite}
    (hh : ∀ x ∈ f.uses handlesC, x ∈ H ∧ x.name.isSome = true) (hs : ∀ w ∈ f.uses sendsC, ∀ x ∈ w.handlesIn H, x ∈ S) :
    Sent H S t f.eval := by
  simp only [Closure.uses, ExprAt.uses, ExprAt.usesWith, handlesC, sendsC, List.mem_append, List.mem_flatMap] at hh hs
  exact ExprAt.sent f.source.defs (fun y H S h => Defs.sent f.source.defs y H S h) f.source.body
    (fun x hx => hh x (.inl hx)) (fun w hw => hs w (.inl hw))
    (fun y hy => ⟨fun x hx => hh x (.inr ⟨y, hy, hx⟩), fun w hw => hs w (.inr ⟨y, hy, hw⟩)⟩) _
    (sents_data _ (by simpa [Ty.isData] using f.source.hΓ) _)

end Tazuna.Ir
