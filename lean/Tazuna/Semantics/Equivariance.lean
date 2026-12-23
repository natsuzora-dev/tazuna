import Tazuna.Semantics.Rename
import Tazuna.Semantics.TyPredicates

namespace Tazuna.Ir

variable {T : Signatures}

variable {R : ValRen}

section Lemmas

theorem Ty.rel0_down {t : Ty} (h : t.isStructureFree T = true) {x y : t.den T} (hxy : Ty.relV R t x y) :
    Ty.rel0 R t (Ty.down t h x) (Ty.down t h y) :=
  (Ty.relV_up t h _ _).1 (by rw [Ty.up_down, Ty.up_down]; exact hxy)

theorem Ty.relV_up_of {t : Ty} (h : t.isStructureFree T = true) {x y : t.den0 T} (hxy : Ty.rel0 R t x y) :
    Ty.relV (T := T) R t (Ty.up t h x) (Ty.up t h y) :=
  (Ty.relV_up t h _ _).2 hxy

theorem Ty.deq_down {t : Ty} (h : t.isStructureFree T = true) (x y : t.den T) : Ty.deq T t x y = Ty.deq0 t (Ty.down t h x) (Ty.down t h y) := by
  conv => lhs; rw [← Ty.up_down t h x, ← Ty.up_down t h y]
  exact Ty.deq_up t h _ _

theorem Ty.relV_deq {t : Ty} (hc : t.comparable T = true) {x y x' y' : t.den T} (h : Ty.relV R t x y)
    (h' : Ty.relV R t x' y') : Ty.deq T t x x' = Ty.deq T t y y' := by
  have hd := Ty.isStructureFree_of_comparable t hc
  rw [Ty.deq_down hd, Ty.deq_down hd]
  exact Ty.rel0_deq t hc (Ty.rel0_down hd h) (Ty.rel0_down hd h')

theorem Ty.deq_symm {t : Ty} (hc : t.comparable T = true) {x y : t.den T} (e : Ty.deq T t x y = true) : Ty.deq T t y x = true := by
  have hd := Ty.isStructureFree_of_comparable t hc
  rw [Ty.deq_down hd] at e ⊢
  exact Ty.deq0_symm hc e

theorem Ty.deq_trans {t : Ty} (hc : t.comparable T = true) {x y z : t.den T} (e : Ty.deq T t x y = true)
    (e' : Ty.deq T t y z = true) : Ty.deq T t x z = true := by
  have hd := Ty.isStructureFree_of_comparable t hc
  rw [Ty.deq_down hd] at e e' ⊢
  exact Ty.deq0_trans hc e e'

theorem Ty.relV_bool {a b : Ty.bool.den T} (h : Ty.relV R Ty.bool a b) : Ty.toBool a = Ty.toBool b :=
  Ty.relWith_bool.1 h

theorem Ty.relV_ofBool (x : Bool) : Ty.relV (T := T) R Ty.bool (Ty.ofBool x) (Ty.ofBool x) :=
  Ty.relWith_bool.2 rfl

theorem Ty.relV_ofBool_eq {x y : Bool} (h : x = y) : Ty.relV (T := T) R Ty.bool (Ty.ofBool x) (Ty.ofBool y) :=
  h ▸ Ty.relV_ofBool x

theorem Multi.eq_perm {α : Type} {xs ys : List α} : Multi (· = ·) xs ys → xs.Perm ys
  | ⟨zs, h, hz⟩ => by
    have : xs = zs := by
      clear hz
      induction xs generalizing zs with
      | nil => cases zs <;> simp_all [Forall2]
      | cons x xs ih =>
        cases zs with
        | nil => exact h.elim
        | cons z zs => obtain ⟨rfl, h⟩ := h; rw [ih zs h]
    exact this ▸ hz

theorem sumBy_multi {α β : Type} {r : α → β → Prop} {f : α → Int} {g : β → Int} (hfg : ∀ a b, r a b → f a = g b)
    {xs : List α} {ys : List β} (h : Multi r xs ys) : Builtin.sumBy f xs = Builtin.sumBy g ys := by
  unfold Builtin.sumBy
  rw [(Multi.eq_perm (h.map (r' := (· = ·)) hfg)).foldl_eq' (fun _ _ _ _ _ => by omega)]

theorem foldl_rel {α β γ δ : Type} {r : α → β → Prop} {s : γ → δ → Prop} {f : γ → α → γ} {g : δ → β → δ}
    (hfg : ∀ c d a b, s c d → r a b → s (f c a) (g d b)) :
    {xs : List α} → {ys : List β} → Forall2 r xs ys → {c : γ} → {d : δ} → s c d → s (xs.foldl f c) (ys.foldl g d)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, ⟨hab, hr⟩, _, _, h => foldl_rel hfg hr (hfg _ _ _ _ h hab)
  | [], _ :: _, h, _, _, _ | _ :: _, [], h, _, _, _ => h.elim

theorem Multi.singleton {α β : Type} {r : α → β → Prop} {a : α} {ys : List β} (h : Multi r [a] ys) :
    ∃ b, ys = [b] ∧ r a b := by
  obtain ⟨zs, h, hz⟩ := h
  match zs, h with
  | [b], ⟨hab, _⟩ => exact ⟨b, (List.perm_singleton.1 hz.symm), hab⟩

end Lemmas

section Pick

theorem foldl_best_perm {op : Int → Int → Int} (hc : ∀ a b, op a b = op b a) (ha : ∀ a b c, op (op a b) c = op a (op b c))
    {x y : Int} {l l' : List Int} (hp : (x :: l).Perm (y :: l')) :
    l.foldl (fun m k => op k m) x = l'.foldl (fun m k => op k m) y := by
  have rc : ∀ (L : List Int), ∀ a ∈ L, ∀ b ∈ L, ∀ z, op b (op a z) = op a (op b z) :=
    fun _ a _ b _ z => by rw [← ha, hc b a, ha]
  have perm : ∀ {L L' : List Int}, L.Perm L' → ∀ z, L.foldl (fun m k => op k m) z = L'.foldl (fun m k => op k m) z :=
    fun hL z => hL.foldl_eq' (fun a ha b hb z => rc _ a ha b hb z) z
  by_cases hxy : x = y
  · subst hxy; exact perm (List.perm_cons x |>.1 hp) x
  · have hy : y ∈ l := by
      have := hp.mem_iff.2 List.mem_cons_self
      rcases List.mem_cons.1 this with h | h
      · exact absurd h.symm hxy
      · exact h
    have hl : l.Perm (y :: l.erase y) := List.perm_cons_erase hy
    have hl' : l'.Perm (x :: l.erase y) :=
      (List.perm_cons y).1 (hp.symm.trans ((hl.cons x).trans (List.Perm.swap y x _)))
    rw [perm hl x, perm hl' y]
    simp only [List.foldl_cons, hc]

theorem pick_multi {α β : Type} {r : α → β → Prop} {wins : Int → Int → Bool} {op : Int → Int → Int}
    (hop : ∀ m y, (if wins y m then y else m) = op y m) (hc : ∀ a b, op a b = op b a)
    (ha : ∀ a b c, op (op a b) c = op a (op b c)) {key : α → Int} {key' : β → Int}
    (hk : ∀ a b, r a b → key a = key' b) {xs : List α} {ys : List β} (h : Multi r xs ys) :
    (∃ e, Builtin.pick wins key xs = .error e ∧ Builtin.pick wins key' ys = .error e) ∨
      ∃ a b, Builtin.pick wins key xs = .ok a ∧ Builtin.pick wins key' ys = .ok b ∧ r a b := by
  match xs, ys, h.length_eq with
  | [], [], _ => exact .inl ⟨.empty, rfl, rfl⟩
  | x :: rest, y :: rest', _ =>
    have hb : rest.foldl (fun m z => if wins (key z) m then key z else m) (key x) =
        rest'.foldl (fun m z => if wins (key' z) m then key' z else m) (key' y) := by
      have e1 : rest.foldl (fun m z => if wins (key z) m then key z else m) (key x) =
          (rest.map key).foldl (fun m k => op k m) (key x) := by rw [List.foldl_map]; simp only [hop]
      have e2 : rest'.foldl (fun m z => if wins (key' z) m then key' z else m) (key' y) =
          (rest'.map key').foldl (fun m k => op k m) (key' y) := by rw [List.foldl_map]; simp only [hop]
      rw [e1, e2]
      exact foldl_best_perm hc ha (Multi.eq_perm (h.map (r' := (· = ·)) hk))
    unfold Builtin.pick
    simp only
    rw [hb]
    have hf := h.filter (p := (key · == rest'.foldl (fun m z => if wins (key' z) m then key' z else m) (key' y)))
      (q := (key' · == rest'.foldl (fun m z => if wins (key' z) m then key' z else m) (key' y)))
      (fun a b hab => by rw [hk a b hab])
    generalize (x :: rest).filter _ = l at hf
    generalize (y :: rest').filter _ = l' at hf
    match l, l' with
    | [a], l' =>
      obtain ⟨b, rfl, hab⟩ := hf.singleton
      exact .inr ⟨a, b, rfl, rfl, hab⟩
    | l, [b] =>
      obtain ⟨a, rfl, hab⟩ := hf.flip.singleton
      exact .inr ⟨a, b, rfl, rfl, hab⟩
    | [], [] => exact .inl ⟨.tie, rfl, rfl⟩
    | [], _ :: _ :: _ | _ :: _ :: _, [] => exact absurd hf.length_eq (by simp)
    | _ :: _ :: _, _ :: _ :: _ => exact .inl ⟨.tie, rfl, rfl⟩

theorem ofPick_rel {a : Ty} {x y : Except Builtin.PickFailure (a.den T)}
    (h : (∃ e, x = .error e ∧ y = .error e) ∨ ∃ u v, x = .ok u ∧ y = .ok v ∧ Ty.relV R a u v) :
    Ty.relV R (Ty.result a .pickError) (Ty.ofPick x) (Ty.ofPick y) := by
  rcases h with ⟨e, rfl, rfl⟩ | ⟨u, v, rfl, rfl, huv⟩
  · cases e <;> exact Ty.relWith_adt.2 ⟨Ty.relWith_adt.2 trivial, trivial⟩
  · exact Ty.relWith_adt.2 ⟨huv, trivial⟩

end Pick

section Table
variable {K V : Ty}

theorem tableInsert_rel (hK : K.comparable T = true) {t t' : (Ty.table K V).den T} {k k' : K.den T} {v v' : V.den T}
    (ht : Ty.relV R (.table K V) t t') (hk : Ty.relV R K k k') (hv : Ty.relV R V v v') :
    Ty.relV R (.table K V) (Builtin.tableInsert (Ty.eqV T K) (Ty.eqV_eq K) k v t)
      (Builtin.tableInsert (Ty.eqV T K) (Ty.eqV_eq K) k' v' t') := by
  refine Ty.relWith_table.2 (show Multi _ ((Builtin.tableRemove (Ty.eqV T K) k t).1 ++ [(k, v)])
    ((Builtin.tableRemove (Ty.eqV T K) k' t').1 ++ [(k', v')]) from ?_)
  refine Multi.append (Multi.filter (fun a b hab => ?_) (Ty.relWith_table.1 ht)) (Multi.cons ⟨hk, hv⟩ Multi.nil)
  simp only [Builtin.sameKey, Ty.eqV_eq, Ty.relV_deq hK hk hab.1, Ty.relV_deq hK hab.1 hk]

theorem tableRemove_rel (hK : K.comparable T = true) {t t' : (Ty.table K V).den T} {k k' : K.den T}
    (ht : Ty.relV R (.table K V) t t') (hk : Ty.relV R K k k') :
    Ty.relV R (.table K V) (Builtin.tableRemove (Ty.eqV T K) k t) (Builtin.tableRemove (Ty.eqV T K) k' t') :=
  Ty.relWith_table.2 (Multi.filter (fun a b hab => by
    simp only [Builtin.sameKey, Ty.eqV_eq, Ty.relV_deq hK hk hab.1, Ty.relV_deq hK hab.1 hk]) (Ty.relWith_table.1 ht))

theorem lookup_rel (hK : K.comparable T = true) {t t' : (Ty.table K V).den T} {k k' : K.den T}
    (ht : Ty.relV R (.table K V) t t') (hk : Ty.relV R K k k') :
    Option.Rel (Ty.relV R V) (lookupBy (Ty.deq T K) k t.1) (lookupBy (Ty.deq T K) k' t'.1) := by
  obtain ⟨zs, h, hz⟩ := Ty.relWith_table.1 ht
  have := lookupBy_forall2 (fk := Ty.deq T K) (gk := Ty.deq T K) (rv := Ty.relV R V)
    (fun _ _ _ _ => Ty.relV_deq hK) hk h
  rwa [lookupBy_perm (fk := Ty.deq T K) (fun _ _ => Ty.deq_symm hK) (fun _ _ _ => Ty.deq_trans hK) (keysUnique_perm hz.symm t'.2) hz]
    at this

end Table

theorem Self.commands_of {d e c : Ty} {ds : List (DeclaredV T d e c)} (h : ∀ decl ∈ ds, decl = decl → DeclaredV.Self R decl) :
    ∀ x ∈ ds.filterMap DeclaredV.command?, CommandEntry.Self R x := by
  intro x hx
  obtain ⟨decl, hd, hdx⟩ := List.mem_filterMap.1 hx
  match decl, hdx, h decl hd rfl with
  | .command _, rfl, hs => exact hs
  | .query _, h, _ | .ownCommand _, h, _ | .ownQuery _, h, _ | .externalCommand .., h, _ | .externalQuery .., h, _
  | .topic .., h, _ => cases h

theorem Self.queries_of {d e c : Ty} {ds : List (DeclaredV T d e c)} (h : ∀ decl ∈ ds, decl = decl → DeclaredV.Self R decl) :
    ∀ x ∈ ds.filterMap DeclaredV.query?, QueryEntry.Self R x := by
  intro x hx
  obtain ⟨decl, hd, hdx⟩ := List.mem_filterMap.1 hx
  match decl, hdx, h decl hd rfl with
  | .query _, rfl, hs => exact hs
  | .command _, h, _ | .ownCommand _, h, _ | .ownQuery _, h, _ | .externalCommand .., h, _ | .externalQuery .., h, _
  | .topic .., h, _ => cases h

theorem Self.ownCommands_of {d e c : Ty} {ds : List (DeclaredV T d e c)} (h : ∀ decl ∈ ds, decl = decl → DeclaredV.Self R decl) :
    ∀ x ∈ ds.filterMap DeclaredV.ownCommand?, CommandEntry.Self R x := by
  intro x hx
  obtain ⟨decl, hd, hdx⟩ := List.mem_filterMap.1 hx
  match decl, hdx, h decl hd rfl with
  | .ownCommand _, rfl, hs => exact hs
  | .command _, h, _ | .query _, h, _ | .ownQuery _, h, _ | .externalCommand .., h, _ | .externalQuery .., h, _
  | .topic .., h, _ => cases h

theorem Self.ownQueries_of {d e c : Ty} {ds : List (DeclaredV T d e c)} (h : ∀ decl ∈ ds, decl = decl → DeclaredV.Self R decl) :
    ∀ x ∈ ds.filterMap DeclaredV.ownQuery?, QueryEntry.Self R x := by
  intro x hx
  obtain ⟨decl, hd, hdx⟩ := List.mem_filterMap.1 hx
  match decl, hdx, h decl hd rfl with
  | .ownQuery _, rfl, hs => exact hs
  | .command _, h, _ | .query _, h, _ | .ownCommand _, h, _ | .externalCommand .., h, _ | .externalQuery .., h, _
  | .topic .., h, _ => cases h

theorem Prim.den_rel (p : Prim) (pl : PrimAt p) (args : List Ty) (h : p.ok T args = true) :
    Ty.relV R (p.ty.inst args) (p.den T pl args h) (p.den T pl args h) := by
  refine Ty.relWith_fn.2 ?_
  cases p with
  | length => rintro ⟨s, ⟨⟩⟩ ⟨s', ⟨⟩⟩ ⟨hs, -⟩; exact Ty.relWith_int.2 (congrArg (Gleam.length ∘ Subtype.val) (Ty.relWith_str.1 hs))
  | bagFromList => rintro ⟨xs, ⟨⟩⟩ ⟨ys, ⟨⟩⟩ ⟨hxs, -⟩; exact Ty.relWith_bag.2 (Multi.of_forall2 (Ty.relWith_list.1 hxs))
  | bagInsert => rintro ⟨xs, x, ⟨⟩⟩ ⟨ys, y, ⟨⟩⟩ ⟨hxs, hx, -⟩; exact Ty.relWith_bag.2 (Multi.cons hx (Ty.relWith_bag.1 hxs))
  | bagSize => rintro ⟨xs, ⟨⟩⟩ ⟨ys, ⟨⟩⟩ ⟨hxs, -⟩; exact Ty.relWith_int.2 (congrArg (fun n : Nat => (n : Int)) (Ty.relWith_bag.1 hxs).length_eq)
  | bagFilter =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨ys, g, ⟨⟩⟩ ⟨hxs, hf, -⟩
    exact Ty.relWith_bag.2 (Multi.filter (fun x y hxy => Ty.relV_bool (Ty.relWith_fn.1 hf (x, ()) (y, ()) ⟨hxy, trivial⟩))
      (Ty.relWith_bag.1 hxs))
  | bagMap =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨ys, g, ⟨⟩⟩ ⟨hxs, hf, -⟩
    exact Ty.relWith_bag.2 (Multi.map (fun x y hxy => Ty.relWith_fn.1 hf (x, ()) (y, ()) ⟨hxy, trivial⟩) (Ty.relWith_bag.1 hxs))
  | bagCount =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨ys, g, ⟨⟩⟩ ⟨hxs, hf, -⟩
    exact Ty.relWith_int.2 (congrArg (fun n : Nat => (n : Int))
      (Multi.filter (fun x y hxy => Ty.relV_bool (Ty.relWith_fn.1 hf (x, ()) (y, ()) ⟨hxy, trivial⟩)) (Ty.relWith_bag.1 hxs)).length_eq)
  | bagSum =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨ys, g, ⟨⟩⟩ ⟨hxs, hf, -⟩
    exact Ty.relWith_int.2 (sumBy_multi (fun x y hxy => Ty.relWith_int.1 (Ty.relWith_fn.1 hf (x, ()) (y, ()) ⟨hxy, trivial⟩))
      (Ty.relWith_bag.1 hxs))
  | bagAny =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨ys, g, ⟨⟩⟩ ⟨hxs, hf, -⟩
    have e := (Ty.relWith_bag.1 hxs).any_eq (fun x y hxy => Ty.relV_bool (Ty.relWith_fn.1 hf (x, ()) (y, ()) ⟨hxy, trivial⟩))
    exact Ty.relWith_bool.2 (congrArg Ty.ofBool e)
  | bagAll =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨ys, g, ⟨⟩⟩ ⟨hxs, hf, -⟩
    have e := (Ty.relWith_bag.1 hxs).all_eq (fun x y hxy => Ty.relV_bool (Ty.relWith_fn.1 hf (x, ()) (y, ()) ⟨hxy, trivial⟩))
    exact Ty.relWith_bool.2 (congrArg Ty.ofBool e)
  | bagContains =>
    rintro ⟨xs, x, ⟨⟩⟩ ⟨ys, y, ⟨⟩⟩ ⟨hxs, hx, -⟩
    simp only [Prim.den, Ty.eqV_eq]
    exact Ty.relV_ofBool_eq ((Ty.relWith_bag.1 hxs).any_eq (fun a b hab => Ty.relV_deq (Prim.comparableOf h rfl) hx hab))
  | bagMinBy =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨ys, g, ⟨⟩⟩ ⟨hxs, hf, -⟩
    exact ofPick_rel (pick_multi (op := min) (fun m y => by simp only [Int.min_def, decide_eq_true_eq]; split <;> split <;> omega)
      Int.min_comm Int.min_assoc (fun x y hxy => Ty.relWith_int.1 (Ty.relWith_fn.1 hf (x, ()) (y, ()) ⟨hxy, trivial⟩)) (Ty.relWith_bag.1 hxs))
  | bagMaxBy =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨ys, g, ⟨⟩⟩ ⟨hxs, hf, -⟩
    exact ofPick_rel (pick_multi (op := max) (fun m y => by simp only [Int.max_def, decide_eq_true_eq]; split <;> split <;> omega)
      Int.max_comm Int.max_assoc (fun x y hxy => Ty.relWith_int.1 (Ty.relWith_fn.1 hf (x, ()) (y, ()) ⟨hxy, trivial⟩)) (Ty.relWith_bag.1 hxs))
  | tableNew => intro _ _ _; exact Ty.relWith_table.2 Multi.nil
  | tableFromList =>
    rintro ⟨ps, ⟨⟩⟩ ⟨ps', ⟨⟩⟩ ⟨hps, -⟩
    refine foldl_rel (fun t t' kv kv' ht hkv => ?_) (Ty.relWith_list.1 hps) (Ty.relWith_table.2 Multi.nil)
    obtain ⟨k, v, ⟨⟩⟩ := kv
    obtain ⟨k', v', ⟨⟩⟩ := kv'
    exact tableInsert_rel (Prim.comparableOf h rfl) ht (Ty.relWith_tuple.1 hkv).1 (Ty.relWith_tuple.1 hkv).2.1
  | tableInsert =>
    rintro ⟨t, k, v, ⟨⟩⟩ ⟨t', k', v', ⟨⟩⟩ ⟨ht, hk, hv, -⟩
    exact tableInsert_rel (Prim.comparableOf h rfl) ht hk hv
  | tableRemove =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨t', k', ⟨⟩⟩ ⟨ht, hk, -⟩
    exact tableRemove_rel (Prim.comparableOf h rfl) ht hk
  | tableGet =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨t', k', ⟨⟩⟩ ⟨ht, hk, -⟩
    have hc : ((Ty.param 0).inst args).comparable T = true := Prim.comparableOf h rfl
    have := lookup_rel hc ht hk
    simp only [Prim.den, Ty.eqV_eq]
    show Ty.relV R _ (match lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
        | .some v => Ty.ok (e := Ty.nil) v | .none => Ty.error (e := Ty.nil) (.inl ()))
      (match lookupBy (Ty.deq T ((Ty.param 0).inst args)) k' t'.1 with
        | .some v => Ty.ok (e := Ty.nil) v | .none => Ty.error (e := Ty.nil) (.inl ()))
    revert this
    cases lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 <;>
      cases lookupBy (Ty.deq T ((Ty.param 0).inst args)) k' t'.1 <;> intro hr <;> cases hr
    · exact Ty.relWith_adt.2 ⟨Ty.relWith_adt.2 trivial, trivial⟩
    · exact Ty.relWith_adt.2 ⟨by assumption, trivial⟩
  | tableSize => rintro ⟨t, ⟨⟩⟩ ⟨t', ⟨⟩⟩ ⟨ht, -⟩; exact Ty.relWith_int.2 (congrArg (fun n : Nat => (n : Int)) (Multi.length_eq (Ty.relWith_table.1 ht)))
  | tableKeys => rintro ⟨t, ⟨⟩⟩ ⟨t', ⟨⟩⟩ ⟨ht, -⟩; exact Ty.relWith_bag.2 (Multi.map (fun _ _ h => h.1) (Ty.relWith_table.1 ht))
  | tableValues => rintro ⟨t, ⟨⟩⟩ ⟨t', ⟨⟩⟩ ⟨ht, -⟩; exact Ty.relWith_bag.2 (Multi.map (fun _ _ h => h.2) (Ty.relWith_table.1 ht))
  | tableFilter =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨t', g, ⟨⟩⟩ ⟨ht, hf, -⟩
    exact Ty.relWith_table.2 (Multi.filter (fun a b hab => Ty.relV_bool (Ty.relWith_fn.1 hf (a.1, a.2, ()) (b.1, b.2, ())
      ⟨hab.1, hab.2, trivial⟩)) (Ty.relWith_table.1 ht))
  | tableMap =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨t', g, ⟨⟩⟩ ⟨ht, hf, -⟩
    exact Ty.relWith_table.2 (Multi.map (fun a b hab => ⟨hab.1, Ty.relWith_fn.1 hf (a.1, a.2, ()) (b.1, b.2, ())
      ⟨hab.1, hab.2, trivial⟩⟩) (Ty.relWith_table.1 ht))
  | tableCount =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨t', g, ⟨⟩⟩ ⟨ht, hf, -⟩
    exact Ty.relWith_int.2 (congrArg (fun n : Nat => (n : Int)) (Multi.filter (p := fun (k, v) => Ty.toBool (f (k, v, ())))
      (q := fun (k, v) => Ty.toBool (g (k, v, ())))
      (fun a b hab => Ty.relV_bool (Ty.relWith_fn.1 hf (a.1, a.2, ()) (b.1, b.2, ()) ⟨hab.1, hab.2, trivial⟩))
      (Ty.relWith_table.1 ht)).length_eq)
  | tableAny =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨t', g, ⟨⟩⟩ ⟨ht, hf, -⟩
    have e := Multi.any_eq (p := fun (k, v) => Ty.toBool (f (k, v, ())))
      (q := fun (k, v) => Ty.toBool (g (k, v, ())))
      (fun a b hab => Ty.relV_bool (Ty.relWith_fn.1 hf (a.1, a.2, ()) (b.1, b.2, ()) ⟨hab.1, hab.2, trivial⟩)) (Ty.relWith_table.1 ht)
    exact Ty.relWith_bool.2 (congrArg Ty.ofBool e)
  | tableAll =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨t', g, ⟨⟩⟩ ⟨ht, hf, -⟩
    have e := Multi.all_eq (p := fun (k, v) => Ty.toBool (f (k, v, ())))
      (q := fun (k, v) => Ty.toBool (g (k, v, ())))
      (fun a b hab => Ty.relV_bool (Ty.relWith_fn.1 hf (a.1, a.2, ()) (b.1, b.2, ()) ⟨hab.1, hab.2, trivial⟩)) (Ty.relWith_table.1 ht)
    exact Ty.relWith_bool.2 (congrArg Ty.ofBool e)
  | dateAddDays =>
    rintro ⟨d, n, ⟨⟩⟩ ⟨d', n', ⟨⟩⟩ ⟨hd, hn, -⟩
    refine Ty.relWith_point.2 (show @HAdd.hAdd Int Int Int _ d n = @HAdd.hAdd Int Int Int _ d' n' from ?_)
    rw [show d = d' from Ty.relWith_point.1 hd, show n = n' from Ty.relWith_int.1 hn]
  | dateDaysBetween =>
    rintro ⟨a, b, ⟨⟩⟩ ⟨a', b', ⟨⟩⟩ ⟨ha, hb, -⟩
    refine Ty.relWith_int.2 (show @HSub.hSub Int Int Int _ b a = @HSub.hSub Int Int Int _ b' a' from ?_)
    rw [show a = a' from Ty.relWith_point.1 ha, show b = b' from Ty.relWith_point.1 hb]
  | dateFromEpochDay =>
    rintro ⟨n, ⟨⟩⟩ ⟨n', ⟨⟩⟩ ⟨hn, -⟩
    obtain rfl : n = n' := Ty.relWith_int.1 hn
    exact Ty.relWith_point.2 rfl
  | durationMilliseconds | durationSeconds | durationMinutes | durationHours =>
    rintro ⟨n, ⟨⟩⟩ ⟨n', ⟨⟩⟩ ⟨hn, -⟩
    obtain rfl : n = n' := Ty.relWith_int.1 hn
    exact Ty.relWith_span.2 rfl
  | durationAdd =>
    rintro ⟨a, b, ⟨⟩⟩ ⟨a', b', ⟨⟩⟩ ⟨ha, hb, -⟩
    obtain rfl : a = a' := Ty.relWith_span.1 ha
    obtain rfl : b = b' := Ty.relWith_span.1 hb
    exact Ty.relWith_span.2 rfl
  | instantAdd =>
    rintro ⟨d, n, ⟨⟩⟩ ⟨d', n', ⟨⟩⟩ ⟨hd, hn, -⟩
    have e := ValRen.point_ms_eq (a := d) (b := d') (Ty.relWith_point.1 hd)
    obtain rfl : n = n' := Ty.relWith_span.1 hn
    refine Ty.relWith_point.2 ?_
    exact ValRen.point_ms_of (show @HAdd.hAdd Int Int Int _ d' n = @HAdd.hAdd Int Int Int _ d n + R.shift by omega)
  | instantDiff =>
    rintro ⟨a, b, ⟨⟩⟩ ⟨a', b', ⟨⟩⟩ ⟨ha, hb, -⟩
    have ea := ValRen.point_ms_eq (a := a) (b := a') (Ty.relWith_point.1 ha)
    have eb := ValRen.point_ms_eq (a := b) (b := b') (Ty.relWith_point.1 hb)
    refine Ty.relWith_span.2 (show @HSub.hSub Int Int Int _ b a = @HSub.hSub Int Int Int _ b' a' from ?_)
    omega
  | instantIsBefore =>
    rintro ⟨a, b, ⟨⟩⟩ ⟨a', b', ⟨⟩⟩ ⟨ha, hb, -⟩
    have ea := ValRen.point_ms_eq (a := a) (b := a') (Ty.relWith_point.1 ha)
    have eb := ValRen.point_ms_eq (a := b) (b := b') (Ty.relWith_point.1 hb)
    refine Ty.relV_ofBool_eq (decide_eq_decide.2 ?_)
    dsimp only
    omega
  | instantIsAfter =>
    rintro ⟨a, b, ⟨⟩⟩ ⟨a', b', ⟨⟩⟩ ⟨ha, hb, -⟩
    have ea := ValRen.point_ms_eq (a := a) (b := a') (Ty.relWith_point.1 ha)
    have eb := ValRen.point_ms_eq (a := b) (b := b') (Ty.relWith_point.1 hb)
    refine Ty.relV_ofBool_eq (decide_eq_decide.2 ?_)
    dsimp only
    omega
  | require =>
    rintro ⟨c, j, f, ⟨⟩⟩ ⟨c', j', g, ⟨⟩⟩ ⟨hc, hj, hf, -⟩
    show Ty.relV R _ (if Ty.toBool c then f () else Ty.error j) (if Ty.toBool c' then g () else Ty.error j')
    rw [Ty.relV_bool hc]
    cases Ty.toBool c'
    · exact Ty.relWith_adt.2 ⟨hj, trivial⟩
    · exact Ty.relWith_fn.1 hf () () trivial
  | tableLookup =>
    rintro ⟨t, k, j, f, ⟨⟩⟩ ⟨t', k', j', g, ⟨⟩⟩ ⟨ht, hk, hj, hf, -⟩
    have hc : ((Ty.param 0).inst args).comparable T = true := Prim.comparableOf h rfl
    have := lookup_rel hc ht hk
    simp only [Prim.den, Ty.eqV_eq]
    show Ty.relV R _ (match lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
        | .some v => f (v, ()) | .none => Ty.error j)
      (match lookupBy (Ty.deq T ((Ty.param 0).inst args)) k' t'.1 with | .some v => g (v, ()) | .none => Ty.error j')
    revert this
    cases lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 <;>
      cases lookupBy (Ty.deq T ((Ty.param 0).inst args)) k' t'.1 <;> intro hr <;> cases hr
    · exact Ty.relWith_adt.2 ⟨hj, trivial⟩
    · exact Ty.relWith_fn.1 hf _ _ ⟨by assumption, trivial⟩
  | fresh =>
    rintro ⟨s, i, ⟨⟩⟩ ⟨s', i', ⟨⟩⟩ ⟨hs, hi, -⟩
    obtain rfl : i = i' := Ty.relWith_str.1 hi
    exact Ty.relWith_id.2 (.inr ⟨s, s', i, Ty.relWith_dsl.1 hs, rfl, rfl⟩)
  | outsideId =>
    rintro ⟨n, ⟨⟩⟩ ⟨n', ⟨⟩⟩ ⟨hn, -⟩
    obtain rfl : n = n' := Ty.relWith_str.1 hn
    exact Ty.relWith_id.2 (.inl ⟨n, rfl, rfl⟩)
  | rule =>
    rintro ⟨n, f, ⟨⟩⟩ ⟨n', f', ⟨⟩⟩ ⟨hn, hf, -⟩
    exact Ty.relWith_dsl.2 ⟨Ty.relWith_str.1 hn, Ty.relWith_dsl.1 hf⟩
  | command =>
    rintro ⟨cl, acc, dec, ens, ⟨⟩⟩ ⟨cl', acc', dec', ens', ⟨⟩⟩ ⟨hcl, hacc, hdec, hens, -⟩
    refine Ty.relWith_dsl.2 ⟨rfl, fun he => ?_⟩
    simp only [Prim.den] at he
    obtain ⟨-, -, -, hcl', hacc', hdec', hens', -⟩ := CommandEntry.mk.inj (congrArg Subtype.val he)
    dsimp only at hcl' hacc' hdec' hens'
    cases eq_of_heq hacc'; cases eq_of_heq hdec'; cases eq_of_heq hens'
    exact ⟨(congrArg (Ty.rel0 R _ _) (congrArg Subtype.val hcl')).mpr (Ty.relWith_dsl.1 hcl),
      fun x hx => (Ty.relWith_dsl.1 (forall2_self (Ty.relWith_list.1 hacc) x hx)).2, Ty.relWith_dsl.1 hdec,
      fun x hx => (Ty.relWith_dsl.1 (forall2_self (Ty.relWith_list.1 hens) x hx)).2⟩
  | query =>
    rintro ⟨cl, acc, res, ⟨⟩⟩ ⟨cl', acc', res', ⟨⟩⟩ ⟨hcl, hacc, hres, -⟩
    refine Ty.relWith_dsl.2 ⟨rfl, fun he => ?_⟩
    simp only [Prim.den] at he
    obtain ⟨-, -, -, hcl', hacc', hres', -⟩ := QueryEntry.mk.inj (congrArg Subtype.val he)
    dsimp only at hcl' hacc' hres'
    cases eq_of_heq hacc'; cases eq_of_heq hres'
    exact ⟨(congrArg (Ty.rel0 R _ _) (congrArg Subtype.val hcl')).mpr (Ty.relWith_dsl.1 hcl),
      fun x hx => (Ty.relWith_dsl.1 (forall2_self (Ty.relWith_list.1 hacc) x hx)).2, Ty.relWith_dsl.1 hres⟩
  | ownCommand =>
    rintro ⟨acc, dec, ens, ⟨⟩⟩ ⟨acc', dec', ens', ⟨⟩⟩ ⟨hacc, hdec, hens, -⟩
    refine Ty.relWith_dsl.2 ⟨rfl, fun he => ?_⟩
    simp only [Prim.den] at he
    obtain ⟨-, -, -, -, hacc', hdec', hens', -⟩ := CommandEntry.mk.inj (congrArg Subtype.val he)
    cases eq_of_heq hacc'; cases eq_of_heq hdec'; cases eq_of_heq hens'
    exact ⟨trivial, fun x hx => (Ty.relWith_dsl.1 (forall2_self (Ty.relWith_list.1 hacc) x hx)).2,
      Ty.relWith_dsl.1 hdec, fun x hx => (Ty.relWith_dsl.1 (forall2_self (Ty.relWith_list.1 hens) x hx)).2⟩
  | ownQuery =>
    rintro ⟨acc, res, ⟨⟩⟩ ⟨acc', res', ⟨⟩⟩ ⟨hacc, hres, -⟩
    refine Ty.relWith_dsl.2 ⟨rfl, fun he => ?_⟩
    simp only [Prim.den] at he
    obtain ⟨-, -, -, -, hacc', hres', -⟩ := QueryEntry.mk.inj (congrArg Subtype.val he)
    cases eq_of_heq hacc'; cases eq_of_heq hres'
    exact ⟨trivial, fun x hx => (Ty.relWith_dsl.1 (forall2_self (Ty.relWith_list.1 hacc) x hx)).2,
      Ty.relWith_dsl.1 hres⟩
  | outside =>
    rintro ⟨x, xs, ⟨⟩⟩ ⟨y, ys, ⟨⟩⟩ ⟨hx, hxs, -⟩
    refine Ty.relWith_dsl.2 (Ty.relWith_list.2 ⟨?_, Ty.relWith_list.1 ?_⟩)
    · exact Ty.rel0_down ((Ty.isStructureFree_inst (Prim.structureFreeOf h rfl) (.param 0)).trans rfl) hx
    · exact Ty.rel0_down ((Ty.isStructureFree_inst (Prim.structureFreeOf h rfl) (.list (.param 0))).trans rfl) hxs
  | machine =>
    rintro ⟨ins, ini, on, tm, req, inv, ⟨⟩⟩ ⟨ins', ini', on', tm', req', inv', ⟨⟩⟩
      ⟨hins, hini, hon, htm, heff, hinv, -⟩
    refine Ty.relWith_dsl.2 ⟨rfl, fun he => ?_⟩
    simp only [Prim.den] at he
    obtain ⟨-, -, -, hins', hini', hon', htm', heff', hinv', -⟩ := MachineV.mk.inj he
    cases eq_of_heq hins'; cases eq_of_heq hon'; cases eq_of_heq htm'; cases eq_of_heq heff'; cases eq_of_heq hinv'
    have hi := Ty.rel0_down ((Ty.isStructureFree_inst (Prim.structureFreeOf h rfl) (.param 3)).trans rfl) hini
    exact ⟨Ty.relWith_dsl.1 hins, Ty.relWith_dsl.1 hon, Ty.relWith_dsl.1 htm rfl,
      (congrArg (Ty.rel0 R _ _) (eq_of_heq hini')).mpr hi, Ty.relWith_dsl.1 heff rfl,
      fun x hx => (Ty.relWith_dsl.1 (forall2_self (Ty.relWith_list.1 hinv) x hx)).2⟩
  | timers =>
    rintro ⟨f, fir, ⟨⟩⟩ ⟨f', fir', ⟨⟩⟩ ⟨hf, -, -⟩
    refine Ty.relWith_dsl.2 fun he t ht => ?_
    simp only [Prim.den, Option.some.injEq] at he
    obtain ⟨rfl, rfl⟩ := TimersV.mk.inj he
    obtain rfl := Option.some.inj ht
    exact Ty.relWith_dsl.1 hf
  | noTimers => intro _ _ _; exact Ty.relWith_dsl.2 fun _ t ht => by cases ht
  | reaction =>
    rintro ⟨x, ⟨⟩⟩ ⟨x', ⟨⟩⟩ ⟨hx, -⟩
    refine Ty.relWith_dsl.2 ⟨rfl, fun h => ?_⟩
    simp only [Prim.den] at h
    obtain ⟨-, hx', -⟩ := ReactionV.mk.inj h
    exact Ty.relWith_dsl.1 hx hx'
  | declareCommand =>
    rintro ⟨x, ⟨⟩⟩ ⟨x', ⟨⟩⟩ ⟨hx, -⟩
    refine Ty.relWith_dsl.2 fun h => ?_
    simp only [Prim.den] at h
    exact (Ty.relWith_dsl.1 hx).2 (Subtype.ext (DeclaredV.command.inj h))
  | declareQuery =>
    rintro ⟨x, ⟨⟩⟩ ⟨x', ⟨⟩⟩ ⟨hx, -⟩
    refine Ty.relWith_dsl.2 fun h => ?_
    simp only [Prim.den] at h
    exact (Ty.relWith_dsl.1 hx).2 (Subtype.ext (DeclaredV.query.inj h))
  | declareOwnCommand =>
    rintro ⟨x, ⟨⟩⟩ ⟨x', ⟨⟩⟩ ⟨hx, -⟩
    refine Ty.relWith_dsl.2 fun h => ?_
    simp only [Prim.den] at h
    exact (Ty.relWith_dsl.1 hx).2 (Subtype.ext (DeclaredV.ownCommand.inj h))
  | declareOwnQuery =>
    rintro ⟨x, ⟨⟩⟩ ⟨x', ⟨⟩⟩ ⟨hx, -⟩
    refine Ty.relWith_dsl.2 fun h => ?_
    simp only [Prim.den] at h
    exact (Ty.relWith_dsl.1 hx).2 (Subtype.ext (DeclaredV.ownQuery.inj h))
  | declareTopic | declareExternalCommand | declareExternalQuery =>
    intro _ _ _; exact Ty.relWith_dsl.2 fun _ => trivial
  | commandInput | queryInput | topicInput | externalCommandInput | externalQueryInput =>
    intro _ _ _; exact Ty.relWith_dsl.2 trivial
  | model | explore | search | valuesFor => intro _ _ _; exact Ty.relWith_dsl.2 trivial
  | spec =>
    rintro ⟨vs, xs, ⟨⟩⟩ ⟨vs', xs', ⟨⟩⟩ ⟨hvs, -, -⟩
    refine Ty.relWith_dsl.2 fun h => ?_
    have hm : vs = vs' := (ServiceDecl.decls_resolve _ _ _).symm.trans
      ((congrArg (fun s : UnresolvedSpec T => s.services.map UnresolvedService.decl) h).trans (ServiceDecl.decls_resolve _ _ _))
    subst hm
    intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    have hs : ServiceDecl.Self R w := Ty.relWith_dsl.1 (forall2_self (Ty.relWith_list.1 hvs) w hw) rfl
    refine ⟨hs.initial, hs.apply, fun s hs' => ?_, hs.commands, hs.queries, hs.ownCommands, hs.ownQueries, hs.machines, hs.reactions, hs.deadlines,
      hs.invariants⟩
    obtain ⟨s0, hs0, rfl⟩ := List.mem_map.1 hs'
    exact hs.subscriptions s0 hs0
  | anyService =>
    rintro ⟨v, ⟨⟩⟩ ⟨w, ⟨⟩⟩ ⟨h, -⟩; exact Ty.relWith_dsl.2 fun e => Ty.relWith_dsl.1 h (Subtype.ext e)
  | service =>
    rintro ⟨n, ini, app, ds, subs, ms, xs, inv, rsp, bnd, scs, ⟨⟩⟩
      ⟨n', ini', app', ds', subs', ms', xs', inv', rsp', bnd', scs', ⟨⟩⟩
      ⟨-, hini, happ, hds, hsubs, hms, hxs, hinv, hrsp, -⟩
    refine Ty.relWith_dsl.2 fun h => ?_
    dsimp only [Prim.den] at h
    obtain ⟨-, -, -, -, hini', rfl, rfl, hsubs', rfl, rfl, rfl, rfl, -, -⟩ := ServiceOf.mk.inj (congrArg Subtype.val h)
    clear h
    obtain rfl := eq_of_heq hsubs'
    have hi := Ty.rel0_down ((Ty.isStructureFree_inst (Prim.structureFreeOf h rfl) (.param 0)).trans rfl) hini
    have hds := Ty.relWith_list.1 hds
    exact ⟨(congrArg (Ty.rel0 R _ _) (eq_of_heq hini')).mpr hi, Ty.relWith_dsl.1 happ,
      fun x hx => Ty.relWith_dsl.1 (forall2_self (Ty.relWith_list.1 hsubs) x hx) rfl,
      Self.commands_of fun d hd e => Ty.relWith_dsl.1 (forall2_self hds d hd) e,
      Self.queries_of fun d hd e => Ty.relWith_dsl.1 (forall2_self hds d hd) e,
      Self.ownCommands_of fun d hd e => Ty.relWith_dsl.1 (forall2_self hds d hd) e,
      Self.ownQueries_of fun d hd e => Ty.relWith_dsl.1 (forall2_self hds d hd) e,
      fun m hm => (Ty.relWith_dsl.1 (forall2_self (Ty.relWith_list.1 hms) m hm)).2 rfl,
      fun x hx => (Ty.relWith_dsl.1 (forall2_self (Ty.relWith_list.1 hxs) x hx)).2 rfl,
      fun x hx => Ty.relWith_dsl.1 (forall2_self (Ty.relWith_list.1 hrsp) x hx) rfl,
      fun x hx => (Ty.relWith_dsl.1 (forall2_self (Ty.relWith_list.1 hinv) x hx)).2⟩
  | subscribe =>
    rintro ⟨n, w, ⟨⟩⟩ ⟨n', w', ⟨⟩⟩ ⟨-, hw, -⟩
    refine Ty.relWith_dsl.2 fun h => ?_
    simp only [Prim.den] at h
    obtain ⟨-, -, hw', -⟩ := SubscriptionDecl.mk.inj h
    cases eq_of_heq hw'
    exact Ty.relWith_dsl.1 hw
  | externalCommand => intro _ _ _; exact Ty.relWith_dsl.2 rfl
  | externalQuery => rintro ⟨f, _⟩ ⟨f', _⟩ ⟨hf, -⟩; exact Ty.relWith_dsl.2 ⟨rfl, Ty.relWith_dsl.1 hf⟩
  | topic => intro _ _ _; exact Ty.relWith_dsl.2 rfl
  | requestExternalCommand =>
    rintro ⟨n, x, f, ⟨⟩⟩ ⟨n', x', f', ⟨⟩⟩ ⟨hn, hx, hf, -⟩
    obtain rfl : n = n' := Ty.relWith_dsl.1 hn
    exact Ty.relWith_dsl.2 (.external (.mk _ _ _ _ (Ty.rel0_down _ hx) .command (Ty.relWith_dsl.1 hf)))
  | requestExternalQuery =>
    rintro ⟨⟨n, e⟩, x, f, ⟨⟩⟩ ⟨⟨n', e'⟩, x', f', ⟨⟩⟩ ⟨hne, hx, hf, -⟩
    obtain ⟨hn, he⟩ := Ty.relWith_dsl.1 hne
    obtain rfl : n = n' := hn
    exact Ty.relWith_dsl.2 (.external (.mk _ _ _ _ (Ty.rel0_down _ hx) (.query he) (Ty.relWith_dsl.1 hf)))
  | requestCommand =>
    rintro ⟨c, x, f, ⟨⟩⟩ ⟨c', x', f', ⟨⟩⟩ ⟨hc, hx, hf, -⟩
    have hc : c.1.handle = c'.1.handle := (Ty.relWith_dsl.1 hc).1
    refine Ty.relWith_dsl.2 (show RequestV.Rel R (.own (.command c.1.handle _ _ _ _ _)) (.own (.command c'.1.handle _ _ _ _ _)) from ?_)
    rw [hc]
    exact .own (.command _ _ _ (Ty.rel0_down _ hx) (Ty.relWith_dsl.1 hf))
  | requestQuery =>
    rintro ⟨c, x, f, ⟨⟩⟩ ⟨c', x', f', ⟨⟩⟩ ⟨hc, hx, hf, -⟩
    have hc : c.1.handle = c'.1.handle := (Ty.relWith_dsl.1 hc).1
    refine Ty.relWith_dsl.2 (show RequestV.Rel R (.own (.query c.1.handle _ _ _ _ _)) (.own (.query c'.1.handle _ _ _ _ _)) from ?_)
    rw [hc]
    exact .own (.query _ _ _ (Ty.rel0_down _ hx) (Ty.relWith_dsl.1 hf))
  | deadline =>
    rintro ⟨aft, thn, w, dl, ⟨⟩⟩ ⟨aft', thn', w', dl', ⟨⟩⟩ ⟨haft, hthn, -, hdl, -⟩
    refine Ty.relWith_dsl.2 fun h => ?_
    simp only [Prim.den] at h
    obtain ⟨-, haft', hthn', -, hdl', -⟩ := DeadlineV.mk.inj h
    cases haft'; cases hthn'; cases hdl'
    exact ⟨Ty.relWith_dsl.1 haft, Ty.relWith_dsl.1 hthn, Ty.relWith_dsl.1 hdl⟩
  | lateByAtMost | unbounded | external | scope | values | budgets | bounds | bound | instancesBound
    => intro _ _ _; exact Ty.relWith_dsl.2 trivial

section Access

theorem Var.get_rel : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → {ρ ρ' : Ty.dens T Γ} → Ty.relsV R Γ ρ ρ' →
    Ty.relV R t (v.get ρ) (v.get ρ')
  | _ :: _, _, .here, _, _, h => h.1
  | _ :: _, _, .there v, _, _, h => Var.get_rel v h.2

theorem Dens.append_rel : {a b : List Ty} → {x x' : Ty.dens T a} → {y y' : Ty.dens T b} → Ty.relsV R a x x' →
    Ty.relsV R b y y' → Ty.relsV R (a ++ b) (Dens.append x y) (Dens.append x' y')
  | [], _, _, _, _, _, _, h => h
  | _ :: _, _, _, _, _, _, ⟨h1, h⟩, h' => ⟨h1, Dens.append_rel h h'⟩

theorem Dens.get_rel : {ts : List Ty} → {x y : Ty.dens T ts} → Ty.relsV R ts x y → (k : Fin ts.length) →
    Ty.relV R (ts.get k) (Dens.get x k) (Dens.get y k)
  | _ :: _, _, _, h, ⟨0, _⟩ => h.1
  | _ :: _, _, _, h, ⟨k + 1, hk⟩ => Dens.get_rel h.2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem Dens.field_rel : {ts : List Ty} → {t : Ty} → {x y : Ty.dens T ts} → Ty.relsV R ts x y → (k : Nat) →
    (h : ts[k]? = some t) → Ty.relV R t (Dens.field x k h) (Dens.field y k h)
  | [], _, _, _, _, _, h => nomatch h
  | t0 :: _, t, _, _, hxy, 0, h => by
    have e : t0 = t := by simpa using h
    subst e
    exact hxy.1
  | _ :: _, _, _, _, hxy, k + 1, h => Dens.field_rel hxy.2 k (by simpa using h)

/-- Variants related by `Ty.relV`: the same variant, fields related. -/
abbrev Ty.relAltsV (R : ValRen) (vs : List (Alt Ty)) : Ty.alts T vs → Ty.alts T vs → Prop :=
  Alts.Rel2 (fun v x y => Ty.relsV R (vs.get v).tys x y)

theorem Ty.relV_ofAlts {n : TypeName} {args : List Ty} {x y : Ty.alts T (TypeDecl.altsAt T n args)}
    (h : Ty.relAltsV R _ x y) : Ty.relV R (.adt n args) (Adt.ofAlts x) (Adt.ofAlts y) :=
  Ty.relWith_adt.2 (by rw [Adt.toAlts_ofAlts, Adt.toAlts_ofAlts]; exact h)

theorem Alts.rel_cast {vs ws : List (Alt Ty)} (e : vs = ws) {x y : Ty.alts T vs} (h : Ty.relAltsV R vs x y) :
    Ty.relAltsV R ws (cast (congrArg (Ty.alts T) e) x) (cast (congrArg (Ty.alts T) e) y) := by
  subst e; exact h

theorem Alts.inj_rel : {vs : List (Alt Ty)} → (v : Fin vs.length) → {x y : Ty.dens T (vs.get v).tys} →
    Ty.relsV R (vs.get v).tys x y → Ty.relAltsV R vs (Alts.inj v x) (Alts.inj v y)
  | _ :: _, ⟨0, _⟩, _, _, h => h
  | _ :: vs, ⟨k + 1, hk⟩, _, _, h => Alts.inj_rel (vs := vs) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ h

theorem Alts.proj_rel : {vs : List (Alt Ty)} → {x y : Ty.alts T vs} → Ty.relAltsV R vs x y →
    (v : Fin vs.length) → Option.Rel (Ty.relsV R (vs.get v).tys) (Alts.proj x v) (Alts.proj y v)
  | [], x, _, _, _ => nomatch x
  | _ :: _, .inl _, .inl _, h, ⟨0, _⟩ => .some h
  | _ :: _, .inl _, .inl _, _, ⟨_ + 1, _⟩ => .none
  | _ :: _, .inr _, .inr _, _, ⟨0, _⟩ => .none
  | _ :: vs, .inr _, .inr _, h, ⟨k + 1, hk⟩ => Alts.proj_rel (vs := vs) h ⟨k, by simp at hk; omega⟩
  | _ :: _, .inl _, .inr _, h, _ | _ :: _, .inr _, .inl _, h, _ => h.elim

theorem Alts.only_rel {a : Alt Ty} {x y : Ty.alts T [a]} (h : Ty.relAltsV R [a] x y) :
    Ty.relsV R a.tys (Alts.only x) (Alts.only y) := by
  match x, y, h with
  | .inl _, .inl _, h => exact h

theorem Alts.field_rel {ft : Ty} (k : Nat) : {vs : List (Alt Ty)} → (hk : ∀ a ∈ vs, a.tys[k]? = some ft) →
    {x y : Ty.alts T vs} → Ty.relAltsV R vs x y →
    Ty.relV R ft (Dens.field (Alts.view x).2 k (hk _ (List.get_mem _ (Alts.view x).1)))
      (Dens.field (Alts.view y).2 k (hk _ (List.get_mem _ (Alts.view y).1)))
  | [], _, x, _, _ => nomatch x
  | _ :: _, _, .inl _, .inl _, h => Dens.field_rel h k _
  | _ :: vs, hk, .inr _, .inr _, h =>
    Alts.field_rel k (vs := vs) (fun fs hfs => hk fs (List.mem_cons_of_mem _ hfs)) h
  | _ :: _, _, .inl _, .inr _, h | _ :: _, _, .inr _, .inl _, h => h.elim

end Access

theorem optionRel_bind {α β γ δ : Type} {r : α → β → Prop} {s : γ → δ → Prop} {a : Option α} {b : Option β}
    {f : α → Option γ} {g : β → Option δ} (h : Option.Rel r a b) (hfg : ∀ x y, r x y → Option.Rel s (f x) (g y)) :
    Option.Rel s (a.bind f) (b.bind g) := by
  cases h with
  | none => exact .none
  | some hxy => exact hfg _ _ hxy

theorem optionRel_map {α β γ δ : Type} {r : α → β → Prop} {s : γ → δ → Prop} {a : Option α} {b : Option β}
    {f : α → γ} {g : β → δ} (h : Option.Rel r a b) (hfg : ∀ x y, r x y → s (f x) (g y)) :
    Option.Rel s (a.map f) (b.map g) := by
  cases h with
  | none => exact .none
  | some hxy => exact .some (hfg _ _ hxy)

mutual
theorem Pat.match_rel {t : Ty} {Δ : List Ty} : (p : Pat T t Δ) → {x y : t.den T} → Ty.relV R t x y →
    Option.Rel (Ty.relsV R Δ) (p.match x) (p.match y)
  | .wild, _, _, _ => .some trivial
  | .bind, _, _, h => .some ⟨h, trivial⟩
  | .int n, x, y, h => by
    have h : x = y := Ty.relWith_int.1 h
    subst h
    show Option.Rel _ (if _ then _ else _) (if _ then _ else _)
    split
    · exact .some trivial
    · exact .none
  | .str s, x, y, h => by
    have h : x = y := Ty.relWith_str.1 h
    subst h
    show Option.Rel _ (if _ then _ else _) (if _ then _ else _)
    split
    · exact .some trivial
    · exact .none
  | .bool b, x, y, h => by
    have h : x = y := Ty.relWith_bool.1 h
    subst h
    show Option.Rel _ (if _ then _ else _) (if _ then _ else _)
    split
    · exact .some trivial
    · exact .none
  | .tuple ps, _, _, h => Pats.match_rel ps (Ty.relWith_tuple.1 h)
  | .ctor v ps, x, y, h =>
    show Option.Rel _ ((Alts.proj (Adt.toAlts x) v).bind (Pats.match ps))
      ((Alts.proj (Adt.toAlts y) v).bind (Pats.match ps)) from
    optionRel_bind (Alts.proj_rel (Ty.relWith_adt.1 h) v) fun _ _ hxy => Pats.match_rel ps hxy
  | .as p, x, y, h =>
    show Option.Rel _ ((Pat.match p x).map _) ((Pat.match p y).map _) from
    optionRel_map (Pat.match_rel p h) fun _ _ hd => Dens.append_rel hd ⟨h, trivial⟩
theorem Pats.match_rel {ts : List Ty} {Δ : List Ty} : (ps : Pats T ts Δ) → {x y : Ty.dens T ts} → Ty.relsV R ts x y →
    Option.Rel (Ty.relsV R Δ) (ps.match x) (ps.match y)
  | .nil, _, _, _ => .some trivial
  | .cons p ps, _, _, ⟨h1, h⟩ =>
    optionRel_bind (Pat.match_rel p h1) fun _ _ ha => optionRel_map (Pats.match_rel ps h) fun _ _ hb => Dens.append_rel ha hb
end

theorem BinOp.eval_rel {a b c : Ty} (op : BinOp T a b c) {x x' : a.den T} {y y' : b.den T} (hx : Ty.relV R a x x')
    (hy : Ty.relV R b y y') : Ty.relV R c (op.eval x y) (op.eval x' y') := by
  cases op with
  | add | sub | mul | div | mod | concat | lt | le | gt | ge | and | or =>
    simp only [Ty.relV, Ty.relWith] at hx hy
    subst hx hy; simp only [Ty.relV, Ty.relWith]
  | eq h => rw [BinOp.eval_eq, BinOp.eval_eq]; exact Ty.relWith_bool.2 (congrArg Ty.ofBool (Ty.relV_deq h hx hy))
  | ne h => rw [BinOp.eval_ne, BinOp.eval_ne]; exact Ty.relWith_bool.2 (congrArg (fun b => Ty.ofBool (!b)) (Ty.relV_deq h hx hy))

section
variable {k : Nat} {look : {t : Ty} → T.GlobalBelow k t → t.den T}

mutual
theorem ExprAt.eval_rel (hD : ∀ {t : Ty} (g : T.GlobalBelow k t), Ty.relV R t (look g) (look g)) {Γ : List Ty}
    {t : Ty} : (e : Expr T k Γ t) → {ρ ρ' : Ty.dens T Γ} → Ty.relsV R Γ ρ ρ' →
    Ty.relV R t (e.eval look ρ) (e.eval look ρ')
  | .int _, _, _, _ => Ty.relWith_int.2 rfl
  | .str _, _, _, _ => Ty.relWith_str.2 rfl
  | .bool _, _, _, _ => Ty.relWith_bool.2 rfl
  | .var v, _, _, h => Var.get_rel v h
  | .global v, _, _, _ => hD v
  | .ctor v es _, _, _, h => Ty.relV_ofAlts (Alts.inj_rel v (ExprsAt.eval_rel hD es h))
  | .field _ j hj e _, _, _, h => Alts.field_rel j hj (Ty.relWith_adt.1 (ExprAt.eval_rel hD e h))
  | .index e j _, _, _, h => Dens.get_rel (Ty.relWith_tuple.1 (ExprAt.eval_rel hD e h)) j
  | .update hfs e p _, _, _, h =>
    Ty.relV_ofAlts (Alts.rel_cast hfs.symm (Alts.inj_rel (vs := [_]) ⟨0, by simp⟩
      (PatchAt.eval_rel hD p h (Alts.only_rel (Alts.rel_cast hfs (Ty.relWith_adt.1 (ExprAt.eval_rel hD e h)))))))
  | .call f args, _, _, h => Ty.relWith_fn.1 (ExprAt.eval_rel hD f h) _ _ (ExprsAt.eval_rel hD args h)
  | .lam body, _, _, h => Ty.relWith_fn.2 fun _ _ hxs => ExprAt.eval_rel hD body (Dens.append_rel hxs h)
  | .let_ e body, _, _, h => ExprAt.eval_rel hD body ⟨ExprAt.eval_rel hD e h, h⟩
  | .case e cs hc _, _, _, h => ClausesAt.eval_rel hD cs h (ExprAt.eval_rel hD e h) _ _
  | .list items _, _, _, h => Ty.relWith_list.2 (ItemsAt.eval_rel hD items h)
  | .tuple es _, _, _, h => Ty.relWith_tuple.2 (ExprsAt.eval_rel hD es h)
  | .bin op l r _, _, _, h => BinOp.eval_rel op (ExprAt.eval_rel hD l h) (ExprAt.eval_rel hD r h)
  | .not e, _, _, h => Ty.relV_ofBool_eq (by rw [Ty.relV_bool (ExprAt.eval_rel hD e h)])
  | .neg e, _, _, h => by
    have he : ExprAt.eval look e _ = ExprAt.eval look e _ := Ty.relWith_int.1 (ExprAt.eval_rel hD e h)
    refine Ty.relWith_int.2 (show @Neg.neg Int _ _ = @Neg.neg Int _ _ from ?_)
    rw [he]
  | .prim p args hp pl, _, _, _ => Prim.den_rel p pl args hp
  | .close s env _, _, _, h =>
    Ty.relWith_dsl.2 ⟨_, rfl, Ty.rel0_down s.hΓ (Ty.relWith_tuple.2 (ExprsAt.eval_rel hD env h))⟩
  | .closeRequest s env _ _, _, _, h => Ty.relWith_dsl.2 fun he => by
    obtain ⟨-, -, he⟩ := Closure.mk.inj (RequestFun.mk.inj he)
    have hr := Ty.rel0_down s.hΓ (Ty.relWith_tuple.2 (ExprsAt.eval_rel hD env h))
    rw [← eq_of_heq he] at hr
    exact hr
theorem ExprsAt.eval_rel (hD : ∀ {t : Ty} (g : T.GlobalBelow k t), Ty.relV R t (look g) (look g)) {Γ : List Ty}
    {ts : List Ty} : (es : Exprs T k Γ ts) → {ρ ρ' : Ty.dens T Γ} →
    Ty.relsV R Γ ρ ρ' → Ty.relsV R ts (ExprsAt.eval look es ρ) (ExprsAt.eval look es ρ')
  | .nil, _, _, _ => trivial
  | .cons e es, _, _, h => ⟨ExprAt.eval_rel hD e h, ExprsAt.eval_rel hD es h⟩
theorem ItemsAt.eval_rel (hD : ∀ {t : Ty} (g : T.GlobalBelow k t), Ty.relV R t (look g) (look g)) {Γ : List Ty}
    {t : Ty} : (items : Items T k Γ t) → {ρ ρ' : Ty.dens T Γ} →
    Ty.relsV R Γ ρ ρ' → Forall2 (Ty.relV R t) (ItemsAt.eval look items ρ) (ItemsAt.eval look items ρ')
  | .nil, _, _, _ => trivial
  | .cons e es, _, _, h => ⟨ExprAt.eval_rel hD e h, ItemsAt.eval_rel hD es h⟩
theorem PatchAt.eval_rel (hD : ∀ {t : Ty} (g : T.GlobalBelow k t), Ty.relV R t (look g) (look g)) {Γ : List Ty}
    {ts : List Ty} : (p : Patch T k Γ ts) → {ρ ρ' : Ty.dens T Γ} →
    Ty.relsV R Γ ρ ρ' → {x x' : Ty.dens T ts} → Ty.relsV R ts x x' →
    Ty.relsV R ts (PatchAt.eval look p ρ x) (PatchAt.eval look p ρ' x')
  | .nil, _, _, _, _, _, _ => trivial
  | .keep rest, _, _, h, _, _, ⟨h1, hx⟩ => ⟨h1, PatchAt.eval_rel hD rest h hx⟩
  | .set e rest, _, _, h, _, _, ⟨_, hx⟩ => ⟨ExprAt.eval_rel hD e h, PatchAt.eval_rel hD rest h hx⟩
theorem ClausesAt.eval_rel (hD : ∀ {t : Ty} (g : T.GlobalBelow k t), Ty.relV R t (look g) (look g)) {Γ : List Ty}
    {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : Clauses T k Γ t r sh ne) →
    {ρ ρ' : Ty.dens T Γ} → Ty.relsV R Γ ρ ρ' → {x y : t.den T} → Ty.relV R t x y →
    (hx : ∃ s ∈ sh, Shape.Matches t s x) → (hy : ∃ s ∈ sh, Shape.Matches t s y) →
    Ty.relV R r (ClausesAt.eval look cs ρ x hx) (ClausesAt.eval look cs ρ' y hy)
  | .nil, _, _, _, _, _, _, hx, _ => False.elim (by simp at hx)
  | .cons p body rest, _, _, h, x, y, hxy, hx, hy => by
    have hm := Pat.match_rel p hxy
    unfold ClausesAt.eval
    split
    · next δ h1 =>
      split
      · next δ' h2 =>
        rw [h1, h2] at hm
        cases hm with
        | some hd => exact ExprAt.eval_rel hD body (Dens.append_rel hd h)
      · next h2 => rw [h1, h2] at hm; cases hm
    · next h1 =>
      split
      · next δ' h2 => rw [h1, h2] at hm; cases hm
      · next h2 => exact ClausesAt.eval_rel hD rest h hxy _ _
  | .guarded p guard body rest, _, _, h, x, y, hxy, hx, hy => by
    have hm := Pat.match_rel p hxy
    unfold ClausesAt.eval
    revert hm
    generalize p.match x = mx
    generalize p.match y = my
    intro hm
    cases hm with
    | none => exact ClausesAt.eval_rel hD rest h hxy _ _
    | some hd =>
      dsimp only
      rw [Ty.relV_bool (ExprAt.eval_rel hD guard (Dens.append_rel hd h))]
      split
      · exact ExprAt.eval_rel hD body (Dens.append_rel hd h)
      · exact ClausesAt.eval_rel hD rest h hxy _ _
end

end

theorem Program.look_rel (T : Program) {k : Nat} {t : Ty} (g : T.GlobalBelow k t) : Ty.relV R t (T.look g) (T.look g) := by
  rw [Program.look]
  exact ExprAt.eval_rel (fun g' => T.look_rel g') (T.code.global g) trivial
termination_by g.2.place
decreasing_by exact g'.2.place_lt

theorem Closure.eval_rel {T : Program} {t : Ty} {Γ : List Ty} (s : T.Site Γ t) {env env' : (Ty.tuple Γ).den0 T}
    (h : Ty.rel0 R (.tuple Γ) env env') : Ty.relV R t (Closure.eval ⟨Γ, s, env⟩) (Closure.eval ⟨Γ, s, env'⟩) :=
  ExprAt.eval_rel (fun g => T.look_rel g) (T.code.site s).body
    (Ty.relWith_tuple.1 ((Ty.relV_up (.tuple Γ) s.hΓ env env').2 h))

theorem RequestFun.apply_rel {T : Program} {ps : List Ty} {r : Ty} (f : RequestFun T ps r) (h : Ty.rel0 R (.tuple f.Γ) f.env f.env)
    {xs ys : (Ty.tuple ps).den0 T} (hxy : Ty.rel0 R (.tuple ps) xs ys) : Ty.relV R r (f.apply xs) (f.apply ys) :=
  Ty.relWith_fn.1 (Closure.eval_rel f.source h) _ _
    (Ty.relWith_tuple.1 ((Ty.relV_up (.tuple ps) f.hps xs ys).2 hxy))

end Tazuna.Ir

namespace Tazuna.Ir

variable {T : Program}

variable {R : ValRen}

theorem Fun.Rel.fn {t : Ty} {f g : Fun T t} (h : Fun.Rel R f g) : Ty.rel0 R t f.fn g.fn := by
  obtain ⟨env', rfl, he⟩ := h
  exact Ty.rel0_down f.ht (Closure.eval_rel f.source he)

theorem Fun.Rel.app {ps : List Ty} {r : Ty} {f g : Fun T (.fn ps r)} (h : Fun.Rel R f g) (xs ys : (Ty.tuple ps).den0 T)
    (hxy : Ty.relsWith Dsl.base (Dsl.rel0 R) R ps xs ys) : Ty.rel0 R r (f.fn xs) (g.fn ys) :=
  Ty.relWith_fn.1 h.fn xs ys hxy

end Tazuna.Ir
