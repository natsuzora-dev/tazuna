import Tazuna.Semantics.Sites
import Tazuna.Semantics.Eval
import Tazuna.Semantics.Rename

namespace Tazuna.Ir

variable {T : TypeTable}

/-- No two sites share a global instance and an ordinal there, the id's parts that name it (its digest is its
content). The elaborator names each site by the global instance that holds it and its rank there, and `check` refuses
a program where two coincide. -/
def SitesUnique (P : List (AnySite T)) : Prop := (P.map fun a => (a.source.site.global, a.source.site.ordinal)).Nodup

instance (P : List (AnySite T)) : Decidable (SitesUnique P) := inferInstanceAs (Decidable (List.Nodup _))

theorem site_eq_named {P : List (AnySite T)} (hP : SitesUnique P) {a b : AnySite T} (ha : a ∈ P) (hb : b ∈ P)
    (hg : a.source.site.global = b.source.site.global) (ho : a.source.site.ordinal = b.source.site.ordinal) : a = b :=
  nodup_map_inj hP ha hb (by rw [hg, ho])

theorem site_eq {P : List (AnySite T)} (hP : SitesUnique P) {a b : AnySite T} (ha : a ∈ P) (hb : b ∈ P)
    (h : a.source.site = b.source.site) : a = b :=
  site_eq_named hP ha hb (by rw [h]) (by rw [h])

section
variable (P : List (AnySite T))

structure RequestFun.Reach {ps : List Ty} {r : Ty} (f : RequestFun T ps r) : Prop where
  site : f.asSite ∈ P
  used : ∀ s ∈ f.uses sitesC, s ∈ P

/-- An own request's `on_response` is a record of `P`, and its payload is comparable, so the order terms that tell two
queues apart read it whole. -/
def OwnRequestV.Reach {e : Ty} : OwnRequestV T e → Prop
  | .command _ payload _ _ onResponse | .query _ payload _ _ onResponse => onResponse.asSite ∈ P ∧ payload.comparable T = true

def RequestV.Reach {e : Ty} : RequestV T e → Prop
  | .external r => r.onResponse.asSite ∈ P ∧ (∀ f ∈ r.ensures.get?, f.asSite ∈ P) ∧ r.payload.isStructureFree T = true
  | .own o => o.Reach P

def RuleV.Reach {t : Ty} (rs : List (RuleV T t)) : Prop := ∀ x ∈ rs, x.holds.asSite ∈ P

structure CommandEntry.Reach {d e : Ty} {s : Side} (x : CommandEntry T d e s) : Prop where
  validates : RuleV.Reach P x.validates
  decide : x.decide.asSite ∈ P
  ensures : RuleV.Reach P x.ensures

structure QueryEntry.Reach {d : Ty} {s : Side} (x : QueryEntry T d s) : Prop where
  validates : RuleV.Reach P x.validates
  resolve : x.resolve.asSite ∈ P

def DeclaredV.Reach {d e c : Ty} : DeclaredV T d e c → Prop
  | .command x => x.Reach P
  | .query x => x.Reach P
  | .ownCommand x => x.Reach P
  | .ownQuery x => x.Reach P
  | .externalCommand .. | .externalQuery .. | .topic .. => True

def TimersV.Reach {k s d : Ty} (x : Option (TimersV T k s d)) : Prop := ∀ t ∈ x, t.due.asSite ∈ P

structure MachineV.Reach {d e : Ty} (m : MachineV T d e) : Prop where
  entry : m.entry.Reach P
  instances : m.instances.asSite ∈ P
  on : m.on.asSite ∈ P
  timer : TimersV.Reach P m.timers
  invariants : RuleV.Reach P m.invariants

def ReactionV.Reach {d e : Ty} (x : ReactionV T d e) : Prop := x.react.Reach P

structure DeadlineV.Reach {N : Type} {d e : Ty} (x : DeadlineV T N d e) : Prop where
  after : x.after.asSite ∈ P
  then_ : x.then_.asSite ∈ P
  at_ : x.at_.asSite ∈ P

structure ServiceOf.Reach {Sub : Ty → Type} {N : Type} (sub : ∀ {e : Ty}, Sub e → SubscriptionDecl T e) (v : ServiceOf T Sub N) :
    Prop where
  machines : ∀ m ∈ v.machines, m.Reach P
  reactions : ∀ x ∈ v.reactions, x.Reach P
  apply : v.apply.asSite ∈ P
  invariants : RuleV.Reach P v.invariants
  commands : ∀ x ∈ v.commands, x.Reach P
  queries : ∀ x ∈ v.queries, x.Reach P
  ownCommands : ∀ x ∈ v.ownCommands, x.Reach P
  ownQueries : ∀ x ∈ v.ownQueries, x.Reach P
  subscriptions : ∀ x ∈ v.subscriptions, (sub x).wrap.asSite ∈ P
  deadlines : ∀ r ∈ v.deadlines, r.Reach P

abbrev ServiceDecl.Reach (v : ServiceDecl T) : Prop := ServiceOf.Reach P (fun s => s) v

abbrev ServiceIn.Reach {O N : Type} (v : ServiceIn T O N) : Prop := ServiceOf.Reach P (·.toSubscriptionDecl) v.toServiceOf

def CollectionV.Reach {d : Ty} : CollectionV T d → Prop
  | .table _ _ f | .bag _ f | .list _ f => f.asSite ∈ P
  | .instances .. => True

theorem BoundV.ofField_reach {d : Ty} {most : Int} {place : SpecPlace} : {c : Ty} → {f : Fun T (Ty.fn [d] c)} →
    f.asSite ∈ P → ∀ b ∈ (BoundV.ofField most place c f).getRight?, b.of.Reach P := by
  intro c f hf b hb
  cases c <;> simp only [BoundV.ofField, Sum.getRight?_inl, Sum.getRight?_inr, Option.mem_def, reduceCtorEq,
    Option.some.injEq] at hb <;> subst hb <;> exact hf

def Ty.listItems {t : Ty} (xs : (Ty.list t).den T) : List (t.den T) := xs
def Ty.bagItems {t : Ty} (xs : (Ty.bag t).den T) : List (t.den T) := xs

def Ty.entries {k v : Ty} (x : (Ty.table k v).den T) : List (k.den T × v.den T) := x.1

/-- `Reach` of a value of a `tazuna` type: the records of `P` its kept functions name. Apart from `Reach`, as no
case walks a value of another type. -/
def DslReach : (k : Dsl) → (a : List Ty) → (Ty.dsl k a).den T → Prop
  | .closure, [t], f => (f : Fun T t).asSite ∈ P
  | .externalQuery, [_, _], x => x.2.asSite ∈ P
  | .rule, [_], x => (x : RuleV T _).holds.asSite ∈ P
  | .request, [_], x => RequestV.Reach P x
  | .requestClosure, [.fn _ _], f => RequestFun.Reach P f
  | .command, [_, _, _, _, _], x => CommandEntry.Reach P x.1
  | .query, [_, _, _, _], x => QueryEntry.Reach P x.1
  | .ownCommand, [_, _, _, _], x => CommandEntry.Reach P x.1
  | .ownQuery, [_, _, _], x => QueryEntry.Reach P x.1
  | .declared, [_, _, _], d => DeclaredV.Reach P d
  | .subscription, [_], x => (x : SubscriptionDecl T _).wrap.asSite ∈ P
  | .deadline, [_, _], r => DeadlineV.Reach P r
  | .bound, [_], x => ∀ c ∈ (x : SpecPlace ⊕ BoundV T Int _).getRight?, c.of.Reach P
  | .bounds, [_], x => ∀ c ∈ (x : Int × List (SpecPlace ⊕ BoundV T Int _) × SpecPlace).2.1.filterMap Sum.getRight?, c.of.Reach P
  | .scope, _, sc => ∀ x ∈ (sc : ScopeV T Int).except, x.of.Reach P
  | .model, _, m => ∀ sc ∈ (m : ModelV T Int).scopes, ∀ x ∈ sc.except, x.of.Reach P
  | .machine, [_, _], m => MachineV.Reach P m
  | .timers, [_, _, _], x => TimersV.Reach P x
  | .reaction, [_, _], x => ReactionV.Reach P x
  | .service, [_], v => ServiceDecl.Reach P v.1
  | .anyService, _, v => ServiceDecl.Reach P v
  | .spec, _, s => ∀ v ∈ (s : UnresolvedSpec T).services, ServiceIn.Reach P v
  | _, _, _ => True

/-- Every kept function the value holds, or a function returns at arguments that reach only `P`, is a record of
`P`. -/
def Reach : (t : Ty) → t.den T → Prop
  | .int, _ | .str, _ | .param _, _ | .point _, _ | .id, _ | .span, _ | .bool, _ => True
  | .list t, xs => ∀ x ∈ Ty.listItems xs, Reach t x
  | .bag t, xs => ∀ x ∈ Ty.bagItems xs, Reach t x
  | .table k v, x => ∀ e ∈ Ty.entries x, Reach k e.1 ∧ Reach v e.2
  | .tuple ts, x => Dens.All ts (fun t _ x => Reach t x) x
  | .adt _ _, x => Alts.All (fun _ y => Dens.All _ (fun t _ x => Reach t x) y) (Adt.toAlts x)
  | .fn ps r, f => ∀ xs, Dens.All ps (fun t _ x => Reach t x) xs → Reach r (f xs)
  | .dsl k a, x => DslReach P k a x
termination_by t => t.size T

/-- `Reach` value by value. -/
abbrev Reaches (ts : List Ty) (xs : Ty.dens T ts) : Prop := Dens.All ts (fun t _ x => Reach P t x) xs

/-- `Reach` of the variant's fields. -/
abbrev ReachAlts (vs : List (Alt Ty)) (x : Ty.alts T vs) : Prop := Alts.All (fun v y => Reaches P (vs.get v).tys y) x

/-! One step of `Reach` per former (it is well-founded, so it unfolds only by its equations). -/
section ReachStep
variable {P}
theorem Reach_list {t : Ty} {xs : (Ty.list t).den T} : Reach P (.list t) xs ↔ ∀ x ∈ Ty.listItems xs, Reach P t x := by
  simp only [Reach]
theorem Reach_bag {t : Ty} {xs : (Ty.bag t).den T} : Reach P (.bag t) xs ↔ ∀ x ∈ Ty.bagItems xs, Reach P t x := by
  simp only [Reach]
theorem Reach_table {k v : Ty} {x : (Ty.table k v).den T} :
    Reach P (.table k v) x ↔ ∀ e ∈ Ty.entries x, Reach P k e.1 ∧ Reach P v e.2 := by simp only [Reach]
theorem Reach_tuple {ts : List Ty} {x : (Ty.tuple ts).den T} : Reach P (.tuple ts) x ↔ Reaches P ts x := by
  simp only [Reach, Reaches]
theorem Reach_adt {i : Nat} {args : List Ty} {x : (Ty.adt i args).den T} :
    Reach P (.adt i args) x ↔ ReachAlts P _ (Adt.toAlts x) := by simp only [Reach, ReachAlts, Reaches]
theorem Reach_fn {ps : List Ty} {r : Ty} {f : (Ty.fn ps r).den T} :
    Reach P (.fn ps r) f ↔ ∀ xs, Reaches P ps xs → Reach P r (f xs) := by simp only [Reach, Reaches]
theorem Reach_dsl {k : Dsl} {a : List Ty} {x : (Ty.dsl k a).den T} : Reach P (.dsl k a) x ↔ DslReach P k a x := by
  simp only [Reach]
end ReachStep

theorem reach_isStructureFree : (t : Ty) → t.isStructureFree T = true → (x : t.den T) → Reach P t x
  | .int, _, _ | .str, _, _ | .param _, _, _ | .point _, _, _ | .id, _, _ | .span, _, _ | .bool, _, _ => by
    simp only [Reach]
  | .list t, h, xs => Reach_list.2 fun x _ => reach_isStructureFree t (by simpa using h) x
  | .bag t, h, xs => Reach_bag.2 fun x _ => reach_isStructureFree t (by simpa using h) x
  | .table k v, h, x => by
    simp only [Ty.isStructureFree_table, Bool.and_eq_true] at h
    exact Reach_table.2 fun e _ => ⟨reach_isStructureFree k h.1 e.1, reach_isStructureFree v h.2 e.2⟩
  | .tuple ts, h, x => Reach_tuple.2 (reaches_all ts (fun t m => reach_isStructureFree t
      (Ty.isStructureFrees_iff.1 (by simpa using h) t m)) x)
  | .adt i args, h, x => Reach_adt.2 (reachAlts_all _ (fun v => reaches_all _ (fun t m => reach_isStructureFree t
      ((Ty.isStructureFree_adt_iff).1 h _ (List.get_mem _ v) t m))) _)
  | .fn ps r, h, f => by
    simp only [Ty.isStructureFree_fn, Bool.and_eq_true] at h
    exact Reach_fn.2 fun xs _ => reach_isStructureFree r h.2 (f xs)
  | .dsl k a, h, x => by
    simp only [Ty.isStructureFree_dsl, beq_iff_eq] at h
    subst h
    simp [Reach_dsl, DslReach]
termination_by t => t.size T
where
  reaches_all : (ts : List Ty) → (∀ t ∈ ts, ∀ x : t.den T, Reach P t x) → (xs : Ty.dens T ts) → Reaches P ts xs
    | [], _, () => trivial
    | t :: ts, h, (x, xs) => ⟨h t List.mem_cons_self x, reaches_all ts (fun t' m => h t' (List.mem_cons_of_mem _ m)) xs⟩
  reachAlts_all : (vs : List (Alt Ty)) → (∀ v (y : Ty.dens T (vs.get v).tys), Reaches P (vs.get v).tys y) →
      (x : Ty.alts T vs) → ReachAlts P vs x
    | [], _, x => nomatch x
    | _ :: _, h, .inl x => h ⟨0, by simp⟩ x
    | _ :: vs, h, .inr y => reachAlts_all vs (fun v => h v.succ) y

theorem reaches_isStructureFree (ts : List Ty) (h : (Ty.tuple ts).isStructureFree T = true) (xs : Ty.dens T ts) :
    Reaches P ts xs :=
  Reach_tuple.1 (reach_isStructureFree P (.tuple ts) h xs)

theorem Var.reach : {Γ : List Ty} → {t : Ty} → (v : Var Γ t) → (ρ : Ty.dens T Γ) → Reaches P Γ ρ → Reach P t (v.get ρ)
  | _ :: _, _, .here, (_, _), h => h.1
  | _ :: _, _, .there v, (_, _), h => Var.reach v _ h.2

theorem Dens.reach_append : {a b : List Ty} → (xs : Ty.dens T a) → (ys : Ty.dens T b) → Reaches P a xs → Reaches P b ys →
    Reaches P (a ++ b) (Dens.append xs ys)
  | [], _, (), _, _, h => h
  | _ :: _, _, (_, xs), ys, h, h' => ⟨h.1, Dens.reach_append xs ys h.2 h'⟩

theorem Dens.reach_get : {ts : List Ty} → (xs : Ty.dens T ts) → (k : Fin ts.length) → Reaches P ts xs →
    Reach P (ts.get k) (Dens.get xs k)
  | _ :: _, (_, _), ⟨0, _⟩, h => h.1
  | _ :: _, (_, xs), ⟨k + 1, hk⟩, h => Dens.reach_get xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩ h.2

theorem Dens.reach_field : {ts : List Ty} → {t : Ty} → (xs : Ty.dens T ts) → (k : Nat) → (hk : ts[k]? = some t) →
    Reaches P ts xs → Reach P t (Dens.field xs k hk)
  | [], _, _, _, hk, _ => nomatch hk
  | u :: _, t, (x, _), 0, hk, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; exact h.1
  | _ :: _, _, (_, xs), k + 1, hk, h => Dens.reach_field xs k _ h.2

theorem Alts.reach_inj : {vs : List (Alt Ty)} → (v : Fin vs.length) → (x : Ty.dens T (vs.get v).tys) →
    Reaches P (vs.get v).tys x → ReachAlts P vs (Alts.inj v x)
  | _ :: _, ⟨0, _⟩, _, h => h
  | _ :: vs, ⟨k + 1, hk⟩, x, h => Alts.reach_inj (vs := vs) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ x h

theorem Alts.reach_view : {vs : List (Alt Ty)} → (x : Ty.alts T vs) → ReachAlts P vs x →
    Reaches P (vs.get (Alts.view x).1).tys (Alts.view x).2
  | [], e, _ => nomatch e
  | _ :: _, .inl _, h => h
  | _ :: vs, .inr y, h => Alts.reach_view (vs := vs) y h

theorem Alts.reach_proj : {vs : List (Alt Ty)} → (x : Ty.alts T vs) → (v : Fin vs.length) → {y : Ty.dens T (vs.get v).tys} →
    Alts.proj x v = some y → ReachAlts P vs x → Reaches P (vs.get v).tys y
  | _ :: _, .inl _, ⟨0, _⟩, _, hp, h => by
    simp only [Alts.proj, Option.some.injEq] at hp; subst hp; exact h
  | _ :: vs, .inr y, ⟨k + 1, hk⟩, _, hp, h => Alts.reach_proj (vs := vs) y ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hp h
  | _ :: _, .inl _, ⟨_ + 1, _⟩, _, hp, _ => by cases hp
  | _ :: _, .inr _, ⟨0, _⟩, _, hp, _ => by cases hp

theorem Alts.reach_only {a : Alt Ty} {x : Ty.alts T [a]} (h : ReachAlts P [a] x) : Reaches P a.tys (Alts.only x) := by
  match x, h with
  | .inl _, h => exact h

theorem Alts.reach_cast {vs ws : List (Alt Ty)} (e : vs = ws) {x : Ty.alts T vs} (h : ReachAlts P vs x) :
    ReachAlts P ws (cast (congrArg (Ty.alts T) e) x) := by
  subst e; exact h

theorem Reach_ofAlts {i : Nat} {args : List Ty} {x : Ty.alts T (TypeDecl.altsAt T i args)} (h : ReachAlts P _ x) :
    Reach P (.adt i args) (Adt.ofAlts x) :=
  Reach_adt.2 (by rw [Adt.toAlts_ofAlts]; exact h)

mutual
theorem Pat.reach_match {t : Ty} {Δ : List Ty} : (p : Pat T t Δ) → (x : t.den T) → {δ : Ty.dens T Δ} → p.match x = some δ →
    Reach P t x → Reaches P Δ δ
  | .wild, _, _, _, _ => trivial
  | .bind, _, _, hm, h => by cases hm; exact ⟨h, trivial⟩
  | .int _, _, _, _, _ | .str _, _, _, _, _ | .bool _, _, _, _, _ => trivial
  | .tuple ps, x, _, hm, h => Pats.reach_match ps x hm (Reach_tuple.1 h)
  | .ctor v ps, x, _, hm, h => by
    simp only [Pat.match, Option.bind_eq_some_iff] at hm
    obtain ⟨y, hy, hm⟩ := hm
    exact Pats.reach_match ps y hm (Alts.reach_proj P (Adt.toAlts x) v hy (Reach_adt.1 h))
  | .as p, x, _, hm, h => by
    simp only [Pat.match, Option.map_eq_some_iff] at hm
    obtain ⟨δ, hδ, rfl⟩ := hm
    exact Dens.reach_append P (b := [t]) δ (x, ()) (Pat.reach_match p x hδ h) ⟨h, trivial⟩
theorem Pats.reach_match {ts : List Ty} {Δ : List Ty} : (ps : Pats T ts Δ) → (xs : Ty.dens T ts) → {δ : Ty.dens T Δ} →
    Pats.match ps xs = some δ → Reaches P ts xs → Reaches P Δ δ
  | .nil, (), _, _, _ => trivial
  | .cons p ps, (x, xs), _, hm, h => by
    simp only [Pats.match, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨a, ha, b, hb, rfl⟩ := hm
    exact Dens.reach_append P a b (Pat.reach_match p x ha h.1) (Pats.reach_match ps xs hb h.2)
end

theorem reach_fn_isStructureFree {ps : List Ty} {r : Ty} (hr : r.isStructureFree T = true) (f : (Ty.fn ps r).den T) : Reach P (.fn ps r) f :=
  Reach_fn.2 fun xs _ => reach_isStructureFree P r hr (f xs)

theorem lookupBy_mem {κ ν : Type} (f : κ → κ → Bool) (k : κ) : (xs : List (κ × ν)) → {v : ν} → lookupBy f k xs = some v →
    ∃ e ∈ xs, e.2 = v
  | [], _, h => by cases h
  | (k', w) :: rest, v, h => by
    simp only [lookupBy] at h
    split at h
    · cases h; exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨e, he, rfl⟩ := lookupBy_mem f k rest h; exact ⟨e, List.mem_cons_of_mem _ he, rfl⟩

theorem pick_mem {α : Type} (wins : Int → Int → Bool) (key : α → Int) (xs : List α) {w : α}
    (h : Builtin.pick wins key xs = .ok w) : w ∈ xs := by
  unfold Builtin.pick at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · rename_i hf; cases h
      have hm : w ∈ [w] := List.mem_singleton_self w
      rw [← hf] at hm
      exact (List.mem_filter.1 hm).1
    · cases h

theorem reach_insert {k v : Ty} (key : k.den T) (val : v.den T) (t : (Ty.table k v).den T)
    (hk : Reach P k key)
    (hv : Reach P v val) (ht : ∀ e ∈ Ty.entries t, Reach P k e.1 ∧ Reach P v e.2) :
    ∀ e ∈ Ty.entries (Builtin.tableInsert (Ty.eqV T k) (Ty.eqV_eq k) key val t), Reach P k e.1 ∧ Reach P v e.2 := by
  intro e he
  simp only [Ty.entries, Builtin.tableInsert, Builtin.tableRemove, List.mem_append, List.mem_filter,
    List.mem_singleton] at he
  rcases he with ⟨he, -⟩ | rfl
  · exact ht e he
  · exact ⟨hk, hv⟩

theorem foldl_inv {α β : Type} (Q : β → Prop) (R : α → Prop) (f : β → α → β) (hf : ∀ b a, Q b → R a → Q (f b a)) :
    (xs : List α) → (b : β) → (∀ a ∈ xs, R a) → Q b → Q (xs.foldl f b)
  | [], _, _, hb => hb
  | a :: xs, b, hx, hb => foldl_inv Q R f hf xs (f b a) (fun a' h => hx a' (List.mem_cons_of_mem _ h))
      (hf b a hb (hx a List.mem_cons_self))

theorem reach_dsls {k : Dsl} {a : List Ty} {xs : (Ty.list (.dsl k a)).den T} (h : Reach P (.list (.dsl k a)) xs) :
    ∀ x ∈ Ty.listItems xs, DslReach P k a x :=
  fun x hx => Reach_dsl.1 (Reach_list.1 h x hx)

theorem Prim.reach (p : Prim) (pl : PrimAt p) (args : List Ty) (h : p.ok T args = true) : Reach P (p.ty.inst args) (p.den T pl args h) := by
  cases p
  all_goals simp only [Prim.ty, Prim.sig, List.map, Ty.inst, Ty.insts]
  all_goals first
    | exact reach_fn_isStructureFree P rfl _
    | (refine Reach_fn.2 fun _ _ => Reach_dsl.2 ?_; trivial)
    | (refine Reach_fn.2 ?_; try simp only [Reach_bag, Reach_list, Reach_table, Reach_dsl, Reach_adt])
  case bagFromList => rintro ⟨xs, ⟨⟩⟩ hx; exact Reach_bag.2 (Reach_list.1 hx.1)
  case bagInsert =>
    rintro ⟨xs, x, ⟨⟩⟩ ⟨hb, hx, -⟩
    refine Reach_bag.2 fun y hy => ?_
    cases hy with
    | head => exact hx
    | tail _ hy => exact Reach_bag.1 hb y hy
  case bagFilter =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, -, -⟩
    exact Reach_bag.2 fun y hy => Reach_bag.1 hb y (List.mem_filter.1 hy).1
  case bagMap =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, hf, -⟩
    refine Reach_bag.2 fun y hy => ?_
    change y ∈ List.map (fun x => f (x, ())) xs at hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact Reach_fn.1 hf (x, ()) ⟨Reach_bag.1 hb x hx, trivial⟩
  case bagMinBy | bagMaxBy =>
    rintro ⟨xs, f, ⟨⟩⟩ ⟨hb, -, -⟩
    refine Reach_adt.2 ?_
    change ReachAlts P _ (Adt.toAlts (Ty.ofPick (Builtin.pick _ (fun x => f (x, ())) xs)))
    cases hp : Builtin.pick _ (fun x => f (x, ())) xs with
    | ok w => exact ⟨Reach_bag.1 hb w (pick_mem _ _ _ hp), trivial⟩
    | error b => cases b <;> exact ⟨reach_isStructureFree P _ (by simp [Ty.inst, Ty.pickError, Alt.tys]) _, trivial⟩
  case tableNew => intro _ _; exact Reach_table.2 fun e he => by cases he
  case tableFromList =>
    rintro ⟨pairs, ⟨⟩⟩ ⟨hp, -⟩
    refine Reach_table.2 ?_
    dsimp only [Prim.den]
    refine foldl_inv (fun t => ∀ e ∈ Ty.entries t, Reach P _ e.1 ∧ Reach P _ e.2) (Reaches P [_, _]) _ ?_ pairs _
      (fun a ha => Reach_tuple.1 (Reach_list.1 hp a ha)) (fun e he => by cases he)
    rintro t ⟨k, v, ⟨⟩⟩ ht hkv
    exact reach_insert P k v t hkv.1 hkv.2.1 ht
  case tableInsert =>
    rintro ⟨t, k, v, ⟨⟩⟩ ⟨ht, hk, hv, -⟩
    exact Reach_table.2 (reach_insert P k v t hk hv (Reach_table.1 ht))
  case tableRemove =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩
    exact Reach_table.2 fun e he => Reach_table.1 ht e (List.mem_filter.1 he).1
  case tableGet =>
    rintro ⟨t, k, ⟨⟩⟩ ⟨ht, -, -⟩
    refine Reach_adt.2 ?_
    simp only [Prim.den, Ty.eqV_eq]
    change ReachAlts P _ (Adt.toAlts (match lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
      | .some v => Ty.ok (e := Ty.nil) v | .none => Ty.error (e := Ty.nil) (.inl ())))
    cases hl : lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
    | some v =>
      obtain ⟨e, he, rfl⟩ := lookupBy_mem _ _ _ hl
      exact ⟨(Reach_table.1 ht e he).2, trivial⟩
    | none => exact ⟨reach_isStructureFree P _ (by simp [Ty.inst, Ty.nil, Alt.tys]) _, trivial⟩
  case tableKeys =>
    rintro ⟨t, ⟨⟩⟩ ⟨ht, -⟩
    refine Reach_bag.2 fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact (Reach_table.1 ht e he).1
  case tableValues =>
    rintro ⟨t, ⟨⟩⟩ ⟨ht, -⟩
    refine Reach_bag.2 fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
    exact (Reach_table.1 ht e he).2
  case tableFilter =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨ht, -, -⟩
    exact Reach_table.2 fun e he => Reach_table.1 ht e (List.mem_filter.1 he).1
  case tableMap =>
    rintro ⟨t, f, ⟨⟩⟩ ⟨ht, hf, -⟩
    refine Reach_table.2 fun e he => ?_
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    have h1 := Reach_table.1 ht e' he'
    exact ⟨h1.1, Reach_fn.1 hf (e'.1, e'.2, ()) ⟨h1.1, h1.2, trivial⟩⟩
  case require =>
    rintro ⟨b, rej, next, ⟨⟩⟩ ⟨-, hr, hn, -⟩
    dsimp only [Prim.den]
    have key : ∀ c : Bool, Reach P (Ty.inst args ((Ty.param 0).result (Ty.param 1)))
        (if c = true then next () else Ty.error rej) := fun c => by
      cases c
      · exact Reach_adt.2 ⟨hr, trivial⟩
      · exact Reach_fn.1 hn () trivial
    exact key _
  case tableLookup =>
    rintro ⟨t, k, rej, next, ⟨⟩⟩ ⟨ht, -, hr, hn, -⟩
    simp only [Prim.den, Ty.eqV_eq]
    change Reach P _ (match lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with | .some v => next (v, ()) | .none => Ty.error rej)
    cases hl : lookupBy (Ty.deq T ((Ty.param 0).inst args)) k t.1 with
    | some v =>
      obtain ⟨e, he, rfl⟩ := lookupBy_mem _ _ _ hl
      exact Reach_fn.1 hn (e.2, ()) ⟨(Reach_table.1 ht e he).2, trivial⟩
    | none => exact Reach_adt.2 ⟨hr, trivial⟩
  case machine =>
    rintro ⟨inst, init, on, tm, req, inv, ⟨⟩⟩ ⟨hi, -, ho, ht, he, hv, -⟩
    exact Reach_dsl.2 ⟨Reach_dsl.1 he, Reach_dsl.1 hi, Reach_dsl.1 ho, Reach_dsl.1 ht, reach_dsls P hv⟩
  case timers =>
    rintro ⟨f, fir, ⟨⟩⟩ ⟨hf, -, -⟩
    refine Reach_dsl.2 fun t ht => ?_
    obtain rfl := Option.some.inj ht
    exact Reach_dsl.1 hf
  case noTimers => intro _ _; exact Reach_dsl.2 fun t ht => by cases ht
  case anyService => rintro ⟨v, ⟨⟩⟩ ⟨hv, -⟩; have h' := Reach_dsl.1 hv; exact Reach_dsl.2 h'
  case reaction => rintro ⟨react, ⟨⟩⟩ ⟨hr, -⟩; have h' := Reach_dsl.1 hr; exact Reach_dsl.2 h'
  case deadline =>
    rintro ⟨after, then_, within, at_, ⟨⟩⟩ ⟨ha, ht, -, hd, -⟩
    exact Reach_dsl.2 ⟨Reach_dsl.1 ha, Reach_dsl.1 ht, Reach_dsl.1 hd⟩
  case bound =>
    rintro ⟨f, maxItems, ⟨⟩⟩ ⟨hf, -⟩
    exact Reach_dsl.2 (BoundV.ofField_reach P (Reach_dsl.1 hf))
  case instancesBound =>
    rintro ⟨m, maxItems, ⟨⟩⟩ -
    refine Reach_dsl.2 fun c hc => ?_
    cases hc
    trivial
  case scope =>
    rintro ⟨v, b, ex, search, ⟨⟩⟩ ⟨-, hc, -⟩
    have h' := Reach_dsl.1 hc; exact Reach_dsl.2 h'
  case bounds =>
    rintro ⟨maxItems, except, ⟨⟩⟩ ⟨-, hc, -⟩
    refine Reach_dsl.2 fun c hm => ?_
    obtain ⟨x, hx, hxc⟩ := List.mem_filterMap.1 hm
    exact Reach_dsl.1 (Reach_list.1 hc x hx) c hxc
  case model =>
    rintro ⟨resourceLimit, tryLimit, budgets, scopes, ⟨⟩⟩ ⟨-, -, -, hc, -⟩
    exact Reach_dsl.2 fun sc hsc => Reach_dsl.1 (Reach_list.1 hc sc hsc)
  case rule =>
    rintro ⟨name, holds, ⟨⟩⟩ ⟨-, hh, -⟩
    have h' := Reach_dsl.1 hh; exact Reach_dsl.2 h'
  case command =>
    rintro ⟨callers, validates, decide, ensures, ⟨⟩⟩ ⟨-, ha, hd, he, -⟩
    exact Reach_dsl.2 ⟨reach_dsls P ha, Reach_dsl.1 hd, reach_dsls P he⟩
  case query =>
    rintro ⟨callers, validates, resolve, ⟨⟩⟩ ⟨-, ha, hr, -⟩
    exact Reach_dsl.2 ⟨reach_dsls P ha, Reach_dsl.1 hr⟩
  case ownCommand =>
    rintro ⟨validates, decide, ensures, ⟨⟩⟩ ⟨ha, hd, he, -⟩
    exact Reach_dsl.2 ⟨reach_dsls P ha, Reach_dsl.1 hd, reach_dsls P he⟩
  case ownQuery =>
    rintro ⟨validates, resolve, ⟨⟩⟩ ⟨ha, hr, -⟩
    exact Reach_dsl.2 ⟨reach_dsls P ha, Reach_dsl.1 hr⟩
  case declareCommand | declareQuery | declareOwnCommand | declareOwnQuery =>
    rintro ⟨x, ⟨⟩⟩ ⟨hx, -⟩
    have h' := Reach_dsl.1 hx; exact Reach_dsl.2 h'
  case subscribe =>
    rintro ⟨name, wrap, ⟨⟩⟩ ⟨-, hw, -⟩
    have h' := Reach_dsl.1 hw; exact Reach_dsl.2 h'
  case service =>
    rintro ⟨name, initial, apply, decl, subs, ms, xs, inv, deadline, bnds, scs, ⟨⟩⟩ ⟨-, -, ha, hd, hs, hm, hx, hi, hr, hb, -⟩
    refine Reach_dsl.2 ⟨fun m hm' => Reach_dsl.1 (Reach_list.1 hm m hm'), fun x hx' => Reach_dsl.1 (Reach_list.1 hx x hx'),
      Reach_dsl.1 ha, reach_dsls P hi, fun x hx' => ?_, fun x hx' => ?_, fun x hx' => ?_, fun x hx' => ?_,
      fun x hx' => Reach_dsl.1 (Reach_list.1 hs x hx'), fun x hx' => Reach_dsl.1 (Reach_list.1 hr x hx')⟩
    · obtain ⟨d, hdm, hdx⟩ := List.mem_filterMap.1 hx'
      have hdr := Reach_dsl.1 (Reach_list.1 hd d hdm)
      cases d <;> simp only [DeclaredV.command?, Option.some.injEq, reduceCtorEq] at hdx
      subst hdx; exact hdr
    · obtain ⟨d, hdm, hdx⟩ := List.mem_filterMap.1 hx'
      have hdr := Reach_dsl.1 (Reach_list.1 hd d hdm)
      cases d <;> simp only [DeclaredV.query?, Option.some.injEq, reduceCtorEq] at hdx
      subst hdx; exact hdr
    · obtain ⟨d, hdm, hdx⟩ := List.mem_filterMap.1 hx'
      have hdr := Reach_dsl.1 (Reach_list.1 hd d hdm)
      cases d <;> simp only [DeclaredV.ownCommand?, Option.some.injEq, reduceCtorEq] at hdx
      subst hdx; exact hdr
    · obtain ⟨d, hdm, hdx⟩ := List.mem_filterMap.1 hx'
      have hdr := Reach_dsl.1 (Reach_list.1 hd d hdm)
      cases d <;> simp only [DeclaredV.ownQuery?, Option.some.injEq, reduceCtorEq] at hdx
      subst hdx; exact hdr
  case spec =>
    rintro ⟨services, externals, ⟨⟩⟩ ⟨hs, -, -⟩
    refine Reach_dsl.2 fun v hv => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    have h : ServiceDecl.Reach P w := Reach_dsl.1 (Reach_list.1 hs w hw)
    refine ⟨h.machines, h.reactions, h.apply, h.invariants, h.commands, h.queries, h.ownCommands, h.ownQueries,
      fun x hx => ?_, h.deadlines⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact h.subscriptions y hy
  case externalQuery =>
    rintro ⟨ens, ⟨⟩⟩ ⟨he, -⟩
    have h' := Reach_dsl.1 he; exact Reach_dsl.2 h'
  case requestExternalCommand =>
    rintro ⟨name, payload, oa, ⟨⟩⟩ ⟨-, -, ho, -⟩
    exact Reach_dsl.2 ⟨Reach_dsl.1 ho, (fun f hf => by cases hf),
      (Ty.isStructureFree_inst (Prim.structureFreeOf h rfl) (.param 1)).trans rfl⟩
  case requestExternalQuery =>
    rintro ⟨⟨name, ens⟩, payload, oa, ⟨⟩⟩ ⟨he, -, ho, -⟩
    exact Reach_dsl.2 ⟨Reach_dsl.1 ho, (fun f hf => by cases hf; exact Reach_dsl.1 he),
      (Ty.isStructureFree_inst (Prim.structureFreeOf h rfl) (.param 1)).trans rfl⟩
  case requestCommand =>
    rintro ⟨c, payload, oa, ⟨⟩⟩ ⟨-, -, ho, -⟩
    exact Reach_dsl.2 ⟨Reach_dsl.1 ho, Prim.comparableOf h rfl⟩
  case requestQuery =>
    rintro ⟨c, payload, oa, ⟨⟩⟩ ⟨-, -, ho, -⟩
    exact Reach_dsl.2 ⟨Reach_dsl.1 ho, Prim.comparableOf h rfl⟩

omit P in
theorem sub_l {α : Type} {a b : List α} {Q : α → Prop} (h : ∀ x ∈ a ++ b, Q x) : ∀ x ∈ a, Q x :=
  fun x hx => h x (List.mem_append_left _ hx)
omit P in
theorem sub_r {α : Type} {a b : List α} {Q : α → Prop} (h : ∀ x ∈ a ++ b, Q x) : ∀ x ∈ b, Q x :=
  fun x hx => h x (List.mem_append_right _ hx)

omit P in
theorem BinOp.result_isStructureFree {a b c : Ty} : BinOp T a b c → c.isStructureFree T = true
  | .add | .sub | .mul | .div | .mod | .lt | .le | .gt | .ge | .and | .or | .concat | .eq _ | .ne _ => rfl

section
variable {G : List Ty} (D : Defs T G) (look : {t : Ty} → Var G t → t.den T)
  (hg : ∀ {t : Ty} (v : Var G t), (∀ s ∈ D.usesAt sitesC v, s ∈ P) → Reach P t (look v))
include hg

set_option linter.unusedSectionVars false

abbrev GlobalsIn (gs : List (AnyVar G)) : Prop := ∀ x ∈ gs, ∀ s ∈ D.usesAt sitesC x.2, s ∈ P

mutual
theorem ExprAt.reach {Γ : List Ty} {t : Ty} : (e : Expr T G Γ t) → (∀ s ∈ e.sites D, s ∈ P) → GlobalsIn P D e.globals →
    (ρ : Ty.dens T Γ) → Reaches P Γ ρ → Reach P t (e.eval D look ρ)
  | .int _, _, _, _, _ | .str _, _, _, _, _ | .bool _, _, _, _, _ => by simp only [Reach]
  | .var v, _, _, ρ, hρ => Var.reach P v ρ hρ
  | .global v, _, hu, _, _ => hg v (hu ⟨_, v⟩ (by simp [ExprAt.globals]))
  | .ctor v es _, hs, hu, ρ, hρ => Reach_ofAlts P (Alts.reach_inj P v _ (ExprsAt.reach es hs hu ρ hρ))
  | .field _ k hk e _, hs, hu, ρ, hρ => by
    have he := Alts.reach_view P _ (Reach_adt.1 (ExprAt.reach e hs hu ρ hρ))
    simp only [ExprAt.eval]
    exact Dens.reach_field P _ k _ he
  | .index e k _, hs, hu, ρ, hρ => Dens.reach_get P _ k (Reach_tuple.1 (ExprAt.reach e hs hu ρ hρ))
  | .update hfs e p _, hs, hu, ρ, hρ =>
    Reach_ofAlts P (Alts.reach_cast P hfs.symm (Alts.reach_inj P ⟨0, by simp⟩ _ (PatchAt.reach p (sub_r hs) (sub_r hu) ρ hρ _
      (Alts.reach_only P (Alts.reach_cast P hfs (Reach_adt.1 (ExprAt.reach e (sub_l hs) (sub_l hu) ρ hρ)))))))
  | .call f args, hs, hu, ρ, hρ =>
    Reach_fn.1 (ExprAt.reach f (sub_l hs) (sub_l hu) ρ hρ) _ (ExprsAt.reach args (sub_r hs) (sub_r hu) ρ hρ)
  | .lam body, hs, hu, ρ, hρ => Reach_fn.2 fun xs hxs => ExprAt.reach body hs hu _ (Dens.reach_append P xs ρ hxs hρ)
  | .let_ e body, hs, hu, ρ, hρ =>
    ExprAt.reach body (sub_r hs) (sub_r hu) _ ⟨ExprAt.reach e (sub_l hs) (sub_l hu) ρ hρ, hρ⟩
  | .case e cs hc _, hs, hu, ρ, hρ =>
    ClausesAt.reach cs (sub_r hs) (sub_r hu) ρ hρ _ (ExprAt.reach e (sub_l hs) (sub_l hu) ρ hρ) _
  | .list items _, hs, hu, ρ, hρ => Reach_list.2 (ItemsAt.reach items hs hu ρ hρ)
  | .tuple es _, hs, hu, ρ, hρ => Reach_tuple.2 (ExprsAt.reach es hs hu ρ hρ)
  | .bin op _ _ _, _, _, _, _ => reach_isStructureFree P _ op.result_isStructureFree _
  | .not _, _, _, _, _ => reach_isStructureFree P _ rfl _
  | .neg _, _, _, _, _ => by simp only [Reach]
  | .prim p args h pl, _, _, _, _ => Prim.reach P p pl args h
  | .close site env hΓ hF ht body, hs, _, _, _ => Reach_dsl.2 (hs _ List.mem_cons_self)
  | .closeRequest _ _ _ _ _ _ body, hs, hu, _, _ => Reach_dsl.2
    ⟨hs _ List.mem_cons_self, fun s h => by
      simp only [Closure.uses, ExprAt.uses, ExprAt.usesWith, List.mem_append, List.mem_flatMap] at h
      rcases h with h | ⟨i, hi, h⟩
      · exact hs s (List.mem_cons_of_mem _ (List.mem_append_right _ h))
      · exact sub_r hu i hi s h⟩
theorem ExprsAt.reach {Γ ts : List Ty} : (es : Exprs T G Γ ts) → (∀ s ∈ ExprsAt.sites D es, s ∈ P) →
    GlobalsIn P D (ExprsAt.globals es) → (ρ : Ty.dens T Γ) → Reaches P Γ ρ →
    Reaches P ts (ExprsAt.eval D look es ρ)
  | .nil, _, _, _, _ => trivial
  | .cons e es, hs, hu, ρ, hρ =>
    ⟨ExprAt.reach e (sub_l hs) (sub_l hu) ρ hρ, ExprsAt.reach es (sub_r hs) (sub_r hu) ρ hρ⟩
theorem ItemsAt.reach {Γ : List Ty} {t : Ty} : (items : Items T G Γ t) → (∀ s ∈ ItemsAt.sites D items, s ∈ P) →
    GlobalsIn P D (ItemsAt.globals items) → (ρ : Ty.dens T Γ) →
    Reaches P Γ ρ → ∀ x ∈ ItemsAt.eval D look items ρ, Reach P t x
  | .nil, _, _, _, _, _, hx => by cases hx
  | .cons e es, hs, hu, ρ, hρ, x, hx => by
    cases hx with
    | head => exact ExprAt.reach e (sub_l hs) (sub_l hu) ρ hρ
    | tail _ hx => exact ItemsAt.reach es (sub_r hs) (sub_r hu) ρ hρ x hx
theorem PatchAt.reach {Γ ts : List Ty} : (p : Patch T G Γ ts) → (∀ s ∈ PatchAt.sites D p, s ∈ P) →
    GlobalsIn P D (PatchAt.globals p) → (ρ : Ty.dens T Γ) → Reaches P Γ ρ →
    (xs : Ty.dens T ts) → Reaches P ts xs → Reaches P ts (PatchAt.eval D look p ρ xs)
  | .nil, _, _, _, _, (), _ => trivial
  | .keep rest, hs, hu, ρ, hρ, (_, xs), hx => ⟨hx.1, PatchAt.reach rest hs hu ρ hρ xs hx.2⟩
  | .set e rest, hs, hu, ρ, hρ, (_, xs), hx =>
    ⟨ExprAt.reach e (sub_l hs) (sub_l hu) ρ hρ, PatchAt.reach rest (sub_r hs) (sub_r hu) ρ hρ xs hx.2⟩
theorem ClausesAt.reach {Γ : List Ty} {t r : Ty} {sh : List Shape} {ne : Bool} : (cs : Clauses T G Γ t r sh ne) →
    (∀ s ∈ ClausesAt.sites D cs, s ∈ P) → GlobalsIn P D (ClausesAt.globals cs) →
    (ρ : Ty.dens T Γ) →
    Reaches P Γ ρ → (x : t.den T) → Reach P t x →
    (h : ∃ s ∈ sh, Shape.Matches t s x) → Reach P r (ClausesAt.eval D look cs ρ x h)
  | .nil, _, _, _, _, _, _, h => False.elim (by simp at h)
  | .cons p body rest, hs, hu, ρ, hρ, x, hx, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      exact ExprAt.reach body (sub_l hs) (sub_l hu) _ (Dens.reach_append P δ ρ (Pat.reach_match P p x hm hx) hρ)
    · exact ClausesAt.reach rest (sub_r hs) (sub_r hu) ρ hρ x hx _
  | .guarded p guard body rest, hs, hu, ρ, hρ, x, hx, h => by
    simp only [ClausesAt.eval]
    split
    · rename_i δ hm
      split
      · exact ExprAt.reach body (sub_r (sub_l hs)) (sub_r (sub_l hu)) _
          (Dens.reach_append P δ ρ (Pat.reach_match P p x hm hx) hρ)
      · exact ClausesAt.reach rest (sub_r hs) (sub_r hu) ρ hρ x hx h
    · exact ClausesAt.reach rest (sub_r hs) (sub_r hu) ρ hρ x hx h
end

end

theorem Defs.reach : {G : List Ty} → (D : Defs T G) → {t : Ty} → (v : Var G t) →
    (∀ s ∈ D.usesAt sitesC v, s ∈ P) → Reach P t (D.get v)
  | _ :: _, .snoc defs _ body, _, .here, hu => by
    simp only [Defs.usesAt, Defs.uses, Var.entry_here, ExprAt.usesWith, sitesC] at hu
    exact ExprAt.reach P defs defs.get (fun v h => Defs.reach defs v h) body (sub_l hu)
      (fun i hi s h => sub_r hu s (List.mem_flatMap.2 ⟨i, hi, h⟩)) () trivial
  | _ :: _, .snoc defs _ _, _, .there v, hu => by
    simp only [Defs.usesAt, Defs.uses, Var.entry_there] at hu
    exact Defs.reach defs v hu

theorem Program.reach {t : Ty} (p : Program T t) : Reach p.defs.sites t p.eval :=
  Defs.reach _ p.defs p.root fun s h => Defs.uses_sub sitesC p.defs _ s h

theorem RequestFun.reach_apply {ps : List Ty} {r : Ty} (f : RequestFun T ps r) (hu : ∀ s ∈ f.uses sitesC, s ∈ P)
    (xs : (Ty.tuple ps).den0 T) : Tazuna.Ir.Reach P r (f.apply xs) := by
  simp only [Closure.uses, ExprAt.uses, ExprAt.usesWith, sitesC] at hu
  exact Reach_fn.1 (ExprAt.reach P f.source.defs f.source.defs.get (fun v h => Defs.reach P f.source.defs v h)
    f.source.body (sub_l hu) (fun i hi s h => sub_r hu s (List.mem_flatMap.2 ⟨i, hi, h⟩)) _
    (reaches_isStructureFree P f.Γ f.source.hΓ _)) _ (reaches_isStructureFree P ps f.hps _)

theorem MachineV.reach_entryAt {d e : Ty} (m : MachineV T d e) (hm : ∀ s ∈ m.entry.uses sitesC, s ∈ P) (key : m.key.den0 T)
    (st : m.state.den0 T) (data : d.den0 T) (now : Int) : ∀ req ∈ m.entryAt key st data now, req.Reach P :=
  fun req hr => Reach_dsl.1 (Reach_list.1 (RequestFun.reach_apply P m.entry hm (.inl (data, key, st, now, ()), ())) req hr)

theorem ReactionV.reach_requestsAt {d e : Ty} (x : ReactionV T d e) (hx : ∀ s ∈ x.react.uses sitesC, s ∈ P) (ev : e.den0 T) (data : d.den0 T)
    (now : Int) : ∀ req ∈ x.requestsAt ev data now, req.Reach P :=
  fun req hr => Reach_dsl.1 (Reach_list.1 (RequestFun.reach_apply P x.react hx ((.inl (data, now, ()), ev, ()))) req hr)

end

theorem Fun.eq_siteFn {P : List (AnySite T)} (hP : SitesUnique P) {Γ : List Ty} {t : Ty} (f : Fun T t) (s : StructureFreeSite T Γ t)
    (hf : f.asSite ∈ P) (hs : s.any ∈ P) (h : f.source.site = s.site) : ∃ e : f.Γ = Γ, f = s.fn (e ▸ f.env) := by
  have he := site_eq hP hf hs h
  obtain ⟨⟨Γf, source, env⟩, ht⟩ := f
  simp only [Closure.asSite, AnySite.mk.injEq, true_and] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq] at he
  subst he
  exact ⟨rfl, rfl⟩

theorem allShapes_inSites {O N : Type} {v : ServiceIn T O N} {P : List (AnySite T)} (hv : v.Reach P)
    {sh : PendingShape T v.event} (h : sh ∈ allShapes v) : sh.InSites P := by
  obtain ⟨⟨ks, snd, S⟩, hS, -, hin, -⟩ := shapes_from h
  have hSP : ∀ s ∈ S, s ∈ P := by
    simp only [requesterShapes, List.mem_append, List.mem_map] at hS
    rcases hS with ⟨m, hm, he⟩ | ⟨x, hx, he⟩ <;> cases he
    · exact (hv.machines m hm).entry.used
    · exact (hv.reactions x hx).used
  exact ⟨hSP _ hin.1, fun s hs => hSP _ (hin.2 s hs)⟩

theorem shape_eq {P : List (AnySite T)} (hP : SitesUnique P) {e : Ty} {a b : PendingShape T e} (ha : a.InSites P)
    (hb : b.InSites P) (h : a.key = b.key) : a = b := by
  obtain ⟨⟨x, n, i, o, j, ens, aΓ, ans, hf⟩, ks, rq, hks⟩ := a
  obtain ⟨⟨x', n', i', o', j', ens', aΓ', ans', hf'⟩, ks', rq', hks'⟩ := b
  simp only [PendingShape.key, ShapeKey.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨hr, rfl, rfl, rfl, rfl, rfl, he, hs, rfl⟩ := h
  have hrq : ks = ks' ∧ HEq rq rq' := by
    cases rq <;> cases rq' <;> simp only [RequesterShape.key, Prod.mk.injEq, Option.some.injEq, reduceCtorEq,
      and_false] at hr <;> obtain ⟨rfl, hr⟩ := hr <;> (try subst hr) <;> exact ⟨rfl, HEq.rfl⟩
  obtain ⟨rfl, hrq⟩ := hrq
  cases eq_of_heq hrq
  have hsite : ∀ {Γ : List Ty} {t : Ty} {s s' : StructureFreeSite T Γ t}, s.any ∈ P → s'.any ∈ P → s.site = s'.site → s = s' := by
    intro Γ t s s' h1 h2 h3
    have := site_eq hP h1 h2 h3
    simp only [AnySite.mk.injEq, heq_eq_eq, true_and] at this
    cases s; cases s'; cases this; rfl
  cases hsite ha.1 hb.1 hs
  cases ens with
  | command => cases ens'; rfl
  | query s =>
    cases ens' with
    | query s' =>
      obtain ⟨Γ, s⟩ := s
      obtain ⟨Γ', s'⟩ := s'
      simp only [Ensures.get?, Option.map_some, Option.some.injEq, Prod.mk.injEq] at he
      obtain ⟨hs, rfl⟩ := he
      cases hsite (s := s) (s' := s') (ha.2 ⟨Γ, s⟩ rfl) (hb.2 ⟨Γ, s'⟩ rfl) hs
      rfl

theorem mem_shapes {O N : Type} {v : ServiceIn T O N} {P : List (AnySite T)} (hP : SitesUnique P) (hv : v.Reach P) {sh : PendingShape T v.event}
    (h : sh ∈ allShapes v) : sh ∈ shapes v := by
  obtain ⟨y, hy, hk⟩ := exists_mem_dedupBy (eq := fun a b : PendingShape T v.event => decide (a.key = b.key))
    (fun _ => decide_eq_true rfl) (fun _ _ e => decide_eq_true (of_decide_eq_true e).symm) h
  rw [shape_eq hP (allShapes_inSites hv h) (allShapes_inSites hv (allShapes_of_mem hy)) (of_decide_eq_true hk)]
  exact hy

end Tazuna.Ir
