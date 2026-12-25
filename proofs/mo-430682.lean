import OMAStatements.S_mo_430682

namespace OMA.P_mo_430682

open OMA.S_mo_430682 Set

/-- M is transitive and closed under pairs. -/
structure Tr (M : Set ZFSet.{0}) : Prop where
  trans : ∀ x ∈ M, ∀ y ∈ x, y ∈ M
  pair : ∀ x ∈ M, ∀ y ∈ M, ({x, y} : ZFSet.{0}) ∈ M

abbrev Or : Type 1 := Ordinal.{0}

/-! ### Definability over a transitive model -/

section Def
variable {M : Set ZFSet.{0}}

/-- P is defined over M by a formula. -/
def D (M : Set ZFSet.{0}) (P : (ℕ → ZFSet.{0}) → Prop) : Prop :=
  ∃ p : Fm, ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ M) → (Sat M p v ↔ P v)

lemma cons_mem {x : ZFSet.{0}} {v : ℕ → ZFSet.{0}} (hx : x ∈ M) (hv : ∀ n, v n ∈ M) : ∀ n, cons x v n ∈ M
  | 0 => hx
  | n + 1 => hv n

lemma D.congr {P Q : (ℕ → ZFSet.{0}) → Prop} (h : D M P) (h' : ∀ v, (∀ n, v n ∈ M) → (P v ↔ Q v)) : D M Q := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun v hv => (hp v hv).trans (h' v hv)⟩

lemma D.mem (i j : ℕ) : D M fun v => v i ∈ v j := ⟨.mem i j, fun _ _ => Iff.rfl⟩
lemma D.eq (i j : ℕ) : D M fun v => v i = v j := ⟨.eq i j, fun _ _ => Iff.rfl⟩

lemma D.neg {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) : D M fun v => ¬ P v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.neg p, fun v hv => not_congr (hp v hv)⟩

lemma D.and {P Q : (ℕ → ZFSet.{0}) → Prop} (h : D M P) (h' : D M Q) : D M fun v => P v ∧ Q v := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨.and p q, fun v hv => and_congr (hp v hv) (hq v hv)⟩

lemma D.all {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) : D M fun v => ∀ x ∈ M, P (cons x v) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.all p, fun v hv => forall₂_congr fun x hx => hp _ (cons_mem hx hv)⟩

lemma D.imp {P Q : (ℕ → ZFSet.{0}) → Prop} (h : D M P) (h' : D M Q) : D M fun v => P v → Q v :=
  (h.and h'.neg).neg.congr fun v _ => by tauto

lemma D.or {P Q : (ℕ → ZFSet.{0}) → Prop} (h : D M P) (h' : D M Q) : D M fun v => P v ∨ Q v :=
  (h.neg.and h'.neg).neg.congr fun v _ => by tauto

lemma D.iff {P Q : (ℕ → ZFSet.{0}) → Prop} (h : D M P) (h' : D M Q) : D M fun v => (P v ↔ Q v) :=
  ((h.imp h').and (h'.imp h)).congr fun v _ => by tauto

lemma D.ex {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) : D M fun v => ∃ x ∈ M, P (cons x v) :=
  h.neg.all.neg.congr fun v _ => by push Not; rfl

/-- Renaming of variables. -/
def lift (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => s n + 1

def ren : Fm → (ℕ → ℕ) → Fm
  | .mem i j, s => .mem (s i) (s j)
  | .eq i j, s => .eq (s i) (s j)
  | .neg p, s => .neg (ren p s)
  | .and p q, s => .and (ren p s) (ren q s)
  | .all p, s => .all (ren p (lift s))

lemma sat_ren (p : Fm) : ∀ (s : ℕ → ℕ) (v : ℕ → ZFSet.{0}), Sat M (ren p s) v ↔ Sat M p fun n => v (s n) := by
  induction p with
  | mem i j => intro s v; rfl
  | eq i j => intro s v; rfl
  | neg p ih => intro s v; exact not_congr (ih s v)
  | and p q h1 h2 => intro s v; exact and_congr (h1 s v) (h2 s v)
  | all p ih =>
    intro s v
    refine forall₂_congr fun x _ => ?_
    rw [ih]
    have : (fun n => cons x v (lift s n)) = cons x fun n => v (s n) := by
      funext n; cases n <;> rfl
    rw [this]

lemma D.ren {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) (s : ℕ → ℕ) : D M fun v => P fun n => v (s n) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨OMA.P_mo_430682.ren p s, fun v hv => (sat_ren p s v).trans (hp _ fun n => hv _)⟩

variable (hM : Tr M)
include hM

lemma sing_mem {x : ZFSet.{0}} (hx : x ∈ M) : ({x} : ZFSet.{0}) ∈ M := by
  have := hM.pair x hx x hx
  rwa [show ({x, x} : ZFSet.{0}) = {x} by ext z; simp] at this

lemma pair_mem {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) : ZFSet.pair x y ∈ M :=
  hM.pair _ (sing_mem hM hx) _ (hM.pair _ hx _ hy)

lemma of_pair_mem {x y : ZFSet.{0}} (h : ZFSet.pair x y ∈ M) : x ∈ M ∧ y ∈ M := by
  have h1 : ({x, y} : ZFSet.{0}) ∈ M := hM.trans _ h _ (by simp [ZFSet.pair])
  exact ⟨hM.trans _ h1 _ (by simp), hM.trans _ h1 _ (by simp)⟩

lemma ext_mem {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) : x = y ↔ ∀ z ∈ M, (z ∈ x ↔ z ∈ y) := by
  constructor
  · rintro rfl z _; rfl
  · intro h
    ext z
    exact ⟨fun hz => (h z (hM.trans _ hx _ hz)).1 hz, fun hz => (h z (hM.trans _ hy _ hz)).2 hz⟩

lemma D.pair (i j k : ℕ) : D M fun v => v k = ZFSet.pair (v i) (v j) := by
  have h1 : D M fun v => ∃ s ∈ M, ∃ t ∈ M, (∀ z ∈ M, (z ∈ s ↔ z = v i)) ∧
      (∀ z ∈ M, (z ∈ t ↔ (z = v i ∨ z = v j))) ∧ ∀ z ∈ M, (z ∈ v k ↔ (z = s ∨ z = t)) :=
    (D.ex (D.ex (((D.mem 0 2).iff (D.eq 0 (i + 3))).all.and
      (((D.mem 0 1).iff ((D.eq 0 (i + 3)).or (D.eq 0 (j + 3)))).all.and
        ((D.mem 0 (k + 3)).iff ((D.eq 0 2).or (D.eq 0 1))).all))))
  refine h1.congr fun v hv => ?_
  constructor
  · rintro ⟨s, hs, t, ht, h1, h2, h3⟩
    have e1 : s = {v i} := (ext_mem hM hs (sing_mem hM (hv i))).2 fun z hz => by simpa using h1 z hz
    have e2 : t = {v i, v j} := (ext_mem hM ht (hM.pair _ (hv i) _ (hv j))).2 fun z hz => by simpa using h2 z hz
    refine (ext_mem hM (hv k) (pair_mem hM (hv i) (hv j))).2 fun z hz => ?_
    rw [h3 z hz, e1, e2]; simp [ZFSet.pair]
  · intro h
    refine ⟨{v i}, sing_mem hM (hv i), {v i, v j}, hM.pair _ (hv i) _ (hv j), ?_, ?_, ?_⟩
    · intro z _; simp
    · intro z _; simp
    · intro z _; rw [h]; simp [ZFSet.pair]

/-- The ordered pair of two variables belongs to a third one. -/
lemma D.pm (i j k : ℕ) : D M fun v => ZFSet.pair (v i) (v j) ∈ v k := by
  have h1 : D M fun v => ∃ p ∈ M, p = ZFSet.pair (v i) (v j) ∧ p ∈ v k :=
    D.ex ((D.pair hM (i + 1) (j + 1) 0).and (D.mem 0 (k + 1)))
  refine h1.congr fun v hv => ?_
  constructor
  · rintro ⟨p, _, rfl, h⟩; exact h
  · intro h; exact ⟨_, pair_mem hM (hv i) (hv j), rfl, h⟩

end Def

/-! ### Ordinals and relations in M -/

noncomputable abbrev o (x : Or) : ZFSet.{0} := x.toZFSet

lemma mem_o {x : ZFSet.{0}} {b : Or} : x ∈ o b ↔ ∃ a < b, x = o a := by
  rw [Ordinal.mem_toZFSet_iff]
  exact exists_congr fun a => and_congr_right fun _ => eq_comm

lemma o_mem {a b : Or} : o a ∈ o b ↔ a < b := Ordinal.toZFSet_mem_toZFSet_iff
lemma o_inj {a b : Or} (h : o a = o b) : a = b := Ordinal.toZFSet_injective h

lemma o_sub {a b : Or} (h : a ≤ b) : o a ⊆ o b := by
  intro z hz
  obtain ⟨c, hc, rfl⟩ := mem_o.1 hz
  exact o_mem.2 (hc.trans_le h)


lemma exists_least {S : Set Or} (h : S.Nonempty) : ∃ a ∈ S, ∀ b < a, b ∉ S := by
  obtain ⟨a, ha, h1⟩ := WellFounded.has_min (wellFounded_lt (α := Or)) S h
  exact ⟨a, ha, fun b hb hS => h1 b hS hb⟩

/-- M is transitive, contains omega and is closed under pairs. -/
structure Dom (M : Set ZFSet.{0}) : Prop where
  trans : ∀ x ∈ M, ∀ y ∈ x, y ∈ M
  pair : ∀ x ∈ M, ∀ y ∈ M, ({x, y} : ZFSet.{0}) ∈ M
  omega : Ordinal.omega0.toZFSet ∈ M


section Me
variable {M : Set ZFSet.{0}} (hM : Dom M)

lemma tr (hM : Dom M) : Tr M := ⟨hM.trans, hM.pair⟩

lemma mem_om {x : ZFSet.{0}} : x ∈ o Ordinal.omega0 ↔ ∃ n : ℕ, x = o n := by
  rw [mem_o]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, Ordinal.nat_lt_omega0 n, rfl⟩


include hM

lemma nat_mem (n : ℕ) : o (n : Or) ∈ M := hM.trans _ hM.omega _ (mem_om.2 ⟨n, rfl⟩)

lemma D.sub (i j : ℕ) : D M fun v => v i ⊆ v j := by
  refine D.congr (((D.mem 0 (i + 1)).imp (D.mem 0 (j + 1))).all) fun v hv => ?_
  exact ⟨fun h z hz => h z (hM.trans _ (hv i) _ hz) hz, fun h z _ hz => h hz⟩

lemma D.isOrd (i : ℕ) : D M fun v => IsOrd (v i) := by
  have h : D M fun v => (∀ y ∈ M, y ∈ v i → ∀ z ∈ M, z ∈ y → z ∈ v i) ∧
      ∀ y ∈ M, y ∈ v i → ∀ z ∈ M, z ∈ y → ∀ u ∈ M, u ∈ z → u ∈ y :=
    ((D.mem 0 (i + 1)).imp ((D.mem 0 1).imp (D.mem 0 (i + 2))).all).all.and
      ((D.mem 0 (i + 1)).imp ((D.mem 0 1).imp ((D.mem 0 1).imp (D.mem 0 2)).all).all).all
  refine h.congr fun v hv => ?_
  constructor
  · intro h
    have h1 : (v i).IsOrdinal := by
      refine ⟨fun y hy z hz => ?_, fun {u z y} hu hz hy => ?_⟩
      · have hyM := hM.trans _ (hv i) _ hy
        exact h.1 y hyM hy z (hM.trans _ hyM _ hz) hz
      · have hyM := hM.trans _ (hv i) _ hy
        have hzM := hM.trans _ hyM _ hz
        exact h.2 y hyM hy z hzM hz u (hM.trans _ hzM _ hu) hu
    exact ⟨(v i).rank, h1.toZFSet_rank_eq.symm⟩
  · rintro ⟨b, hb⟩
    rw [hb]
    constructor
    · intro y _ hy z _ hz
      obtain ⟨c, hc, rfl⟩ := mem_o.1 hy
      exact o_sub hc.le hz
    · intro y _ hy z _ hz u _ hu
      obtain ⟨c, hc, rfl⟩ := mem_o.1 hy
      obtain ⟨d, hd, rfl⟩ := mem_o.1 hz
      exact o_sub hd.le hu

lemma D.nats (i : ℕ) : D M fun v => v i ∈ o Ordinal.omega0 := by
  -- a natural number is an ordinal which, like each of its members, is zero or a successor
  have hS : ∀ a b, D M fun v => ∀ z ∈ M, (z ∈ v b ↔ (z ∈ v a ∨ z = v a)) := fun a b =>
    ((D.mem 0 (b + 1)).iff ((D.mem 0 (a + 1)).or (D.eq 0 (a + 1)))).all
  have hT : ∀ a, D M fun v => ∀ y ∈ M, y ∈ v a → ∀ z ∈ M, z ∈ y → z ∈ v a := fun a =>
    ((D.mem 0 (a + 1)).imp ((D.mem 0 1).imp (D.mem 0 (a + 2))).all).all
  have hZ : ∀ a, D M fun v => (∀ z ∈ M, ¬ z ∈ v a) ∨ ∃ x ∈ M, ∀ z ∈ M, (z ∈ v a ↔ (z ∈ x ∨ z = x)) := fun a =>
    (D.mem 0 (a + 1)).neg.all.or (D.ex (hS 0 (a + 1)))
  refine ((hT i).and ((hZ i).and ((D.mem 0 (i + 1)).imp (hZ 0)).all)).congr fun v hv => ?_
  show ((∀ y ∈ M, y ∈ v i → ∀ z ∈ M, z ∈ y → z ∈ v i) ∧
    ((∀ z ∈ M, ¬ z ∈ v i) ∨ ∃ x ∈ M, ∀ z ∈ M, (z ∈ v i ↔ (z ∈ x ∨ z = x))) ∧
    ∀ y ∈ M, y ∈ v i → ((∀ z ∈ M, ¬ z ∈ y) ∨ ∃ x ∈ M, ∀ z ∈ M, (z ∈ y ↔ (z ∈ x ∨ z = x)))) ↔ _
  have hsuc : ∀ n : ℕ, ∀ z, z ∈ o ((n + 1 : ℕ) : Or) ↔ (z ∈ o (n : Or) ∨ z = o (n : Or)) := by
    intro n z
    rw [mem_o, mem_o]
    push_cast
    constructor
    · rintro ⟨b, hb, rfl⟩
      rcases (Order.lt_add_one_iff.1 hb).eq_or_lt with rfl | hb
      · exact Or.inr rfl
      · exact Or.inl ⟨b, hb, rfl⟩
    · rintro (⟨b, hb, rfl⟩ | rfl)
      · exact ⟨b, hb.trans (lt_add_one _), rfl⟩
      · exact ⟨_, lt_add_one _, rfl⟩
  have hzs : ∀ n : ℕ, (∀ z ∈ M, ¬ z ∈ o (n : Or)) ∨ ∃ x ∈ M, ∀ z ∈ M, (z ∈ o (n : Or) ↔ (z ∈ x ∨ z = x)) := by
    intro n
    cases n with
    | zero => left; intro z _ hz; obtain ⟨a, ha, _⟩ := mem_o.1 hz; simp at ha
    | succ n => right; exact ⟨_, nat_mem hM n, fun z _ => hsuc n z⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    have key : ∀ y : ZFSet.{0}, (y ∈ v i ∨ y = v i) → y ∈ o Ordinal.omega0 := by
      intro y
      induction y using ZFSet.inductionOn with
      | _ y ih =>
        intro hy
        have hyM : y ∈ M := by
          rcases hy with hy | rfl
          · exact hM.trans _ (hv i) _ hy
          · exact hv i
        have h4 : (∀ z ∈ M, ¬ z ∈ y) ∨ ∃ x ∈ M, ∀ z ∈ M, (z ∈ y ↔ (z ∈ x ∨ z = x)) := by
          rcases hy with hy | rfl
          · exact h3 y hyM hy
          · exact h2
        rcases h4 with h4 | ⟨x, hx, h4⟩
        · refine mem_om.2 ⟨0, ?_⟩
          refine (ext_mem (tr hM) hyM (nat_mem hM 0)).2 fun z hz => ⟨fun h => absurd h (h4 z hz), fun h => ?_⟩
          obtain ⟨a, ha, _⟩ := mem_o.1 h
          simp at ha
        · have hxy : x ∈ y := (h4 x hx).2 (Or.inr rfl)
          have hxv : x ∈ v i := by
            rcases hy with hy | rfl
            · exact h1 y hyM hy x hx hxy
            · exact hxy
          obtain ⟨n, rfl⟩ := mem_om.1 (ih x hxy (Or.inl hxv))
          exact mem_om.2 ⟨n + 1, (ext_mem (tr hM) hyM (nat_mem hM _)).2 fun z hz => (h4 z hz).trans (hsuc n z).symm⟩
    exact key _ (Or.inr rfl)
  · intro h
    obtain ⟨n, hn⟩ := mem_om.1 h
    rw [hn]
    refine ⟨?_, hzs n, ?_⟩
    · intro y _ hy z _ hz
      obtain ⟨a, ha, rfl⟩ := mem_o.1 hy
      exact o_sub ha.le hz
    · intro y _ hy
      obtain ⟨a, ha, rfl⟩ := mem_o.1 hy
      obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 (ha.trans (Ordinal.nat_lt_omega0 n))
      exact hzs k


lemma D.ball {P : (ℕ → ZFSet.{0}) → Prop} (i : ℕ) (h : D M P) : D M fun v => ∀ x ∈ v i, P (cons x v) :=
  (((D.mem 0 (i + 1)).imp h).all).congr fun v hv =>
    ⟨fun h x hx => h x (hM.trans _ (hv i) _ hx) hx, fun h x _ hx => h x hx⟩

lemma D.bex {P : (ℕ → ZFSet.{0}) → Prop} (i : ℕ) (h : D M P) : D M fun v => ∃ x ∈ v i, P (cons x v) :=
  (D.ex ((D.mem 0 (i + 1)).and h)).congr fun v hv =>
    ⟨fun ⟨x, _, hx, h⟩ => ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, hM.trans _ (hv i) _ hx, hx, h⟩⟩

lemma D.om (i : ℕ) : D M fun v => o Ordinal.omega0 ∈ v i := by
  refine (D.bex hM i ((D.mem 0 1).iff (D.nats hM 0)).all).congr fun v hv => ?_
  show (∃ w ∈ v i, ∀ n ∈ M, (n ∈ w ↔ n ∈ o Ordinal.omega0)) ↔ _
  constructor
  · rintro ⟨w, hw, h⟩
    have e : w = o Ordinal.omega0 := (ext_mem (tr hM) (hM.trans _ (hv i) _ hw) hM.omega).2 h
    rwa [e] at hw
  · intro h; exact ⟨_, h, fun n _ => Iff.rfl⟩

lemma D.meas (i : ℕ) : D M fun v => Meas M (v i) := by
  have h1 : D M fun v => ∀ X ∈ v 0, X ⊆ v (i + 1) := D.ball hM 0 (D.sub hM 0 (i + 2))
  have h2 : D M fun v => ∀ X ∈ M, X ⊆ v (i + 1) → (X ∈ v 0 ↔ ¬ ∃ Y ∈ v 0, ∀ a ∈ v (i + 1), (a ∈ Y ↔ ¬ a ∈ X)) :=
    ((D.sub hM 0 (i + 2)).imp ((D.mem 0 1).iff
      (D.bex hM 1 (D.ball hM (i + 3) ((D.mem 0 1).iff (D.mem 0 2).neg))).neg)).all
  have h3 : D M fun v => ∀ X ∈ v 0, ∀ Y ∈ M, X ⊆ Y → Y ⊆ v (i + 1) → Y ∈ v 0 :=
    D.ball hM 0 ((D.sub hM 1 0).imp ((D.sub hM 0 (i + 3)).imp (D.mem 0 2))).all
  have h4 : D M fun v => ∀ a ∈ v (i + 1), ∀ X ∈ v 0, ∃ b ∈ X, ¬ b = a :=
    D.ball hM (i + 1) (D.ball hM 1 (D.bex hM 0 (D.eq 0 2).neg))
  have h5 : D M fun v => ∀ b ∈ v (i + 1), ∀ f ∈ M, (∀ i ∈ b, ∃ X ∈ v 0, ∀ a ∈ X, ZFSet.pair i a ∈ f) →
      ∃ X ∈ v 0, ∀ a ∈ X, ∀ i ∈ b, ZFSet.pair i a ∈ f :=
    D.ball hM (i + 1) ((D.ball hM 1 (D.bex hM 3 (D.ball hM 0 (D.pm (tr hM) 2 0 3)))).imp
      (D.bex hM 2 (D.ball hM 0 (D.ball hM 3 (D.pm (tr hM) 0 1 3))))).all
  exact (D.isOrd hM i).and ((D.om hM i).and (D.ex (h1.and (h2.and (h3.and (h4.and h5))))))

omit hM in
lemma least_uniq {a b : ZFSet.{0}} (ha : LeastMeas M a) (hb : LeastMeas M b) : a = b := by
  obtain ⟨⟨x, hx⟩, _⟩ := ha.2.1
  obtain ⟨⟨y, hy⟩, _⟩ := hb.2.1
  replace hx : a = o x := hx
  replace hy : b = o y := hy
  subst hx; subst hy
  rcases lt_trichotomy x y with h | rfl | h
  · exact absurd ha.2.1 (hb.2.2 _ (o_mem.2 h))
  · rfl
  · exact absurd hb.2.1 (ha.2.2 _ (o_mem.2 h))

end Me

theorem main :
    ∀ (A : Set ZFSet.{0}) (r : ZFSet.{0}) (N : Set ZFSet.{0}) (j : ZFSet.{0} → ZFSet.{0}),
      InnerZF N → (∀ a : Ordinal.{0}, a.toZFSet ∈ N) → r ∈ N → N ⊆ L A r → Emb A (L A r) N j →
      N = L A r ∧ ∀ k, LeastMeas (L A r) k → j k = k := by
  intro A r N j hN hO hr hNL hj
  have hM : Dom (L A r) := by
    refine ⟨fun x hx y hy K hK => hK.zf.trans _ (hx K hK) _ hy, fun x hx y hy K hK => hK.zf.pair _ (hx K hK) _ (hy K hK),
      fun K hK => hK.zf.omega⟩
  have hI : Inner A r N := by
    refine ⟨hN, hO, hr, fun y hy => ?_⟩
    obtain ⟨x, hx, h1⟩ := hj.cofinal y hy
    have hb : ∀ z, z ∈ ZFSet.sep (fun z => z ∈ A) x ↔ z ∈ x ∧ z ∈ A := fun z => ZFSet.mem_sep
    have hbM : ZFSet.sep (fun z => z ∈ A) x ∈ L A r := by
      intro K hK
      obtain ⟨y', hy', h2⟩ := hK.amen x (hx K hK)
      have : ZFSet.sep (fun z => z ∈ A) x = y' := by ext z; rw [hb, h2]
      rw [this]; exact hy'
    have h2 := hj.resp x hx _ hbM hb
    obtain ⟨c, hc, h3⟩ := hN.sep (.mem 0 1) (fun _ => j (ZFSet.sep (fun z => z ∈ A) x)) (fun _ => hj.maps _ hbM) y hy
    refine ⟨c, hc, fun z => (h3 z).trans (and_congr_right fun hz => ?_)⟩
    show z ∈ j (ZFSet.sep (fun z => z ∈ A) x) ↔ _
    rw [h2]
    exact ⟨fun h => h.2, fun h => ⟨h1 hz, h⟩⟩
  have hNL' : N = L A r := subset_antisymm hNL fun x hx => hx N hI
  refine ⟨hNL', fun k hk => ?_⟩
  rw [hNL'] at hj
  obtain ⟨p, hp⟩ : D (L A r) fun v => Meas (L A r) (v 0) ∧ ∀ b ∈ v 0, ¬ Meas (L A r) b :=
    (D.meas hM 0).and (D.ball hM 0 (D.meas hM 0).neg)
  have h1 := (hj.elem p (fun _ => k) fun _ => hk.1).1 ((hp _ fun _ => hk.1).2 hk.2)
  have h2 := (hp _ fun _ => hj.maps _ hk.1).1 h1
  exact least_uniq ⟨hj.maps _ hk.1, h2⟩ hk

end OMA.P_mo_430682

theorem OMA.solution : type_of% @OMA.S_mo_430682.main := by
  exact OMA.P_mo_430682.main
