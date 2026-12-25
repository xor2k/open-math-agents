import OMAStatements.S_mo_469633

namespace OMA.P_mo_469633

open OMA.S_mo_469633 Set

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
  exact ⟨OMA.P_mo_469633.ren p s, fun v hv => (sat_ren p s v).trans (hp _ fun n => hv _)⟩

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


/-! ### Elementary embeddings -/

section El
variable {M : Set ZFSet.{0}} (hM : Dom M) {j : ZFSet.{0} → ZFSet.{0}} (hj : Elem M j)

lemma tr (hM : Dom M) : Tr M := ⟨hM.trans, hM.pair⟩

lemma mem_om {x : ZFSet.{0}} : x ∈ o Ordinal.omega0 ↔ ∃ n : ℕ, x = o n := by
  rw [mem_o]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 ha
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, Ordinal.nat_lt_omega0 n, rfl⟩

include hj in
lemma el {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) {v : ℕ → ZFSet.{0}} (hv : ∀ n, v n ∈ M) :
    P v ↔ P fun n => j (v n) := by
  obtain ⟨p, hp⟩ := h
  rw [← hp v hv, hj.2 p v hv]
  exact hp _ fun n => hj.1 _ (hv n)

include hM

lemma nat_mem (n : ℕ) : o (n : Or) ∈ M := hM.trans _ hM.omega _ (mem_om.2 ⟨n, rfl⟩)

lemma D.nat (n : ℕ) : ∀ i, D M fun v => v i = o (n : Or) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i
    have h : ∀ m ≤ n, D M fun v => ∃ k < m, v 0 = o ((k : ℕ) : Or) := by
      intro m
      induction m with
      | zero => intro _; exact (D.eq 0 0).neg.congr fun v _ => by simp
      | succ m ihm =>
        intro hm
        refine ((ihm (by omega)).or (ih m (by omega) 0)).congr fun v _ => ?_
        constructor
        · rintro (⟨k, hk, h⟩ | h)
          · exact ⟨k, by omega, h⟩
          · exact ⟨m, by omega, h⟩
        · rintro ⟨k, hk, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
          · exact Or.inl ⟨k, hk, h⟩
          · exact Or.inr h
    refine ((D.mem 0 (i + 1)).iff (h n le_rfl)).all.congr fun v hv => ?_
    rw [ext_mem (tr hM) (hv i) (nat_mem hM n)]
    refine forall₂_congr fun z _ => ?_
    show (z ∈ v i ↔ ∃ k < n, z = o ((k : ℕ) : Or)) ↔ _
    have : (∃ k < n, z = o ((k : ℕ) : Or)) ↔ z ∈ o (n : Or) := by
      rw [mem_o]
      constructor
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, by exact_mod_cast hk, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 (ha.trans (Ordinal.nat_lt_omega0 n))
        exact ⟨k, by exact_mod_cast ha, rfl⟩
    rw [this]

include hj

lemma j_nat (n : ℕ) : j (o (n : Or)) = o (n : Or) :=
  (el hj (D.nat hM n 0) (v := fun _ => o (n : Or)) fun _ => nat_mem hM n).1 rfl

lemma j_pair {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) : j (ZFSet.pair x y) = ZFSet.pair (j x) (j y) :=
  (el hj (D.pair (tr hM) 0 1 2) (v := cons x (cons y fun _ => ZFSet.pair x y))
    (cons_mem hx (cons_mem hy fun _ => pair_mem (tr hM) hx hy))).1 rfl

omit hM in
lemma j_mem {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) : x ∈ y ↔ j x ∈ j y :=
  el hj (D.mem 0 1) (v := cons x fun _ => y) (cons_mem hx fun _ => hy)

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

/-- The image of an omega-sequence is the sequence of the images. -/
lemma j_seq {F : Set ZFSet.{0}} {s : ZFSet.{0}} (hs : s ∈ M) (h : Seq F s) (z : ZFSet.{0}) :
    z ∈ j s ↔ ∃ n a, ZFSet.pair n a ∈ s ∧ z = ZFSet.pair n (j a) := by
  have hback : ∀ n a, ZFSet.pair n a ∈ s → (∃ k : ℕ, n = o (k : Or)) ∧ a ∈ M := by
    intro n a h1
    obtain ⟨n', hn', a', _, h2⟩ := h.1 _ h1
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h2
    exact ⟨mem_om.1 hn', (of_pair_mem (tr hM) (hM.trans _ hs _ h1)).2⟩
  have hfw : ∀ n a, ZFSet.pair n a ∈ s → ZFSet.pair n (j a) ∈ j s := by
    intro n a h1
    obtain ⟨⟨k, rfl⟩, ha⟩ := hback n a h1
    have h2 := (j_mem hj (hM.trans _ hs _ h1) hs).1 h1
    rwa [j_pair hM hj (nat_mem hM k) ha, j_nat hM hj] at h2
  constructor
  · intro hz
    -- every member of s is a pair with a natural number, and s is single-valued; these facts pass to j s
    have hD1 : D M fun v => ∀ z ∈ M, z ∈ v 0 → ∃ n ∈ M, ∃ a ∈ M, z = ZFSet.pair n a ∧ n ∈ o Ordinal.omega0 :=
      ((D.mem 0 1).imp (D.ex (D.ex ((D.pair (tr hM) 1 0 2).and (D.nats hM hj 1))))).all
    have h1 := (el hj hD1 (v := fun _ => s) fun _ => hs).1 fun z _ hz => by
      obtain ⟨n, hn, a, _, rfl⟩ := h.1 z hz
      have h2 := of_pair_mem (tr hM) (hM.trans _ hs _ hz)
      exact ⟨n, h2.1, a, h2.2, rfl, hn⟩
    have hzM := hM.trans _ (hj.1 _ hs) _ hz
    obtain ⟨n, hn, b, hb, rfl, hno⟩ := h1 z hzM hz
    have hD2 : D M fun v => ∀ n ∈ M, ∀ a ∈ M, ∀ b ∈ M, ZFSet.pair n a ∈ v 0 → ZFSet.pair n b ∈ v 0 → a = b :=
      ((D.pm (tr hM) 2 1 3).imp ((D.pm (tr hM) 2 0 3).imp (D.eq 1 0))).all.all.all
    have h2 := (el hj hD2 (v := fun _ => s) fun _ => hs).1 fun n _ a _ b _ h3 h4 => by
      have h5 : n ∈ o Ordinal.omega0 := mem_om.2 (hback n a h3).1
      exact (h.2 n h5).unique h3 h4
    obtain ⟨a, ha, _⟩ := h.2 n hno
    refine ⟨n, a, ha, ?_⟩
    rw [h2 n hn b hb (j a) (hj.1 _ (hback n a ha).2) hz (hfw n a ha)]
  · rintro ⟨n, a, h1, rfl⟩; exact hfw n a h1

omit hM in
lemma j_def {p : Fm} {s x : ZFSet.{0}} (hs : s ∈ M) (h : Defines M p s x) : Defines M p (j s) (j x) := by
  refine ⟨hj.1 _ h.1, fun y hy => ?_⟩
  have hc : ∀ z, (fun n => j (cons z (fun _ => s) n)) = cons (j z) fun _ => j s := by
    intro z; funext n; cases n <;> rfl
  -- uniqueness of the solution is expressed by a formula
  obtain ⟨q, hq⟩ : D M fun v => ∀ y ∈ M, ((Sat M p (cons y fun n => v (n + 1))) ↔ y = v 0) := by
    have h1 : D M fun v => Sat M p v := ⟨p, fun _ _ => Iff.rfl⟩
    refine (((h1.ren fun n => match n with | 0 => 0 | n + 1 => n + 2).iff (D.eq 0 1)).all).congr fun v _ => ?_
    refine forall₂_congr fun y _ => ?_
    have : (fun n => cons y v (match n with | 0 => 0 | n + 1 => n + 2)) = cons y fun n => v (n + 1) := by
      funext n; cases n <;> rfl
    rw [← this]; exact Iff.rfl
  have hv : ∀ n, cons x (fun _ => s) n ∈ M := cons_mem h.1 fun _ => hs
  have h2 := (hj.2 q _ hv).1 ((hq _ hv).2 fun y hy => h.2 y hy)
  rw [hc] at h2
  exact (hq _ (cons_mem (hj.1 _ h.1) fun _ => hj.1 _ hs)).1 h2 y hy

lemma fix_seq {F : Set ZFSet.{0}} {s : ZFSet.{0}} (hs : s ∈ M) (h : Seq F s) (hF : ∀ a ∈ F, j a = a) : j s = s := by
  ext z
  rw [j_seq hM hj hs h]
  have h1 : ∀ n a, ZFSet.pair n a ∈ s → j a = a := by
    intro n a h2
    obtain ⟨n', _, a', ha', h3⟩ := h.1 _ h2
    rw [(ZFSet.pair_injective h3).2]; exact hF _ ha'
  constructor
  · rintro ⟨n, a, h2, rfl⟩; rw [h1 n a h2]; exact h2
  · intro hz
    obtain ⟨n, _, a, _, rfl⟩ := h.1 z hz
    exact ⟨n, a, hz, by rw [h1 n a hz]⟩

lemma fix_def {F : Set ZFSet.{0}} {s x : ZFSet.{0}} (hs : s ∈ M) (h : Seq F s) (hF : ∀ a ∈ F, j a = a)
    (hx : Dfn M s x) : j x = x := by
  obtain ⟨p, hp⟩ := hx
  have h1 := j_def hj hs hp
  rw [fix_seq hM hj hs h hF] at h1
  exact (hp.2 _ h1.1).1 ((h1.2 _ h1.1).2 rfl)

end El

theorem main :
    ∀ M : Set ZFSet.{0}, Dom M → VHod M →
      -- an elementary embedding is determined by its action on ordinals
      (∀ j k, Elem M j → Elem M k → (∀ a ∈ M, IsOrd a → j a = k a) → ∀ x ∈ M, j x = k x) ∧
      -- it is computed from this action
      (∀ j, Elem M j → ∀ s ∈ M, Seq {a | IsOrd a} s →
        (∀ z, z ∈ j s ↔ ∃ n a, ZFSet.pair n a ∈ s ∧ z = ZFSet.pair n (j a)) ∧
        ∀ p x, Defines M p s x → Defines M p (j s) (j x)) ∧
      -- sets definable from omega-sequences of fixed ordinals are fixed, and a nontrivial embedding moves an ordinal
      ∀ j, Elem M j →
        (∀ s ∈ M, Seq {a | IsOrd a ∧ j a = a} s → ∀ x, Dfn M s x → j x = x) ∧
        ((∃ x ∈ M, j x ≠ x) →
          (∃ x ∈ M, ¬ ∃ s ∈ M, Seq {a | IsOrd a ∧ j a = a} s ∧ Dfn M s x) ∧ ∃ a ∈ M, IsOrd a ∧ j a ≠ a) := by
  intro M hM hH
  refine ⟨?_, ?_, ?_⟩
  · intro j k hj hk h x hx
    obtain ⟨s, hs, h1, p, hp⟩ := hH x hx
    have e : j s = k s := by
      ext z
      rw [j_seq hM hj hs h1, j_seq hM hk hs h1]
      refine exists_congr fun n => exists_congr fun a => and_congr_right fun h2 => ?_
      obtain ⟨n', _, a', ha', h3⟩ := h1.1 _ h2
      have h4 : a = a' := (ZFSet.pair_injective h3).2
      rw [h a (of_pair_mem (tr hM) (hM.trans _ hs _ h2)).2 (h4 ▸ ha')]
    have h2 := j_def hj hs hp
    have h3 := j_def hk hs hp
    rw [e] at h2
    exact (h3.2 _ h2.1).1 ((h2.2 _ h2.1).2 rfl)
  · intro j hj s hs h
    exact ⟨j_seq hM hj hs h, fun p x hp => j_def hj hs hp⟩
  · intro j hj
    have h0 : ∀ s ∈ M, Seq {a | IsOrd a ∧ j a = a} s → ∀ x, Dfn M s x → j x = x := fun s hs h x hx =>
      fix_def hM hj hs h (fun a ha => ha.2) hx
    refine ⟨h0, ?_⟩
    rintro ⟨x, hx, h1⟩
    refine ⟨⟨x, hx, ?_⟩, ?_⟩
    · rintro ⟨s, hs, h2, h3⟩
      exact h1 (h0 s hs h2 x h3)
    · by_contra h2
      push Not at h2
      obtain ⟨s, hs, h3, h4⟩ := hH x hx
      refine h1 (h0 s hs ⟨fun z hz => ?_, h3.2⟩ x h4)
      obtain ⟨n, hn, a, ha, rfl⟩ := h3.1 z hz
      exact ⟨n, hn, a, ⟨ha, h2 a (of_pair_mem (tr hM) (hM.trans _ hs _ hz)).2 ha⟩, rfl⟩

end OMA.P_mo_469633

theorem OMA.solution : type_of% @OMA.S_mo_469633.main := by
  exact OMA.P_mo_469633.main
