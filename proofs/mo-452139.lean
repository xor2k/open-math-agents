import OMAStatements.S_mo_452139
import Mathlib

namespace OMA.P_mo_452139

open Finset

/-- The Hamming ball of natural radius `R` around the all-false word. -/
def ball (n R : ℕ) : Finset (Fin n → Bool) :=
  univ.filter fun x => hammingDist x (fun _ => false) ≤ R

/-- `f` is `1`-Lipschitz on `A`. -/
def LipOn {n : ℕ} (A : Finset (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, |f x - f y| ≤ hammingDist x y

/-- Mean over a finite set. -/
noncomputable def mean {α : Type*} (A : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ A, f x) / A.card

/-- Sum of squared differences over pairs. -/
def pairSum {α : Type*} (A : Finset α) (f : α → ℝ) : ℝ := ∑ x ∈ A, ∑ y ∈ A, (f x - f y) ^ 2

lemma wt_eq {m : ℕ} (x : Fin m → Bool) :
    hammingDist x (fun _ => false) = (univ.filter fun i => x i = true).card := by
  simp [hammingDist]

lemma wt_false_card {m : ℕ} (x : Fin m → Bool) :
    (univ.filter fun i => x i = false).card = m - hammingDist x (fun _ => false) := by
  rw [wt_eq]
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun i => x i = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h
  omega

lemma wt_update_false {m : ℕ} (x : Fin m → Bool) (i : Fin m) (hi : x i = true) :
    hammingDist (Function.update x i false) (fun _ => false) + 1
      = hammingDist x (fun _ => false) := by
  rw [wt_eq, wt_eq]
  have : (univ.filter fun k => Function.update x i false k = true)
      = (univ.filter fun k => x k = true).erase i := by
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_apply, hk]
  rw [this, card_erase_add_one (by simpa using hi)]

lemma wt_update_true {m : ℕ} (x : Fin m → Bool) (i : Fin m) (hi : x i = false) :
    hammingDist (Function.update x i true) (fun _ => false)
      = hammingDist x (fun _ => false) + 1 := by
  rw [wt_eq, wt_eq]
  have : (univ.filter fun k => Function.update x i true k = true)
      = insert i (univ.filter fun k => x k = true) := by
    ext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_apply, hk]
  rw [this, card_insert_of_notMem (by simp [hi])]

lemma dist_update {m : ℕ} (x : Fin m → Bool) (i : Fin m) (hi : x i = true) :
    hammingDist x (Function.update x i false) = 1 := by
  have : (univ.filter fun k => x k ≠ Function.update x i false k) = {i} := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [hi]
    · simp [Function.update_apply, hk]
  unfold hammingDist
  rw [this, card_singleton]

lemma part1 {m : ℕ} (j : ℕ) (g : (Fin m → Bool) → ℝ) :
    ∑ x ∈ univ.filter (fun x : Fin m → Bool => hammingDist x (fun _ => false) = j),
      ∑ _i ∈ univ.filter (fun i => x i = true), g x
    = j * ∑ x ∈ univ.filter (fun x : Fin m → Bool => hammingDist x (fun _ => false) = j),
      g x := by
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [sum_const, nsmul_eq_mul, ← wt_eq, (mem_filter.mp hx).2]

lemma part3 {m : ℕ} (k : ℕ) (g : (Fin m → Bool) → ℝ) :
    ∑ y ∈ univ.filter (fun y : Fin m → Bool => hammingDist y (fun _ => false) = k),
      ∑ _i ∈ univ.filter (fun i => y i = false), g y
    = ((m - k : ℕ) : ℝ) *
      ∑ y ∈ univ.filter (fun y : Fin m → Bool => hammingDist y (fun _ => false) = k), g y := by
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [sum_const, nsmul_eq_mul, wt_false_card, (mem_filter.mp hx).2]

lemma part2 {m : ℕ} (k : ℕ) (g : (Fin m → Bool) → ℝ) :
    ∑ x ∈ univ.filter (fun x : Fin m → Bool => hammingDist x (fun _ => false) = k + 1),
      ∑ i ∈ univ.filter (fun i => x i = true), g (Function.update x i false)
    = ∑ y ∈ univ.filter (fun y : Fin m → Bool => hammingDist y (fun _ => false) = k),
      ∑ _i ∈ univ.filter (fun i => y i = false), g y := by
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun p => ⟨Function.update p.1 p.2 false, p.2⟩)
    (fun p => ⟨Function.update p.1 p.2 true, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, i⟩ hp
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at hp ⊢
    refine ⟨?_, by simp⟩
    have := wt_update_false x i hp.2
    omega
  · rintro ⟨y, i⟩ hp
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at hp ⊢
    refine ⟨?_, by simp⟩
    rw [wt_update_true y i hp.2, hp.1]
  · rintro ⟨x, i⟩ hp
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at hp
    simp only [Function.update_idem]
    rw [← hp.2, Function.update_eq_self]
  · rintro ⟨y, i⟩ hp
    simp only [mem_sigma, mem_filter, mem_univ, true_and] at hp
    simp only [Function.update_idem]
    rw [← hp.2, Function.update_eq_self]
  · intro p _
    rfl

lemma edge_sum {m : ℕ} (k : ℕ) (g : (Fin m → Bool) → ℝ) :
    ((k : ℝ) + 1) * ∑ x ∈ univ.filter (fun x : Fin m → Bool => hammingDist x (fun _ => false) = k + 1), g x
      - ((m - k : ℕ) : ℝ) * ∑ y ∈ univ.filter (fun y : Fin m → Bool => hammingDist y (fun _ => false) = k), g y
    = ∑ x ∈ univ.filter (fun x : Fin m → Bool => hammingDist x (fun _ => false) = k + 1),
      ∑ i ∈ univ.filter (fun i => x i = true), (g x - g (Function.update x i false)) := by
  simp only [sum_sub_distrib]
  rw [part2, part3, part1]
  push_cast
  ring

lemma card_rel {m : ℕ} (k : ℕ) :
    (k + 1) * (univ.filter (fun x : Fin m → Bool => hammingDist x (fun _ => false) = k + 1)).card
      = (m - k) * (univ.filter (fun y : Fin m → Bool => hammingDist y (fun _ => false) = k)).card := by
  have h := edge_sum (m := m) k (fun _ => 1)
  simp only [sub_self, sum_const_zero, sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast (sub_eq_zero.mp h)

lemma card_sph (m k : ℕ) :
    (univ.filter (fun x : Fin m → Bool => hammingDist x (fun _ => false) = k)).card
      = m.choose k := by
  induction k with
  | zero =>
    simp only [hammingDist_eq_zero, Nat.choose_zero_right]
    rw [filter_eq' univ (fun _ => false)]
    simp
  | succ k ih =>
    have h := card_rel (m := m) k
    rw [ih] at h
    have h2 := Nat.choose_succ_right_eq m k
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
    rw [h, mul_comm, ← h2, mul_comm]

lemma stepA {m R : ℕ} (g : (Fin m → Bool) → ℝ) (hg : LipOn (ball m (R + 1)) g) (k : ℕ)
    (hk : k ≤ R) :
    |((k : ℝ) + 1) * ∑ x ∈ univ.filter (fun x : Fin m → Bool => hammingDist x (fun _ => false) = k + 1), g x
      - ((m - k : ℕ) : ℝ) * ∑ y ∈ univ.filter (fun y : Fin m → Bool => hammingDist y (fun _ => false) = k), g y|
    ≤ ((k : ℝ) + 1) * (univ.filter (fun x : Fin m → Bool => hammingDist x (fun _ => false) = k + 1)).card := by
  rw [edge_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 := part1 (m := m) (k + 1) (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h1
  push_cast at h1
  rw [← h1, ← Nat.cast_sum]
  push_cast
  refine sum_le_sum fun x hx => (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_one, ← sum_const]
  refine sum_le_sum fun i hi => ?_
  simp only [mem_filter, mem_univ, true_and] at hx hi
  have hx' : x ∈ ball m (R + 1) := by simp [ball]; omega
  have hy' : Function.update x i false ∈ ball m (R + 1) := by
    have := wt_update_false x i hi
    simp [ball]; omega
  have := hg x hx' _ hy'
  rw [dist_update x i hi] at this
  simpa using this

lemma lc1 (m t k : ℕ) (htk : t ≤ k) :
    m.choose t * m.choose (k + 1) ≤ m.choose (t + 1) * m.choose k := by
  rcases Nat.lt_or_ge m (k + 1) with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; simp
  have h1 := Nat.choose_succ_right_eq m t
  have h2 := Nat.choose_succ_right_eq m k
  apply Nat.le_of_mul_le_mul_right (c := (t + 1) * (k + 1)) _ (by positivity)
  have e1 : m.choose t * m.choose (k + 1) * ((t + 1) * (k + 1))
      = m.choose t * m.choose k * ((m - k) * (t + 1)) := by
    calc _ = m.choose t * (t + 1) * (m.choose (k + 1) * (k + 1)) := by ring
      _ = _ := by rw [h2]; ring
  have e2 : m.choose (t + 1) * m.choose k * ((t + 1) * (k + 1))
      = m.choose t * m.choose k * ((m - t) * (k + 1)) := by
    calc _ = (m.choose (t + 1) * (t + 1)) * m.choose k * (k + 1) := by ring
      _ = _ := by rw [h1]; ring
  rw [e1, e2]
  apply Nat.mul_le_mul_left
  obtain ⟨e, rfl⟩ : ∃ e, m = k + 1 + e := ⟨m - (k + 1), by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, k = t + f := ⟨k - t, by omega⟩
  have : t + f + 1 + e - (t + f) = e + 1 := by omega
  have h3 : t + f + 1 + e - t = e + 1 + f := by omega
  rw [this, h3]
  nlinarith

lemma lc (m : ℕ) : ∀ d t u v n : ℕ, u = t + d → t ≤ v → t + n = u + v →
    m.choose t * m.choose n ≤ m.choose u * m.choose v := by
  intro d
  induction d with
  | zero =>
    intro t u v n hu _ h
    subst hu
    have : n = v := by omega
    subst this; exact le_refl _
  | succ d ih =>
    intro t u v n hu htv h
    rcases Nat.eq_or_lt_of_le htv with hv | hv
    · subst hv
      have : n = u := by omega
      subst this; rw [mul_comm]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      refine (lc1 m t k (by omega)).trans ?_
      exact ih (t + 1) u v k (by omega) (by omega) (by omega)

lemma binom_ineq (m n : ℕ) :
    m.choose n * ∑ u ∈ range n, ∑ t ∈ range u, m.choose t
      ≤ (∑ j ∈ range n, m.choose j) * (∑ j ∈ range n, m.choose j) := by
  rw [mul_sum, sum_mul]
  refine sum_le_sum fun u hu => ?_
  rw [mem_range] at hu
  rw [mul_sum, mul_sum]
  calc ∑ t ∈ range u, m.choose n * m.choose t
      ≤ ∑ t ∈ range u, m.choose u * m.choose (n - u + t) := by
        refine sum_le_sum fun t ht => ?_
        rw [mem_range] at ht
        rw [mul_comm]
        exact lc m (u - t) t u (n - u + t) n (by omega) (by omega) (by omega)
    _ = ∑ v ∈ Ico (n - u) n, m.choose u * m.choose v := by
        rw [sum_Ico_eq_sum_range, show n - (n - u) = u by omega]
    _ ≤ ∑ v ∈ range n, m.choose u * m.choose v := by
        apply sum_le_sum_of_subset
        intro v hv
        simp only [mem_Ico, mem_range] at hv ⊢
        omega

lemma tele (n : ℕ) (s : ℕ → ℝ) (hs : ∀ j < n, |s (j + 1) - s j| ≤ 1) :
    ∀ d j : ℕ, j + d ≤ n → |s (j + d) - s j| ≤ d := by
  intro d
  induction d with
  | zero => intro j _; simp
  | succ d ih =>
    intro j hj
    have h1 := ih j (by omega)
    have h2 := hs (j + d) (by omega)
    calc |s (j + (d + 1)) - s j| = |(s (j + d + 1) - s (j + d)) + (s (j + d) - s j)| := by
          rw [← add_assoc]; ring_nf
      _ ≤ |s (j + d + 1) - s (j + d)| + |s (j + d) - s j| := abs_add_le _ _
      _ ≤ _ := by push_cast; linarith

lemma wsum (c : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range n, c j * ((n : ℝ) - j)
      = ∑ u ∈ range n, ∑ t ∈ range u, c t + ∑ j ∈ range n, c j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (fun u => ∑ t ∈ range u, c t), sum_range_succ c]
    have : ∑ j ∈ range n, c j * (((n + 1 : ℕ) : ℝ) - j)
        = ∑ j ∈ range n, c j * ((n : ℝ) - j) + ∑ j ∈ range n, c j := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      push_cast; ring
    rw [this, ih]
    push_cast
    ring

lemma key (n : ℕ) (hn : 1 ≤ n) (c s : ℕ → ℝ) (hc : ∀ j ≤ n, 0 < c j)
    (hs : ∀ j < n, |s (j + 1) - s j| ≤ 1)
    (hC : c n * ∑ u ∈ range n, ∑ t ∈ range u, c t
      ≤ (∑ j ∈ range n, c j) * (∑ j ∈ range n, c j)) :
    |(∑ j ∈ range (n + 1), c j * s j) / (∑ j ∈ range (n + 1), c j)
      - (∑ j ∈ range n, c j * s j) / (∑ j ∈ range n, c j)| ≤ 1 := by
  rw [sum_range_succ, sum_range_succ]
  set T := ∑ j ∈ range n, c j with hT
  set A := ∑ j ∈ range n, c j * s j with hA
  have hT0 : 0 < T := sum_pos (fun j hj => hc j (by simp at hj; omega)) ⟨0, by simp; omega⟩
  have hP : 0 < c n := hc n le_rfl
  have e : (A + c n * s n) / (T + c n) - A / T = c n * (T * s n - A) / (T * (T + c n)) := by
    field_simp
    ring
  have hD : 0 < T * (T + c n) := by positivity
  rw [e, abs_div, abs_of_pos hD, div_le_one hD, abs_mul, abs_of_pos hP]
  have hX : T * s n - A = ∑ j ∈ range n, c j * (s n - s j) := by
    rw [hT, hA, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have hB : |T * s n - A| ≤ ∑ j ∈ range n, c j * ((n : ℝ) - j) := by
    rw [hX]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [mem_range] at hj
    rw [abs_mul, abs_of_pos (hc j (by omega))]
    apply mul_le_mul_of_nonneg_left _ (hc j (by omega)).le
    have := tele n s hs (n - j) j (by omega)
    rw [show j + (n - j) = n by omega, Nat.cast_sub (by omega)] at this
    exact this
  rw [wsum] at hB
  rw [← hT] at hB
  calc c n * |T * s n - A| ≤ c n * (∑ u ∈ range n, ∑ t ∈ range u, c t + T) :=
        mul_le_mul_of_nonneg_left hB hP.le
    _ ≤ T * (T + c n) := by nlinarith

lemma ball_sum {m : ℕ} (R : ℕ) (f : (Fin m → Bool) → ℝ) :
    ∑ x ∈ ball m R, f x = ∑ j ∈ range (R + 1),
      ∑ x ∈ univ.filter (fun x : Fin m → Bool => hammingDist x (fun _ => false) = j), f x := by
  rw [← sum_fiberwise_of_maps_to (g := fun x => hammingDist x (fun _ => false))
    (t := range (R + 1))]
  · apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    apply sum_congr _ (fun _ _ => rfl)
    ext x
    simp only [ball, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by omega, h⟩
  · intro x hx
    simp only [ball, mem_filter, mem_univ, true_and, mem_range] at hx ⊢
    omega

lemma ball_card {m : ℕ} (R : ℕ) :
    ((ball m R).card : ℝ) = ∑ j ∈ range (R + 1), ((m.choose j : ℕ) : ℝ) := by
  have h := ball_sum (m := m) R (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  apply sum_congr rfl
  intro j _
  rw [card_sph]

lemma mean_step (m R : ℕ) (g : (Fin m → Bool) → ℝ) (hg : LipOn (ball m (R + 1)) g) :
    |mean (ball m (R + 1)) g - mean (ball m R) g| ≤ 1 := by
  by_cases h : m < R + 1
  · have hb : ball m (R + 1) = ball m R := by
      ext x
      simp only [ball, mem_filter, mem_univ, true_and]
      have := hammingDist_le_card_fintype (x := x) (y := fun _ => false)
      simp only [Fintype.card_fin] at this
      omega
    rw [hb, sub_self, abs_zero]
    exact zero_le_one
  replace h : R + 1 ≤ m := by omega
  set c : ℕ → ℝ := fun j => ((m.choose j : ℕ) : ℝ) with hc
  set a : ℕ → ℝ := fun j =>
    ∑ x ∈ univ.filter (fun x : Fin m → Bool => hammingDist x (fun _ => false) = j), g x with ha
  set s : ℕ → ℝ := fun j => a j / c j with hs
  have hcpos : ∀ j ≤ R + 1, 0 < c j := by
    intro j hj
    simp only [hc]
    exact_mod_cast Nat.choose_pos (by omega)
  have hmean : ∀ r ≤ R + 1, mean (ball m r) g
      = (∑ j ∈ range (r + 1), c j * s j) / ∑ j ∈ range (r + 1), c j := by
    intro r hr
    unfold mean
    rw [ball_sum, ball_card]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hj
    simp only [hs]
    rw [mul_div_cancel₀ _ (hcpos j (by omega)).ne']
  rw [hmean (R + 1) le_rfl, hmean R (by omega)]
  apply key (R + 1) (by omega) c s hcpos
  · intro j hj
    have hA := stepA g hg j (by omega)
    rw [card_sph] at hA
    have hE : ((j : ℝ) + 1) * c (j + 1) = ((m - j : ℕ) : ℝ) * c j := by
      simp only [hc]
      have := Nat.choose_succ_right_eq m j
      rw [mul_comm, mul_comm (((m - j : ℕ) : ℝ))]
      exact_mod_cast this
    have hEpos : 0 < ((j : ℝ) + 1) * c (j + 1) := by
      have := hcpos (j + 1) (by omega)
      positivity
    have e : s (j + 1) - s j
        = (((j : ℝ) + 1) * a (j + 1) - ((m - j : ℕ) : ℝ) * a j) / (((j : ℝ) + 1) * c (j + 1)) := by
      have h1 := hcpos (j + 1) (by omega)
      have h2 := hcpos j (by omega)
      have h3 : ((m - j : ℕ) : ℝ) ≠ 0 := by
        have : 0 < m - j := by omega
        positivity
      simp only [hs]
      rw [sub_div]
      congr 1
      · field_simp
      · rw [hE]
        field_simp
    rw [e, abs_div, abs_of_pos hEpos, div_le_one hEpos]
    exact hA
  · have := binom_ineq m (R + 1)
    simp only [hc]
    exact_mod_cast this

lemma hd_cons {n : ℕ} (a b : Bool) (x y : Fin n → Bool) :
    hammingDist (Fin.cons a x : Fin (n + 1) → Bool) (Fin.cons b y) =
      (if a = b then 0 else 1) + hammingDist x y := by
  unfold hammingDist
  rw [Fin.card_filter_univ_succ']
  simp

lemma zero_cons (n : ℕ) : (fun _ => false : Fin (n + 1) → Bool) = Fin.cons false (fun _ => false) := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp

lemma hd0_cons {n : ℕ} (a : Bool) (x : Fin n → Bool) :
    hammingDist (Fin.cons a x : Fin (n + 1) → Bool) (fun _ => false) =
      (if a = false then 0 else 1) + hammingDist x (fun _ => false) := by
  rw [zero_cons, hd_cons]

lemma mem_false {n R : ℕ} (z : Fin n → Bool) :
    (Fin.cons false z : Fin (n + 1) → Bool) ∈ ball (n + 1) R ↔ z ∈ ball n R := by
  simp [ball, hd0_cons]

lemma mem_true {n R : ℕ} (z : Fin n → Bool) :
    (Fin.cons true z : Fin (n + 1) → Bool) ∈ ball (n + 1) (R + 1) ↔ z ∈ ball n R := by
  simp [ball, hd0_cons]
  omega

lemma split (n R : ℕ) (g : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x ∈ ball (n + 1) (R + 1), g x =
      ∑ z ∈ ball n (R + 1), g (Fin.cons false z) + ∑ z ∈ ball n R, g (Fin.cons true z) := by
  have e : ∀ (m S : ℕ) (h : (Fin m → Bool) → ℝ), ∑ x ∈ ball m S, h x =
      ∑ x, if x ∈ ball m S then h x else 0 := fun m S h => by
    rw [Finset.sum_ite_mem, univ_inter]
  rw [e, e, e]
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]

  simp only [Fin.consEquiv, Equiv.coe_fn_mk, mem_false, mem_true]
  ring

lemma pairSum_eq {α : Type*} (A : Finset α) (f : α → ℝ) :
    pairSum A f = 2 * (A.card : ℝ) * ∑ x ∈ A, f x ^ 2 - 2 * (∑ x ∈ A, f x) ^ 2 := by
  simp only [pairSum, sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_mul]
  ring

lemma ball_zero (n : ℕ) : ball n 0 = {fun _ => false} := by
  ext x
  simp [ball]

lemma ball_dim_zero (R : ℕ) : ball 0 R = {fun _ => false} := by
  ext x
  have hx : x = fun _ => false := funext fun i => i.elim0
  subst hx
  simp [ball]
  exact Subsingleton.elim (α := Fin 0 → Bool) _ _

lemma V_single {n : ℕ} (p : Fin n → Bool) (f : (Fin n → Bool) → ℝ) (k : ℝ) (hk : 0 ≤ k) :
    (({p} : Finset (Fin n → Bool)).card : ℝ) * ∑ x ∈ {p}, f x ^ 2 - (∑ x ∈ {p}, f x) ^ 2 ≤
      k * (({p} : Finset (Fin n → Bool)).card : ℝ) ^ 2 := by
  simp [hk]

lemma card_eq (m S : ℕ) : ((ball m S).card : ℝ) = ∑ _x ∈ ball m S, (1 : ℝ) := by
  simp

lemma zero_mem (m S : ℕ) : (fun _ => false : Fin m → Bool) ∈ ball m S := by
  simp [ball]

lemma V_le (n : ℕ) : ∀ (R : ℕ) (f : (Fin n → Bool) → ℝ), LipOn (ball n R) f →
    ((ball n R).card : ℝ) * ∑ x ∈ ball n R, f x ^ 2 - (∑ x ∈ ball n R, f x) ^ 2 ≤
      n * ((ball n R).card : ℝ) ^ 2 := by
  induction n with
  | zero =>
    intro R f _
    rw [ball_dim_zero]
    exact V_single _ _ _ (by simp)
  | succ n ih =>
    intro R f hf
    cases R with
    | zero =>
      rw [ball_zero]
      exact V_single _ _ _ (by positivity)
    | succ R =>
      set f0 : (Fin n → Bool) → ℝ := fun z => f (Fin.cons false z) with hf0def
      set f1 : (Fin n → Bool) → ℝ := fun z => f (Fin.cons true z) with hf1def
      have hf0 : LipOn (ball n (R + 1)) f0 := by
        intro x hx y hy
        have := hf _ ((mem_false x).2 hx) _ ((mem_false y).2 hy)
        rw [hd_cons] at this
        simpa using this
      have hf1 : LipOn (ball n R) f1 := by
        intro x hx y hy
        have := hf _ ((mem_true x).2 hx) _ ((mem_true y).2 hy)
        rw [hd_cons] at this
        simpa using this
      have hdiff : ∀ z ∈ ball n R, |f1 z - f0 z| ≤ 1 := by
        intro z hz
        have hz' : z ∈ ball n (R + 1) := by
          simp only [ball, mem_filter, mem_univ, true_and] at hz ⊢
          omega
        have := hf _ ((mem_true z).2 hz) _ ((mem_false z).2 hz')
        rw [hd_cons] at this
        simpa using this
      have hms := mean_step n R f0 hf0
      unfold mean at hms
      rw [card_eq, split, ← card_eq, ← card_eq]
      rw [split, split]
      have i0 := ih (R + 1) f0 hf0
      have i1 := ih R f1 hf1
      simp only [← hf0def, ← hf1def] at i0 i1 ⊢
      set a0 : ℝ := ((ball n (R + 1)).card : ℝ)
      set a1 : ℝ := ((ball n R).card : ℝ)
      have ha0 : 0 < a0 := by
        have := card_pos.2 ⟨_, zero_mem n (R + 1)⟩
        exact Nat.cast_pos.2 this
      have ha1 : 0 < a1 := by
        have := card_pos.2 ⟨_, zero_mem n R⟩
        exact Nat.cast_pos.2 this
      set S0 := ∑ x ∈ ball n (R + 1), f0 x
      set S1 := ∑ x ∈ ball n R, f1 x
      set T := ∑ x ∈ ball n R, f0 x
      set Q0 := ∑ x ∈ ball n (R + 1), f0 x ^ 2
      set Q1 := ∑ x ∈ ball n R, f1 x ^ 2
      have hST : |S1 - T| ≤ a1 := by
        rw [show a1 = ∑ _x ∈ ball n R, (1 : ℝ) from card_eq n R]
        simp only [S1, T, ← sum_sub_distrib]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hdiff)
      have hA : |a1 * S0 - a0 * T| ≤ a0 * a1 := by
        have e : a1 * S0 - a0 * T = (a0 * a1) * (S0 / a0 - T / a1) := by
          field_simp
        rw [e, abs_mul, abs_of_pos (mul_pos ha0 ha1)]
        exact mul_le_of_le_one_right (mul_pos ha0 ha1).le hms
      have hD : |a1 * S0 - a0 * S1| ≤ 2 * (a0 * a1) := by
        have e : a1 * S0 - a0 * S1 = (a1 * S0 - a0 * T) - a0 * (S1 - T) := by ring
        rw [e]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos ha0]
        nlinarith
      set D := a1 * S0 - a0 * S1
      set P0 := a0 * Q0 - S0 ^ 2
      set P1 := a1 * Q1 - S1 ^ 2
      have key : a0 * a1 * ((a0 + a1) * (Q0 + Q1) - (S0 + S1) ^ 2) =
          (a0 + a1) * (a1 * P0 + a0 * P1) + D ^ 2 := by
        simp only [P0, P1, D]; ring
      have hD2 : D ^ 2 ≤ (2 * (a0 * a1)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hD 2
      have h1 : (a0 + a1) * (a1 * P0 + a0 * P1) ≤
          (a0 + a1) * (a1 * (n * a0 ^ 2) + a0 * (n * a1 ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (mul_le_mul_of_nonneg_left i0 ha1.le)
          (mul_le_mul_of_nonneg_left i1 ha0.le)
      have h2 : a0 * a1 * (a0 + a1) ^ 2 - (2 * (a0 * a1)) ^ 2 = a0 * a1 * (a0 - a1) ^ 2 := by ring
      have h3 : 0 ≤ a0 * a1 * (a0 - a1) ^ 2 := by positivity
      have h4 : (a0 + a1) * (a1 * (n * a0 ^ 2) + a0 * (n * a1 ^ 2)) =
          a0 * a1 * (n * (a0 + a1) ^ 2) := by ring
      have h5 : a0 * a1 * ((a0 + a1) * (Q0 + Q1) - (S0 + S1) ^ 2) ≤
          a0 * a1 * (((n + 1 : ℕ) : ℝ) * (a0 + a1) ^ 2) := by
        push_cast
        nlinarith
      exact le_of_mul_le_mul_left h5 (mul_pos ha0 ha1)

lemma pair_le (n R : ℕ) (f : (Fin n → Bool) → ℝ) (hf : LipOn (ball n R) f) :
    pairSum (ball n R) f ≤ 2 * n * ((ball n R).card : ℝ) ^ 2 := by
  rw [pairSum_eq]
  have := V_le n R f hf
  linarith

lemma dev_le (n : ℕ) (A : Finset (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) (hA : 0 < A.card)
    (hp : pairSum A f ≤ 2 * n * (A.card : ℝ) ^ 2) :
    ∑ x ∈ A, (f x - mean A f) ^ 2 ≤ n * A.card := by
  have hN : (0 : ℝ) < A.card := by exact_mod_cast hA
  have e1 : pairSum A f = 2 * A.card * ∑ x ∈ A, f x ^ 2 - 2 * (∑ x ∈ A, f x) ^ 2 := by
    unfold pairSum
    have : ∀ x ∈ A, ∑ y ∈ A, (f x - f y) ^ 2 =
        A.card * f x ^ 2 - 2 * f x * ∑ y ∈ A, f y + ∑ y ∈ A, f y ^ 2 := by
      intro x _
      rw [show ∑ y ∈ A, (f x - f y) ^ 2 = ∑ y ∈ A, (f x ^ 2 - 2 * f x * f y + f y ^ 2) from
        sum_congr rfl (fun y _ => by ring), sum_add_distrib, sum_sub_distrib, sum_const,
        nsmul_eq_mul, ← mul_sum]
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum, ← sum_mul, ← mul_sum]
    ring
  have e2 : ∑ x ∈ A, (f x - mean A f) ^ 2 =
      ∑ x ∈ A, f x ^ 2 - (∑ x ∈ A, f x) ^ 2 / A.card := by
    have : ∀ x ∈ A, (f x - mean A f) ^ 2 = f x ^ 2 - 2 * mean A f * f x + mean A f ^ 2 :=
      fun x _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul,
      ← mul_sum]
    unfold mean
    field_simp
    ring
  rw [e2]
  rw [e1] at hp
  have : ∑ x ∈ A, f x ^ 2 - (∑ x ∈ A, f x) ^ 2 / A.card =
      (2 * A.card * ∑ x ∈ A, f x ^ 2 - 2 * (∑ x ∈ A, f x) ^ 2) / (2 * A.card) := by
    field_simp
  rw [this, div_le_iff₀ (by positivity)]
  nlinarith

end OMA.P_mo_452139

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_452139.main := by
  intro α hα _ δ hδ
  refine ⟨Real.sqrt (1 / δ), fun n f hf => ?_⟩
  have hB : OMA.S_mo_452139.hammingBall n (α * n) = OMA.P_mo_452139.ball n ⌊α * n⌋₊ := by
    ext x
    simp only [OMA.S_mo_452139.hammingBall, OMA.P_mo_452139.ball, mem_filter, mem_univ,
      true_and]
    rw [Nat.le_floor_iff (by positivity)]
  rw [hB] at hf ⊢
  set A := OMA.P_mo_452139.ball n ⌊α * n⌋₊ with hA
  refine ⟨OMA.P_mo_452139.mean A f, ?_⟩
  have hA0 : 0 < A.card := card_pos.mpr ⟨fun _ => false, by simp [A, OMA.P_mo_452139.ball]⟩
  have hv := OMA.P_mo_452139.dev_le n A f hA0 (OMA.P_mo_452139.pair_le n _ f hf)
  set m := OMA.P_mo_452139.mean A f
  set Bad := A.filter fun x => Real.sqrt (1 / δ) * Real.sqrt n < |f x - m|
  have hsub : ∑ x ∈ Bad, (f x - m) ^ 2 ≤ ∑ x ∈ A, (f x - m) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hpt : ∀ x ∈ Bad, (1 / δ) * n ≤ (f x - m) ^ 2 := by
    intro x hx
    have h1 := (mem_filter.mp hx).2
    have h2 : (Real.sqrt (1 / δ) * Real.sqrt n) ^ 2 = (1 / δ) * n := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [← h2, ← sq_abs (f x - m)]
    exact pow_le_pow_left₀ (by positivity) h1.le 2
  have hcount : (Bad.card : ℝ) * ((1 / δ) * n) ≤ n * A.card := by
    have := sum_le_sum hpt
    rw [sum_const, nsmul_eq_mul] at this
    linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hempty : Bad = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have h1 := (mem_filter.mp hx).2
      have h0 : ∑ x ∈ A, (f x - m) ^ 2 ≤ 0 := by simpa using hv
      have hx2 : (f x - m) ^ 2 ≤ 0 :=
        (single_le_sum (fun y _ => sq_nonneg (f y - m)) (mem_filter.mp hx).1).trans h0
      have : f x - m = 0 := by nlinarith [sq_nonneg (f x - m)]
      simp [this] at h1
    rw [hempty]
    simp
    positivity
  · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have : (Bad.card : ℝ) * (1 / δ) ≤ A.card := by
      have h := hcount
      rw [← mul_assoc, mul_comm (n : ℝ) (A.card : ℝ)] at h
      exact le_of_mul_le_mul_right h hnr
    rw [mul_one_div, div_le_iff₀ hδ] at this
    linarith
