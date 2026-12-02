import OMAStatements.S_mo_375252
import Mathlib

open Finset OMA.S_mo_375252
open scoped BigOperators

namespace OMA

private def cell (n x y : ℕ) : ℕ := arrivals n (x + y) x

private def sent (n x y : ℕ) : ℝ := (cell n x y / 2 : ℕ)

private def retained (n x y : ℕ) : ℝ := (cell n x y % 2 : ℕ)

private def previous (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => f i

private lemma arrivals_outside (n t j : ℕ) (h : t < j) : arrivals n t j = 0 := by
  induction t generalizing j with
  | zero => cases j <;> simp_all [arrivals]
  | succ t ih =>
    cases j with
    | zero => omega
    | succ j => simp [arrivals, ih j (by omega), ih (j + 1) (by omega)]

private lemma cell_eq_source_add (n x y : ℕ) :
    (cell n x y : ℝ) = (if x = 0 then if y = 0 then (n : ℝ) else 0 else 0) +
      previous (fun i => sent n i y) x + previous (sent n x) y := by
  cases x with
  | zero => cases y <;> simp [cell, sent, previous, arrivals]
  | succ x =>
    cases y with
    | zero =>
      simp [cell, sent, previous, arrivals, arrivals_outside n x (x + 1) (by omega)]
    | succ y =>
      simp [cell, sent, previous, Nat.succ_add, arrivals]
      rw [Nat.add_assoc]

private lemma cell_eq_sent_add_retained (n x y : ℕ) :
    (cell n x y : ℝ) = 2 * sent n x y + retained n x y := by
  unfold sent retained
  exact_mod_cast (Nat.div_add_mod (cell n x y) 2).symm

private def weightedSum (m : ℕ) (p q : ℝ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ x ∈ range (m + 1), ∑ y ∈ range (m + 1), p ^ x * q ^ y * f x y

private lemma weightedSum_add (m : ℕ) (p q : ℝ) (f g : ℕ → ℕ → ℝ) :
    weightedSum m p q (fun x y => f x y + g x y) =
      weightedSum m p q f + weightedSum m p q g := by
  simp [weightedSum, mul_add, sum_add_distrib]

private lemma weightedSum_const_mul (m : ℕ) (p q c : ℝ) (f : ℕ → ℕ → ℝ) :
    weightedSum m p q (fun x y => c * f x y) = c * weightedSum m p q f := by
  simp only [weightedSum, mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

private lemma weightedSum_swap (m : ℕ) (p q : ℝ) (f : ℕ → ℕ → ℝ) :
    weightedSum m p q f = weightedSum m q p (fun x y => f y x) := by
  unfold weightedSum
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  rw [mul_comm (p ^ x)]

private lemma weightedSum_previous_left (m : ℕ) (p q : ℝ) (f : ℕ → ℕ → ℝ)
    (h : ∀ y, f m y = 0) :
    weightedSum m p q (fun x y => previous (fun i => f i y) x) = p * weightedSum m p q f := by
  unfold weightedSum
  rw [sum_range_succ', sum_range_succ (fun x => ∑ y ∈ range (m + 1), p ^ x * q ^ y * f x y)]
  simp only [previous, h, mul_zero, sum_const_zero, add_zero, pow_succ, mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

private lemma weightedSum_previous_right (m : ℕ) (p q : ℝ) (f : ℕ → ℕ → ℝ)
    (h : ∀ x, f x m = 0) :
    weightedSum m p q (fun x y => previous (f x) y) = q * weightedSum m p q f := by
  rw [weightedSum_swap m p q (fun x y => previous (f x) y),
    weightedSum_previous_left m q p (fun x y => f y x) h, ← weightedSum_swap m p q f]

private lemma weightedSum_source (n m : ℕ) (p q : ℝ) :
    weightedSum m p q (fun x y => if x = 0 then if y = 0 then (n : ℝ) else 0 else 0) = n := by
  unfold weightedSum
  rw [sum_range_succ']
  simp [mul_ite, sum_ite_eq']

/-- The two children of a site have total weight twice its weight when `p + q = 2`. -/
private lemma retained_conservation (n l : ℕ) (p q : ℝ) (hpq : p + q = 2)
    (hbound : ∀ x y, touched n x y → max x y ≤ l) :
    weightedSum (l + 1) p q (retained n) = n := by
  let m := l + 1
  have hz (x y : ℕ) (hxy : l < max x y) : cell n x y = 0 := by
    by_contra hn
    have ht : touched n x y := Nat.pos_of_ne_zero hn
    exact (not_lt_of_ge (hbound x y ht)) hxy
  have hl (y : ℕ) : sent n m y = 0 := by
    simp [sent, hz m y (lt_of_lt_of_le (Nat.lt_succ_self l) (le_max_left m y))]
  have hr (x : ℕ) : sent n x m = 0 := by
    simp [sent, hz x m (lt_of_lt_of_le (Nat.lt_succ_self l) (le_max_right x m))]
  have h₁ : weightedSum m p q (fun x y => (cell n x y : ℝ)) =
      (n : ℝ) + p * weightedSum m p q (sent n) + q * weightedSum m p q (sent n) := by
    simp only [cell_eq_source_add, weightedSum_add, weightedSum_source,
      weightedSum_previous_left m p q (sent n) hl, weightedSum_previous_right m p q (sent n) hr]
  have h₂ : weightedSum m p q (fun x y => (cell n x y : ℝ)) =
      2 * weightedSum m p q (sent n) + weightedSum m p q (retained n) := by
    simp only [cell_eq_sent_add_retained, weightedSum_add, weightedSum_const_mul]
  rw [h₂, add_assoc, ← add_mul, hpq] at h₁
  linarith

private lemma half_strip_bound (m d : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y ≤ 1)
    (hz : ∀ x y, d < max x y - min x y → f x y = 0) :
    weightedSum m p q (fun x y => if y ≤ x then f x y else 0) ≤
      (∑ y ∈ range (m + 1), (p * q) ^ y) * (∑ j ∈ range (d + 1), p ^ j) := by
  unfold weightedSum
  rw [sum_comm, sum_mul]
  apply sum_le_sum
  intro y _
  calc
    (∑ x ∈ range (m + 1), p ^ x * q ^ y * (if y ≤ x then f x y else 0)) ≤
        ∑ x ∈ range (m + 1), if x ∈ Ico y (y + (d + 1)) then p ^ x * q ^ y else 0 := by
      apply sum_le_sum
      intro x _
      by_cases h : x ∈ Ico y (y + (d + 1))
      · rw [if_pos h, if_pos (mem_Ico.mp h).1]
        exact mul_le_of_le_one_right (by positivity) (hf x y)
      · rw [if_neg h]
        by_cases hyx : y ≤ x
        · have hd : d < x - y := by
            simp only [mem_Ico, hyx, true_and, not_lt] at h
            omega
          rw [if_pos hyx, hz x y (by simpa [max_eq_left hyx, min_eq_right hyx] using hd), mul_zero]
        · rw [if_neg hyx, mul_zero]
    _ ≤ ∑ x ∈ Ico y (y + (d + 1)), p ^ x * q ^ y := by
      rw [← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_filter.mp hx).2) (by intros; positivity)
    _ = (p * q) ^ y * ∑ j ∈ range (d + 1), p ^ j := by
      rw [sum_Ico_eq_sum_range, mul_sum, Nat.add_sub_cancel_left]
      apply sum_congr rfl
      intro j _
      simp only [pow_add, mul_pow]
      ring

private lemma strip_bound (m d : ℕ) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (f : ℕ → ℕ → ℝ) (hf : ∀ x y, f x y ≤ 1) (hn : ∀ x y, 0 ≤ f x y)
    (hz : ∀ x y, d < max x y - min x y → f x y = 0) :
    weightedSum m p q f ≤ (∑ y ∈ range (m + 1), (p * q) ^ y) *
      ((∑ j ∈ range (d + 1), p ^ j) + ∑ j ∈ range (d + 1), q ^ j) := by
  let lower (x y : ℕ) := if y ≤ x then f x y else 0
  let upper (x y : ℕ) := if x ≤ y then f x y else 0
  have hl := half_strip_bound m d p q hp hq f hf hz
  have hu : weightedSum m p q upper ≤
      (∑ y ∈ range (m + 1), (p * q) ^ y) * (∑ j ∈ range (d + 1), q ^ j) := by
    rw [weightedSum_swap m p q upper, mul_comm p q]
    exact half_strip_bound m d q p hq hp (fun x y => f y x) (fun x y => hf y x)
      (fun x y h => hz y x (by simpa only [max_comm, min_comm] using h))
  rw [mul_add]
  refine le_trans ?_ (add_le_add hl hu)
  rw [← weightedSum_add]
  unfold weightedSum
  apply sum_le_sum
  intro x _
  apply sum_le_sum
  intro y _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change f x y ≤ (if y ≤ x then f x y else 0) + (if x ≤ y then f x y else 0)
  rcases le_total x y with hxy | hyx
  · simp only [if_pos hxy, le_add_iff_nonneg_left]
    split <;> first | exact hn x y | exact le_rfl
  · simp only [if_pos hyx, le_add_iff_nonneg_right]
    split <;> first | exact hn x y | exact le_rfl

/-- Summing the weights on the two halves of the strip bounds the chip count. -/
private lemma width_capacity (n l d : ℕ) (u : ℝ) (hu : 0 ≤ u) (hu₁ : u ≤ 1)
    (he : extents n l d) : u ^ 3 * (n : ℝ) ≤ (1 + u) ^ (d + 1) := by
  let p := 1 + u
  let q := 1 - u
  let m := l + 1
  let S := ∑ y ∈ range (m + 1), (p * q) ^ y
  let W := (∑ j ∈ range (d + 1), p ^ j) + ∑ j ∈ range (d + 1), q ^ j
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := sub_nonneg.mpr hu₁
  have hpq : p + q = 2 := by dsimp [p, q]; ring
  have hC : (n : ℝ) ≤ S * W := by
    rw [← retained_conservation n l p q hpq (fun x y ht => (he.1 x y ht).1)]
    refine strip_bound m d p q hp hq (retained n) ?_ ?_ ?_
    · intro x y
      unfold retained
      exact_mod_cast (show cell n x y % 2 ≤ 1 by omega)
    · intro x y
      exact Nat.cast_nonneg _
    · intro x y hxy
      have hz : cell n x y = 0 := by
        by_contra ht
        exact (not_lt_of_ge ((he.1 x y (Nat.pos_of_ne_zero ht)).2)) hxy
      simp [retained, hz]
  have hS : u ^ 2 * S ≤ 1 := by
    have hgeom := mul_geom_sum (p * q) (m + 1)
    change (p * q - 1) * S = (p * q) ^ (m + 1) - 1 at hgeom
    have heq : p * q - 1 = -(u ^ 2) := by dsimp [p, q]; ring
    rw [heq] at hgeom
    linarith [show 0 ≤ (p * q) ^ (m + 1) by positivity]
  have hW : u * W ≤ p ^ (d + 1) := by
    have h₁ := mul_geom_sum p (d + 1)
    have h₂ := mul_geom_sum q (d + 1)
    rw [show p - 1 = u by dsimp [p]; ring] at h₁
    rw [show q - 1 = -u by dsimp [q]; ring] at h₂
    dsimp only [W]
    rw [mul_add]
    linarith [show 0 ≤ q ^ (d + 1) by positivity]
  calc
    u ^ 3 * (n : ℝ) ≤ u ^ 3 * (S * W) := mul_le_mul_of_nonneg_left hC (by positivity)
    _ = (u ^ 2 * S) * (u * W) := by ring
    _ ≤ 1 * (u * W) := mul_le_mul_of_nonneg_right hS (by dsimp only [W]; positivity)
    _ ≤ (1 + u) ^ (d + 1) := by simpa only [one_mul] using hW

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375252.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 9 (by decide)
  let r := N + 2
  let n := 24 * r ^ 3
  have hr : 0 < r := by omega
  have hrn : r ≤ n :=
    (le_self_pow₀ (by omega : 1 ≤ r) (by decide : (3 : ℕ) ≠ 0)).trans
      (Nat.le_mul_of_pos_left _ (by decide : 0 < (24 : ℕ)))
  obtain ⟨l, d, he, _, hclose⟩ := hN n ((show N ≤ r by omega).trans hrn)
  have hd : d + 1 ≤ 3 * r := by
    by_contra hn
    have hpow := Nat.pow_le_pow_left (show 3 * r ≤ d by omega) 3
    have hclose' : 9 * d ^ 3 ≤ 10 * n := hclose.1
    have hpos : 0 < r ^ 3 := by positivity
    dsimp only [n] at hclose'
    nlinarith only [hpow, hclose', hpos]
  let u : ℝ := (r : ℝ)⁻¹
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hu : 0 ≤ u := by positivity
  have hu₁ : u ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ r by omega))
  have hcapacity := width_capacity n l d u hu hu₁ he
  have hvalue : u ^ 3 * (n : ℝ) = 24 := by
    have hn : (n : ℝ) = 24 * (r : ℝ) ^ 3 := by norm_num [n, Nat.cast_mul, Nat.cast_pow]
    rw [hn, show u ^ 3 * (24 * (r : ℝ) ^ 3) = 24 * (u * r) ^ 3 by ring]
    simp [u, ne_of_gt hrR]
  have hExp : (1 + u) ^ (d + 1) ≤ Real.exp 3 := calc
    _ ≤ (1 + u) ^ (3 * r) := pow_le_pow_right₀ (by linarith) hd
    _ ≤ (Real.exp u) ^ (3 * r) :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp u]) _
    _ = Real.exp 3 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      change 3 * (r : ℝ) * (r : ℝ)⁻¹ = 3
      rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hrR), mul_one]
  have hNum : Real.exp 3 < 21 := calc
    Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (2.72 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_nonneg 1) (by linarith [Real.exp_one_lt_d9]) _
    _ < 21 := by norm_num
  linarith
