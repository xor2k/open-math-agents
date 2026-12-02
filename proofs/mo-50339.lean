import OMAStatements.S_mo_50339
import Mathlib

namespace OMA.TangentSums

open Finset Complex

private noncomputable def angle (n k : ℕ) : ℝ :=
  Real.pi * ((k : ℝ) + 1 / 2) / n

private noncomputable def node (n k : ℕ) : ℂ :=
  exp (2 * (angle n k : ℂ) * I)

private lemma node_pow (n k : ℕ) (hn : n ≠ 0) : node n k ^ n = -1 := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [node, ← exp_nat_mul, ← exp_pi_mul_I]
  calc
    exp ((n : ℂ) * (2 * (angle n k : ℂ) * I)) =
        exp ((k : ℂ) * (2 * (Real.pi : ℂ) * I) + (Real.pi : ℂ) * I) := by
      congr 1
      unfold angle
      push_cast
      field_simp
    _ = _ := by rw [exp_add, exp_nat_mul, exp_two_pi_mul_I, one_pow, one_mul]

private lemma node_ne_one {n k : ℕ} (hn : n ≠ 0) : node n k ≠ 1 := by
  intro h
  have hp := node_pow n k hn
  rw [h, one_pow] at hp
  norm_num at hp

/-- Fourier sums on the roots of `z ^ n = -1`. -/
private noncomputable def fourier (n p j : ℕ) : ℂ :=
  ∑ k ∈ range n, node n k ^ j / (1 - node n k) ^ p

private lemma fourier_zero (n : ℕ) : fourier n 0 0 = n := by
  simp [fourier]

-- adapted from `inner_sum` in proofs/mo-238320.lean
private lemma fourier_orthogonal {n j : ℕ} (hj : 0 < j) (hjn : j < n) :
    fourier n 0 j = 0 := by
  have hn : n ≠ 0 := by omega
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let ζ := exp (2 * (Real.pi : ℂ) * I / n)
  have hζ : IsPrimitiveRoot ζ n := isPrimitiveRoot_exp n hn
  have hζj : ζ ^ j ≠ 1 := by
    intro h
    exact (not_le_of_gt hjn) (Nat.le_of_dvd hj ((hζ.pow_eq_one_iff_dvd j).mp h))
  have hpow (k : ℕ) : node n k ^ j = node n 0 ^ j * (ζ ^ j) ^ k := by
    rw [← pow_mul, Nat.mul_comm j k, pow_mul, ← mul_pow]
    congr 1
    rw [node, node, show ζ ^ k = exp ((k : ℂ) * (2 * (Real.pi : ℂ) * I / n)) by
      rw [exp_nat_mul], ← exp_add]
    congr 1
    unfold angle
    push_cast
    field_simp
    ring
  simp only [fourier, pow_zero, div_one]
  calc
    _ = ∑ k ∈ range n, node n 0 ^ j * (ζ ^ j) ^ k :=
      sum_congr rfl (fun k _ => hpow k)
    _ = _ := ?_
  rw [← mul_sum]
  rw [geom_sum_eq hζj, ← pow_mul, Nat.mul_comm, pow_mul, hζ.pow_eq_one]
  simp

private lemma fourier_shift {n : ℕ} (hn : n ≠ 0) (p j : ℕ) :
    fourier n p (j + n) = -fourier n p j := by
  simp only [fourier, pow_add, node_pow n _ hn, mul_neg_one, neg_div, sum_neg_distrib]

private lemma fourier_step {n : ℕ} (hn : n ≠ 0) (p j : ℕ) :
    fourier n (p + 1) (j + 1) = fourier n (p + 1) j - fourier n p j := by
  simp only [fourier, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  have h : 1 - node n k ≠ 0 := sub_ne_zero.mpr (node_ne_one hn).symm
  rw [pow_succ (node n k), pow_succ (1 - node n k)]
  field_simp
  ring

private lemma fourier_one {n : ℕ} (hn : n ≠ 0) :
    ∀ j < n, fourier n 1 (j + 1) = -(n : ℂ) / 2 := by
  have hconst : ∀ j < n, fourier n 1 (j + 1) = fourier n 1 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [fourier_step hn 0 (j + 1), fourier_orthogonal (by omega) hj, sub_zero,
        ih (by omega)]
  have ha : fourier n 1 n = fourier n 1 1 := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hconst (n - 1) (by omega)
  have hb := fourier_shift hn 1 0
  rw [zero_add, ha] at hb
  have hc := fourier_step hn 0 0
  rw [fourier_zero] at hc
  intro j hj
  rw [hconst j hj]
  linear_combination (hb + hc) / 2

private lemma antiperiodic_unique {n : ℕ} {f g : ℕ → ℂ}
    (hf : f n = -f 0) (hg : g n = -g 0)
    (h : ∀ j < n, f (j + 1) - f j = g (j + 1) - g j) :
    ∀ j ≤ n, f j = g j := by
  have hdiff : ∀ j ≤ n, f j - g j = f 0 - g 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      linear_combination h j (by omega) + ih (by omega)
  have hzero := hdiff n le_rfl
  rw [hf, hg] at hzero
  intro j hj
  linear_combination hdiff j hj - hzero / 2

private lemma fourier_two {n : ℕ} (hn : n ≠ 0) :
    ∀ j ≤ n, fourier n 2 (j + 1) = -(n : ℂ)^2 / 4 + (n : ℂ) * j / 2 := by
  apply antiperiodic_unique (f := fun j => fourier n 2 (j + 1))
  · simpa only [add_comm n 1] using fourier_shift hn 2 1
  · push_cast
    ring
  · intro j hj
    rw [fourier_step hn 1 (j + 1), fourier_one hn j hj]
    push_cast
    ring

private lemma fourier_three {n : ℕ} (hn : n ≠ 0) :
    ∀ j ≤ n, fourier n 3 (j + 1) =
      -(n : ℂ)^2 / 8 + (n : ℂ) * j * ((n : ℂ) + 1 - j) / 4 := by
  apply antiperiodic_unique (f := fun j => fourier n 3 (j + 1))
  · simpa only [add_comm n 1] using fourier_shift hn 3 1
  · push_cast
    ring
  · intro j hj
    rw [fourier_step hn 2 (j + 1), fourier_two hn j hj.le]
    push_cast
    ring

private lemma fourier_four {n : ℕ} (hn : n ≠ 0) :
    ∀ j ≤ n, fourier n 4 (j + 1) =
      (n : ℂ)^4 / 48 - (n : ℂ)^2 / 12 + (n : ℂ)^2 * j / 8
        - (n : ℂ) * ((n : ℂ) + 1) * j * ((j : ℂ) - 1) / 8
        + (n : ℂ) * j * ((j : ℂ) - 1) * (2 * (j : ℂ) - 1) / 24 := by
  apply antiperiodic_unique (f := fun j => fourier n 4 (j + 1))
  · simpa only [add_comm n 1] using fourier_shift hn 4 1
  · push_cast
    ring
  · intro j hj
    rw [fourier_step hn 3 (j + 1), fourier_three hn j hj.le]
    push_cast
    ring

private noncomputable def cot (x : ℝ) : ℝ :=
  Real.cos x / Real.sin x

private lemma cot_square {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    (cot (angle n k) : ℂ)^2 = -4 * (node n k / (1 - node n k)^2) - 1 := by
  set x := angle n k
  set z := node n k
  have hz : 1 - z ≠ 0 := sub_ne_zero.mpr (node_ne_one hn).symm
  have heuler : exp ((x : ℂ) * I) - exp (-((x : ℂ) * I)) =
      2 * I * (Real.sin x : ℂ) := by
    rw [show -((x : ℂ) * I) = (-(x : ℂ)) * I by ring, exp_mul_I, exp_mul_I,
      cos_neg, sin_neg, ofReal_sin]
    ring
  have hsq : exp ((x : ℂ) * I)^2 = z := by
    rw [← exp_nat_mul]
    norm_num [z, node, x, mul_assoc]
  have hdiff : 1 - z = (-2 * I) * (Real.sin x : ℂ) * exp ((x : ℂ) * I) := by
    have h := congrArg (fun w : ℂ => w * exp ((x : ℂ) * I)) heuler
    rw [sub_mul, ← pow_two, hsq, ← exp_add, neg_add_cancel, exp_zero] at h
    linear_combination -h
  have hden : (1 - z)^2 = -4 * z * (Real.sin x : ℂ)^2 := by
    rw [hdiff, mul_pow, mul_pow, hsq, mul_pow, I_sq]
    ring
  have hs : (Real.sin x : ℂ) ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero] at hden
    exact (pow_ne_zero 2 hz) hden
  have hrecip : 1 / (Real.sin x : ℂ)^2 = -4 * (z / (1 - z)^2) := by
    rw [← mul_div_assoc, div_eq_div_iff (pow_ne_zero 2 hs) (pow_ne_zero 2 hz)]
    simpa only [one_mul] using hden
  rw [← hrecip, cot, ofReal_div, div_pow]
  have hpy : (Real.cos x : ℂ)^2 + (Real.sin x : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq x
  field_simp
  linear_combination hpy

private lemma cot_fourth {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    (cot (angle n k) : ℂ)^4 =
      1 + 8 * (node n k / (1 - node n k)^2) +
        16 * (node n k ^ 2 / (1 - node n k)^4) := by
  have h : (node n k / (1 - node n k)^2)^2 = node n k ^ 2 / (1 - node n k)^4 := by
    rw [div_pow, ← pow_mul]
  rw [← h, show (4 : ℕ) = 2 * 2 by decide, pow_mul, cot_square hn k]
  ring

private lemma full_square {n : ℕ} (hn : n ≠ 0) :
    ∑ k ∈ range n, cot (angle n k)^2 = (n : ℝ) * ((n : ℝ) - 1) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [cot_square hn, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    mul_one]
  have h := fourier_two hn 0 (Nat.zero_le n)
  norm_num [fourier] at h
  rw [h]
  ring

private lemma full_fourth {n : ℕ} (hn : n ≠ 0) :
    ∑ k ∈ range n, cot (angle n k)^4 =
      (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ)^2 + (n : ℝ) - 3) / 3 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [cot_fourth hn, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul,
    mul_one]
  have h₂ := fourier_two hn 0 (Nat.zero_le n)
  have h₄ := fourier_four hn 1 (show 1 ≤ n by omega)
  norm_num [fourier] at h₂ h₄
  rw [h₂, h₄]
  ring

private lemma cot_complement (x : ℝ) : cot x = Real.tan (Real.pi / 2 - x) := by
  rw [cot, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]

private lemma cot_reflect {n a b p : ℕ} (hn : n ≠ 0) (hab : a + b + 1 = n) (hp : Even p) :
    cot (angle n a)^p = cot (angle n b)^p := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hab' : (a : ℝ) + (b : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hab
  have hangle : angle n a = Real.pi - angle n b := by
    apply eq_sub_iff_add_eq.mpr
    unfold angle
    rw [← add_div, ← mul_add,
      show (a : ℝ) + 1 / 2 + ((b : ℝ) + 1 / 2) = (n : ℝ) by linarith,
      mul_div_cancel_right₀ _ hn']
  rw [hangle, cot, Real.cos_pi_sub, Real.sin_pi_sub, neg_div, hp.neg_pow, cot]

/-- Reflection pairs the outer blocks, leaving only the central block. -/
private lemma fold_sum (f : ℕ → ℝ) (m b : ℕ)
    (hs : ∀ k < m, f (m + b + k) = f (m - 1 - k))
    (hc : ∑ k ∈ range b, f (m + k) = 0) :
    ∑ k ∈ range (m + b + m), f k = 2 * ∑ k ∈ range m, f k := by
  rw [sum_range_add f (m + b) m, sum_range_add f m b, hc, add_zero, two_mul]
  congr 1
  calc
    _ = ∑ k ∈ range m, f (m - 1 - k) := sum_congr rfl fun k hk => hs k (mem_range.mp hk)
    _ = _ := sum_range_reflect f m

private lemma sum_reverse (m : ℕ) (f g : ℕ → ℝ)
    (h : ∀ k < m, f k = g (m - k)) :
    ∑ k ∈ range m, f k = ∑ k ∈ Icc 1 m, g k := by
  refine sum_nbij' (fun k => m - k) (fun k => m - k) ?_ ?_ ?_ ?_ ?_
  · simp only [mem_range, mem_Icc]
    omega
  · simp only [mem_range, mem_Icc]
    omega
  · simp only [mem_range]
    omega
  · simp only [mem_Icc]
    omega
  · exact fun k hk => h k (mem_range.mp hk)

private lemma even_grid (m : ℕ) (hm : m ≠ 0) (p : ℕ) (hp : Even p) :
    ∑ k ∈ range (2 * m), cot (angle (2 * m) k)^p =
      2 * ∑ k ∈ Icc 1 m, Real.tan (Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ)))^p := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hfold := fold_sum (fun k => cot (angle (2 * m) k)^p) m 0
    (fun k hk => cot_reflect (by omega) (by omega) hp) (by simp)
  rw [show m + 0 + m = 2 * m by omega] at hfold
  rw [hfold]
  congr 1
  apply sum_reverse
  intro k hk
  rw [cot_complement]
  congr 2
  unfold angle
  push_cast
  rw [Nat.cast_sub hk.le]
  field_simp
  ring

private lemma odd_grid (m : ℕ) :
    ∑ k ∈ range (2 * m + 1), cot (angle (2 * m + 1) k)^2 =
      2 * ∑ k ∈ Icc 1 m, Real.tan (Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1))^2 := by
  have hn : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
  have hcenter : angle (2 * m + 1) m = Real.pi / 2 := by
    unfold angle
    push_cast
    field_simp
  have hfold := fold_sum (fun k => cot (angle (2 * m + 1) k)^2) m 1
    (fun k hk => cot_reflect (by omega) (by omega) (by decide))
    (by simp [hcenter, cot])
  rw [show m + 1 + m = 2 * m + 1 by omega] at hfold
  rw [hfold]
  congr 1
  apply sum_reverse
  intro k hk
  rw [cot_complement]
  congr 2
  unfold angle
  push_cast
  rw [Nat.cast_sub hk.le]
  field_simp
  ring

end OMA.TangentSums

open OMA.TangentSums

theorem OMA.solution : type_of% @OMA.S_mo_50339.main := by
  intro m
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have h₂ := full_square (n := 2 * m) (by omega)
    have hodd := full_square (n := 2 * m + 1) (by omega)
    have h₄ := full_fourth (n := 2 * m) (by omega)
    rw [even_grid m hm 2 (by decide)] at h₂
    rw [odd_grid m] at hodd
    rw [even_grid m hm 4 (by decide)] at h₄
    push_cast at h₂ hodd h₄
    refine ⟨?_, ?_, ?_⟩
    · linear_combination h₂ / 2
    · linear_combination hodd / 2
    · linear_combination h₄ / 2
