import OMAStatements.S_mo_119009
import Mathlib

open Finset PowerSeries

namespace OMA.P_mo_119009

-- The Cauchy product reduces to an interval sum for a series supported in degrees d + 2i.
private lemma coeff_sq_interval (f : PowerSeries ℝ) (d a b : ℕ) (hab : a ≤ b)
    (hs : ∀ j, (¬ ∃ i : ℕ, j = d + 2 * i) → coeff j f = 0) :
    coeff (2 * d + 2 * (b - a)) (f ^ 2) =
      ∑ i ∈ Icc a b, coeff (d + 2 * (i - a)) f * coeff (d + 2 * (b - i)) f := by
  classical
  rw [pow_two, coeff_mul]
  let supported : ℕ × ℕ → Prop :=
    fun p => (∃ i : ℕ, p.1 = d + 2 * i) ∧ (∃ j : ℕ, p.2 = d + 2 * j)
  have filter_sum :
      (∑ p ∈ HasAntidiagonal.antidiagonal (2 * d + 2 * (b - a)) with supported p,
        coeff p.1 f * coeff p.2 f) =
      ∑ p ∈ HasAntidiagonal.antidiagonal (2 * d + 2 * (b - a)), coeff p.1 f * coeff p.2 f := by
    apply Finset.sum_filter_of_ne
    intro p _ hp
    constructor
    · by_contra h
      exact hp (by rw [hs _ h, zero_mul])
    · by_contra h
      exact hp (by rw [hs _ h, mul_zero])
  rw [← filter_sum]
  symm
  refine Finset.sum_nbij' (fun i => (d + 2 * (i - a), d + 2 * (b - i)))
    (fun p => a + (p.1 - d) / 2) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have ⟨hai, hib⟩ := mem_Icc.mp hi
    rw [mem_filter, HasAntidiagonal.mem_antidiagonal]
    exact ⟨by omega, ⟨⟨i - a, rfl⟩, ⟨b - i, rfl⟩⟩⟩
  · intro p hp
    obtain ⟨he, ⟨i, hi⟩, ⟨j, hj⟩⟩ := mem_filter.mp hp
    rw [HasAntidiagonal.mem_antidiagonal] at he
    rw [mem_Icc]
    omega
  · intro i hi
    have ⟨hai, hib⟩ := mem_Icc.mp hi
    dsimp
    omega
  · intro p hp
    obtain ⟨he, ⟨i, hi⟩, ⟨j, hj⟩⟩ := mem_filter.mp hp
    rw [HasAntidiagonal.mem_antidiagonal] at he
    apply Prod.ext <;> dsimp <;> omega

private lemma coeff_sq_zero (f : PowerSeries ℝ) (d m : ℕ)
    (hs : ∀ j, (¬ ∃ i : ℕ, j = d + 2 * i) → coeff j f = 0)
    (hm : ¬ ∃ n : ℕ, m = 2 * d + 2 * n) :
    coeff m (f ^ 2) = 0 := by
  rw [pow_two, coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  by_cases h : ∃ i : ℕ, p.1 = d + 2 * i
  · obtain ⟨i, hi⟩ := h
    have h' : ¬ ∃ j : ℕ, p.2 = d + 2 * j := by
      rintro ⟨j, hj⟩
      have he := HasAntidiagonal.mem_antidiagonal.mp hp
      exact hm ⟨i + j, by omega⟩
    rw [hs _ h', mul_zero]
  · rw [hs _ h, zero_mul]

private lemma sum_Icc_drop_zero (b : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Icc 0 b, f i = f 0 + ∑ i ∈ Icc 1 b, f i := by
  rw [← Ico_add_one_right_eq_Icc 0 b, sum_eq_sum_Ico_succ_bot (by omega),
    Ico_add_one_right_eq_Icc]

private lemma sum_Icc_drop_last (n : ℕ) (hn : 3 ≤ n) (f : ℕ → ℝ) :
    ∑ i ∈ Icc 1 (n - 1), f i = (∑ i ∈ Icc 1 (n - 2), f i) + f (n - 1) := by
  conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega]
  rw [sum_Icc_succ_top (by omega), show n - 2 + 1 = n - 1 by omega]

end OMA.P_mo_119009

open OMA.P_mo_119009 in
theorem OMA.solution : type_of% @OMA.S_mo_119009.main := by
  intro k R h2 h4 hrec r hr
  refine ⟨?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hr]
    norm_num
  -- For k = 0 the recurrence propagates vanishing from the initial coefficients.
  by_cases hk : k = 0
  · subst k
    have hz (n : ℕ) (hn : 1 ≤ n) : R (2 * n) = 0 := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | hn'
        · simpa using h2
        · simpa using h4
        · rw [hrec n hn', show 2 * n - 2 = 2 * (n - 1) by omega,
            ih (n - 1) (by omega) (by omega)]
          simp
    have hrzero : r = 0 := by
      ext m
      rw [hr, map_zero]
      split
      · rename_i hm
        have he := Nat.even_iff.mp hm.1
        rw [show m = 2 * (m / 2) by omega]
        exact hz _ (by have := hm.2; omega)
      · rfl
    simp [hrzero]
  let D := derivative ℝ r
  have hrCoeff (i : ℕ) (hi : 1 ≤ i) : coeff (2 * i) r = R (2 * i) := by
    rw [hr, if_pos ⟨Nat.even_iff.mpr (by omega), by omega⟩]
  -- Expand the coefficients of the formal derivative as in oeis-a166287.
  have hdCoeff (i : ℕ) : coeff (1 + 2 * i) D = 2 * ((i : ℝ) + 1) * R (2 * i + 2) := by
    dsimp only [D]
    rw [coeff_derivative, show 1 + 2 * i + 1 = 2 * (i + 1) by omega, hrCoeff _ (by omega),
      show 2 * (i + 1) = 2 * i + 2 by omega]
    push_cast
    ring
  have hrSupport (j : ℕ) (hj : ¬ ∃ i : ℕ, j = 2 + 2 * i) : coeff j r = 0 := by
    rw [hr, if_neg]
    rintro ⟨he, hle⟩
    have hm := Nat.even_iff.mp he
    exact hj ⟨j / 2 - 1, by omega⟩
  have hdSupport (j : ℕ) (hj : ¬ ∃ i : ℕ, j = 1 + 2 * i) : coeff j D = 0 := by
    dsimp only [D]
    rw [coeff_derivative, hrSupport _ (by
      rintro ⟨i, hi⟩
      exact hj ⟨i, by omega⟩), zero_mul]
  have hrSquare (n : ℕ) (hn : 2 ≤ n) :
      coeff (2 * n) (r ^ 2) = ∑ i ∈ Icc 1 (n - 1), R (2 * i) * R (2 * n - 2 * i) := by
    conv_lhs => rw [show 2 * n = 2 * 2 + 2 * (n - 1 - 1) by omega]
    rw [coeff_sq_interval r 2 1 (n - 1) (by omega) hrSupport]
    apply Finset.sum_congr rfl
    intro i hi
    have ⟨hlo, hhi⟩ := mem_Icc.mp hi
    rw [show 2 + 2 * (i - 1) = 2 * i by omega, hrCoeff i hlo,
      show 2 + 2 * (n - 1 - i) = 2 * (n - i) by omega, hrCoeff _ (by omega),
      show 2 * (n - i) = 2 * n - 2 * i by omega]
  have hdSquare (n : ℕ) (hn : 1 ≤ n) :
      coeff (2 * n) (D ^ 2) = ∑ i ∈ Icc 0 (n - 1),
        (4 * ((i : ℝ) + 1) * ((n : ℝ) - i) * R (2 * i + 2)) * R (2 * n - 2 * i) := by
    conv_lhs => rw [show 2 * n = 2 * 1 + 2 * (n - 1 - 0) by omega]
    rw [coeff_sq_interval D 1 0 (n - 1) (by omega) hdSupport]
    apply Finset.sum_congr rfl
    intro i hi
    have hib := (mem_Icc.mp hi).2
    rw [Nat.sub_zero, hdCoeff, hdCoeff,
      show 2 * (n - 1 - i) + 2 = 2 * n - 2 * i by omega,
      show n - 1 - i = n - (i + 1) by omega, Nat.cast_sub (show i + 1 ≤ n by omega)]
    push_cast
    ring
  change D ^ 2 + r ^ 2 = _
  apply PowerSeries.ext
  intro m
  rw [map_add, coeff_C_mul_X_pow]
  by_cases hm : Even m ∧ 2 ≤ m
  swap
  · have hout (d : ℕ) (hd : 1 ≤ d) : ¬ ∃ j : ℕ, m = 2 * d + 2 * j := by
      rintro ⟨j, hj⟩
      exact hm ⟨Nat.even_iff.mpr (by omega), by omega⟩
    rw [coeff_sq_zero D 1 m hdSupport (hout 1 (by decide)),
      coeff_sq_zero r 2 m hrSupport (hout 2 (by decide)),
      if_neg (by rintro rfl; norm_num at hm), zero_add]
  obtain ⟨⟨n, hmn⟩, hle⟩ := hm
  have hn : 1 ≤ n := by omega
  have hmn' : m = 2 * n := by omega
  rw [hmn', hdSquare n hn]
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with h | h | h
  · rw [h]
    rw [coeff_sq_zero r 2 2 hrSupport (by rintro ⟨j, hj⟩; omega)]
    norm_num [h2, Icc_self]
    ring
  · rw [h, hrSquare 2 (by omega)]
    norm_num [show Icc 0 1 = {0, 1} by decide, h2, h4, Icc_self]
    ring
  · -- Isolate the endpoint terms and combine the remaining terms on Icc 1 (n - 2).
    rw [hrSquare n (by omega), if_neg (by omega), sum_Icc_drop_zero]
    simp only [sum_Icc_drop_last n h, Nat.cast_zero, zero_add, sub_zero, mul_one]
    rw [show 2 * (n - 1) + 2 = 2 * n by omega,
      show 2 * n - 2 * (n - 1) = 2 by omega,
      show 2 * (n - 1) = 2 * n - 2 by omega,
      Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, h2]
    let S : ℝ := ∑ i ∈ Icc 1 (n - 2),
      (R (2 * i) + 4 * (↑i + 1) * (↑n - ↑i) * R (2 * i + 2)) * R (2 * n - 2 * i)
    have hS : S =
        (∑ i ∈ Icc 1 (n - 2), R (2 * i) * R (2 * n - 2 * i)) +
        (∑ i ∈ Icc 1 (n - 2), (4 * (↑i + 1) * (↑n - ↑i) * R (2 * i + 2)) *
          R (2 * n - 2 * i)) := by
      simp only [S, add_mul, Finset.sum_add_distrib]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hzero : (4 * k * (n : ℝ)) *
        (R (2 * n) + R (2 * n - 2) / (8 * n) + 1 / (4 * k * n) * S) = 0 := by
      have hrecn : R (2 * n) = -R (2 * n - 2) / (8 * n) - 1 / (4 * k * n) * S :=
        hrec n h
      rw [hrecn]
      ring
    have hexpand : (4 * k * (n : ℝ)) *
        (R (2 * n) + R (2 * n - 2) / (8 * n) + 1 / (4 * k * n) * S) =
        4 * k * n * R (2 * n) + (k / 2) * R (2 * n - 2) + S := by
      field_simp [hk, hn0]
      ring
    rw [hexpand, hS] at hzero
    linear_combination hzero
