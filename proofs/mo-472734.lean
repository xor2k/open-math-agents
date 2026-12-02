import OMAStatements.S_mo_472734
import Mathlib
open NumberField Module

theorem OMA.solution : type_of% @OMA.S_mo_472734.main := by
  intro K _ _
  have h1 := NumberField.abs_discr_ge' K
  have hr : (2 * InfinitePlace.nrComplexPlaces K : ℝ) ≤ finrank ℚ K := by
    rw [← InfinitePlace.card_add_two_mul_card_eq_rank]; push_cast; linarith [(Nat.cast_nonneg _ : (0:ℝ) ≤ InfinitePlace.nrRealPlaces K)]
  set n := finrank ℚ K
  set r := InfinitePlace.nrComplexPlaces K
  have hpi : 0 < Real.pi / 4 := by positivity
  have hpi1 : Real.pi / 4 ≤ 1 := by linarith [Real.pi_le_four]
  have hA : (Real.pi / 4) ^ ((n : ℝ) / 2) ≤ (Real.pi / 4) ^ r := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hpi hpi1 (by linarith)
  have hd1 : (1 : ℝ) ≤ |((discr K : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hfac : (0:ℝ) < n.factorial := by positivity
  have hB : ((n : ℝ) ^ n / n.factorial * (Real.pi / 4) ^ r) ^ 2 ≤ |((discr K : ℤ) : ℝ)| := by
    convert h1 using 1
    · rw [show 2 * n = n * 2 by ring, show 2 * r = r * 2 by ring, pow_mul, pow_mul (4 / Real.pi)]
      field_simp
      rw [← mul_pow, ← mul_pow, div_mul_div_comm, mul_comm Real.pi 4, div_self (by positivity)]
      simp
    · rw [Int.cast_abs]
  have hs : (n : ℝ) ^ n / n.factorial * (Real.pi / 4) ^ r ≤ Real.sqrt |((discr K : ℤ) : ℝ)| :=
    Real.le_sqrt_of_sq_le hB
  have hs2 : Real.sqrt |((discr K : ℤ) : ℝ)| ≤ |((discr K : ℤ) : ℝ)| := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  calc _ ≤ (n : ℝ) ^ n / n.factorial * (Real.pi / 4) ^ r := by gcongr
    _ ≤ _ := hs.trans hs2
