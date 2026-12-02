import OMAStatements.S_mo_69833
import Mathlib

namespace OMAH
open Real
lemma sinBound (y : ℝ) : sin y ^ 2 * (1 + y ^ 2 / 4) ≤ y ^ 2 := by
  rcases le_or_gt |y| π with hy | hy
  · have h1 := sin_sq_le_sq (x := y / 2)
    have hy' := abs_le.mp hy
    have hc0 : 0 ≤ cos (y / 2) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hc := cos_le_one_div_sqrt_sq_add_one (x := y / 2) (by linarith [pi_pos]) (by linarith [pi_pos])
    have hsq : cos (y / 2) ^ 2 * ((y / 2) ^ 2 + 1) ≤ 1 := by
      have hpos : 0 < √((y / 2) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
      have h2 : cos (y / 2) * √((y / 2) ^ 2 + 1) ≤ 1 := by
        rw [le_div_iff₀ hpos] at hc; exact hc
      have h3 : (cos (y / 2) * √((y / 2) ^ 2 + 1)) ^ 2 ≤ 1 := by
        have : 0 ≤ cos (y / 2) * √((y / 2) ^ 2 + 1) := by positivity
        nlinarith
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h3
      exact h3
    have hs : sin y = 2 * sin (y / 2) * cos (y / 2) := by
      rw [← Real.sin_two_mul]; ring_nf
    rw [hs]
    have e : (2 * sin (y / 2) * cos (y / 2)) ^ 2 * (1 + y ^ 2 / 4)
        = 4 * sin (y / 2) ^ 2 * (cos (y / 2) ^ 2 * ((y / 2) ^ 2 + 1)) := by ring
    rw [e]
    have h0 : 0 ≤ sin (y / 2) ^ 2 := sq_nonneg _
    calc 4 * sin (y / 2) ^ 2 * (cos (y / 2) ^ 2 * ((y / 2) ^ 2 + 1)) ≤ 4 * sin (y / 2) ^ 2 * 1 := by
          gcongr
      _ ≤ 4 * (y / 2) ^ 2 := by linarith
      _ = y ^ 2 := by ring
  · have hp := pi_gt_three
    have hy2 : 9 ≤ y ^ 2 := by
      have : 3 ≤ |y| := by linarith
      nlinarith [sq_abs y, abs_nonneg y]
    have := sin_sq_le_one y
    nlinarith
lemma sincBound (ξ : ℝ) : sinc (π * ξ) ^ 2 * (1 + 2 * ξ ^ 2) ≤ 1 := by
  have hp := pi_gt_three
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hy : π * ξ ≠ 0 := mul_ne_zero pi_pos.ne' hξ
  rw [sinc_of_ne_zero hy, div_pow]
  have hpos : 0 < (π * ξ) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, div_le_one hpos]
  have h := sinBound (π * ξ)
  have : 1 + 2 * ξ ^ 2 ≤ 1 + (π * ξ) ^ 2 / 4 := by
    have : 9 ≤ π ^ 2 := by nlinarith
    rw [mul_pow]; nlinarith [sq_nonneg ξ]
  calc sin (π * ξ) ^ 2 * (1 + 2 * ξ ^ 2) ≤ sin (π * ξ) ^ 2 * (1 + (π * ξ) ^ 2 / 4) := by
        gcongr
    _ ≤ _ := h
lemma prodBound {ι : Type*} (s : Finset ι) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i) :
    1 + ∑ i ∈ s, b i ≤ ∏ i ∈ s, (1 + b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 : 0 ≤ ∑ i ∈ s, b i := Finset.sum_nonneg fun i _ => hb i
    nlinarith [hb a]
end OMAH
open OMAH in
theorem OMA.solution : type_of% @OMA.S_mo_69833.main := by
  refine ⟨1, fun n ξ => ?_⟩
  rw [← sq_le_one_iff_abs_le_one, OMA.S_mo_69833.m, mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), ← Finset.prod_pow]
  set S := ∑ i, ξ i ^ 2
  have hP : ∏ i, Real.sinc (Real.pi * ξ i) ^ 2 ≤ (∏ i, (1 + 2 * ξ i ^ 2))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_le_prod
    · intro i _; positivity
    · intro i _
      rw [← one_div, le_div_iff₀ (by positivity)]
      exact sincBound (ξ i)
  have hQ := prodBound Finset.univ (fun i => 2 * ξ i ^ 2) (fun i => by positivity)
  rw [← Finset.mul_sum] at hQ
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hQpos : 0 < ∏ i, (1 + 2 * ξ i ^ 2) := by linarith
  calc S * ∏ i, Real.sinc (Real.pi * ξ i) ^ 2 ≤ S * (∏ i, (1 + 2 * ξ i ^ 2))⁻¹ := by gcongr
    _ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hQpos]; linarith
