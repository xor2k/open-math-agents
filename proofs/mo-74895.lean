import OMAStatements.S_mo_74895
import Mathlib

open OMA.S_mo_74895

theorem OMA.solution : type_of% @OMA.S_mo_74895.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Jacobian > 0 implies a ≠ 0, ||b/a|| < 1, and sharp stretch bounds
    intro a b hJ
    have ha_ns : 0 < Complex.normSq a := lt_of_le_of_lt (Complex.normSq_nonneg b) (by linarith)
    have ha0 : a ≠ 0 := Complex.normSq_pos.mp ha_ns
    have hlt_sq : ‖b‖ ^ 2 < ‖a‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; linarith
    have hlt : ‖b‖ < ‖a‖ := by nlinarith [norm_nonneg a, norm_nonneg b]
    have hmu : ‖b / a‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr ha0)]; exact hlt
    refine ⟨ha0, hmu, fun z => ?_⟩
    have hns : ‖star z‖ = ‖z‖ := norm_star z
    constructor
    · have htri := norm_sub_norm_le (a * z) (-(b * star z))
      simp only [sub_neg_eq_add, norm_neg, norm_mul, hns] at htri
      linarith
    · calc ‖a * z + b * star z‖
          ≤ ‖a * z‖ + ‖b * star z‖ := norm_add_le _ _
        _ = ‖a‖ * ‖z‖ + ‖b‖ * ‖z‖ := by simp only [norm_mul, hns]
        _ = (‖a‖ + ‖b‖) * ‖z‖ := by ring
  · -- (2) Quasiconformal dilatation K = (1 + ||mu||) / (1 - ||mu||)
    intro a b hJ
    dsimp only
    have ha_ns : 0 < Complex.normSq a := lt_of_le_of_lt (Complex.normSq_nonneg b) (by linarith)
    have ha0 : a ≠ 0 := Complex.normSq_pos.mp ha_ns
    have hlt_sq : ‖b‖ ^ 2 < ‖a‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; linarith
    have hlt : ‖b‖ < ‖a‖ := by nlinarith [norm_nonneg a, norm_nonneg b]
    have hmu : ‖b / a‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr ha0)]; exact hlt
    have hden : 0 < 1 - ‖b / a‖ := by linarith
    refine ⟨(one_le_div hden).mpr (by linarith [norm_nonneg (b / a)]), ?_⟩
    rw [div_eq_one_iff_eq hden.ne']
    constructor
    · intro h
      have h0 : ‖b / a‖ = 0 := by linarith
      have hba : b / a = 0 := norm_eq_zero.mp h0
      exact (div_eq_zero_iff.mp hba).resolve_right ha0
    · intro hb; rw [hb, zero_div, norm_zero]; ring
  · -- (3) Invariance under left multiplication by c in C*
    intro c a b hc ha
    exact mul_div_mul_left b a hc
  · -- (4) Möbius composition identity on the open unit disk D
    intro μ1 μ2 h1 h2
    have hid : Complex.normSq (1 + star μ1 * μ2) - Complex.normSq (μ1 + μ2) =
        (1 - Complex.normSq μ1) * (1 - Complex.normSq μ2) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    have h1s : Complex.normSq μ1 < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg μ1]
    have h2s : Complex.normSq μ2 < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg μ2]
    have hpos : 0 < Complex.normSq (1 + star μ1 * μ2) - Complex.normSq (μ1 + μ2) := by
      rw [hid]; exact mul_pos (by linarith) (by linarith)
    have hden_pos : 0 < Complex.normSq (1 + star μ1 * μ2) :=
      lt_of_le_of_lt (Complex.normSq_nonneg (μ1 + μ2)) (by linarith)
    have hden_ne : 1 + star μ1 * μ2 ≠ 0 := Complex.normSq_pos.mp hden_pos
    have hlt_sq : ‖μ1 + μ2‖ ^ 2 < ‖1 + star μ1 * μ2‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; linarith
    have hlt : ‖(μ1 + μ2) / (1 + star μ1 * μ2)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.mpr hden_ne)]
      nlinarith [norm_nonneg (μ1 + μ2), norm_nonneg (1 + star μ1 * μ2)]
    exact ⟨hid, hden_ne, hlt⟩
  · -- (5) Converse surjectivity onto D
    intro μ hμ
    have hms : Complex.normSq μ < 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg μ]
    exact ⟨by simp only [map_one]; linarith, div_one μ⟩
