import OMAStatements.S_mo_504020
import Mathlib

open ComplexOrder

namespace OMA.S_mo_504020.Aux

lemma part1 (a b c : ℂ) : (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ a + b * z + c * star z) ↔
          c = star b ∧ ((2 * ‖b‖ : ℝ) : ℂ) ≤ a := by
  constructor
  · intro h
    have h1 := h 1 (by simp)
    have h2 := h (-1) (by simp)
    have h3 := h Complex.I (by simp)
    simp [Complex.le_def] at h1 h2 h3
    have hc : c = star b := by
      apply Complex.ext <;> simp <;> linarith
    refine ⟨hc, ?_⟩
    subst hc
    by_cases hb : b = 0
    · subst hb; simp [Complex.le_def]; simpa using h1
    · have hn : 0 < ‖b‖ := norm_pos_iff.2 hb
      have hz : ‖-(star b) / (‖b‖ : ℂ)‖ = 1 := by
        rw [norm_div, norm_neg, norm_star, Complex.norm_real, norm_norm]; exact div_self hn.ne'
      have := h _ hz
      have e : b * (-(star b) / (‖b‖ : ℂ)) = -(‖b‖ : ℂ) := by
        have : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
          rw [← Complex.normSq_eq_norm_sq]
          exact Complex.mul_conj b
        field_simp
        simp only [Complex.star_def] at this ⊢
        rw [this]; push_cast; ring
      have e2 : star b * star (-(star b) / (‖b‖ : ℂ)) = -(‖b‖ : ℂ) := by
        have := congrArg star e
        simpa [mul_comm] using this
      rw [e, e2] at this
      have : (0:ℂ) ≤ a - 2 * ‖b‖ := by convert this using 1; ring
      push_cast
      exact sub_nonneg.1 this
  · rintro ⟨rfl, h⟩ z hz
    have : b * z + star b * star z = ((2 * (b * z).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp <;> ring
    rw [add_assoc, this]
    have hb : -(‖b‖) ≤ (b * z).re := by
      have := Complex.abs_re_le_norm (b * z)
      rw [norm_mul, hz, mul_one] at this
      linarith [neg_abs_le (b*z).re]
    rw [Complex.mul_re] at hb
    have : (0:ℂ) ≤ a - ((2 * ‖b‖ : ℝ) : ℂ) := sub_nonneg.2 h
    rw [Complex.le_def] at this ⊢
    simp at this ⊢
    refine ⟨by linarith, ?_⟩
    linarith [this.2]


lemma part2 (a b c : ℂ) : ((!![a, 2 * b; 2 * c, a] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef ↔
          c = star b ∧ ((2 * ‖b‖ : ℝ) : ℂ) ≤ a) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨hH, hq⟩
    have h00 := hH.apply 0 0
    have h01 := hH.apply 0 1
    simp at h00 h01
    have hc : c = star b := by
      have := congrArg star h01
      simp at this
      simpa using this
    have ha : a.im = 0 := by
      have := congrArg Complex.im h00
      simp at this; linarith
    rw [← part1]
    intro z hz
    have := hq ![1, z]
    simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec] at this
    have hn : z * star z = 1 := by
      have := Complex.mul_conj z
      rw [Complex.normSq_eq_norm_sq, hz] at this
      simpa using this
    simp only [Complex.star_def] at hn ⊢
    have key : (0:ℂ) ≤ 2 * (a + b * z + c * (starRingEnd ℂ) z) := by
      have e : 2 * (a + b * z + c * (starRingEnd ℂ) z) =
          a + 2 * b * z + (starRingEnd ℂ) z * (2 * c + a * z) := by
        linear_combination (-a) * hn
      rw [e]; exact this
    have := mul_nonneg (by rw [Complex.le_def]; simp : (0:ℂ) ≤ 1/2) key
    convert this using 1; ring
  · rintro ⟨rfl, h⟩
    have h' := Complex.le_def.1 h
    simp at h'
    obtain ⟨hre, him⟩ := h'
    have hH : (!![a, 2 * b; 2 * star b, a] : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian := by
      have : star a = a := by apply Complex.ext <;> simp <;> linarith
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply] <;> first | exact this | skip
    refine ⟨hH, fun x => ?_⟩
    simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec]
    set x0 := x 0
    set x1 := x 1
    have ha : a = ((a.re : ℝ) : ℂ) := by apply Complex.ext <;> simp; linarith
    have e : star x0 * (a * x0 + 2 * b * x1) + star x1 * (2 * star b * x0 + a * x1)
        = ((a.re * (Complex.normSq x0 + Complex.normSq x1) + 4 * (b * star x0 * x1).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring_nf <;> (try (rw [← him]; ring))
    simp only [← Complex.star_def]
    rw [e]
    apply Complex.zero_le_real.2
    have hw : |(b * star x0 * x1).re| ≤ ‖b‖ * ‖x0‖ * ‖x1‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      simp [norm_mul]
    have n0 : Complex.normSq x0 = ‖x0‖ ^ 2 := Complex.normSq_eq_norm_sq x0
    have n1 : Complex.normSq x1 = ‖x1‖ ^ 2 := Complex.normSq_eq_norm_sq x1
    rw [n0, n1]
    have hb0 := norm_nonneg b
    have := neg_abs_le (b * star x0 * x1).re
    nlinarith [mul_nonneg hb0 (sq_nonneg (‖x0‖ - ‖x1‖)),
      mul_nonneg (sub_nonneg.2 hre) (add_nonneg (sq_nonneg ‖x0‖) (sq_nonneg ‖x1‖))]

end OMA.S_mo_504020.Aux

theorem OMA.solution : type_of% @OMA.S_mo_504020.main := fun a b c => ⟨OMA.S_mo_504020.Aux.part1 a b c, OMA.S_mo_504020.Aux.part2 a b c⟩
