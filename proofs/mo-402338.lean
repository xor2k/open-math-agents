import OMAStatements.S_mo_402338
import Mathlib.Tactic.Positivity

open OMA.S_mo_402338

private theorem characteristic (gain : ℝ) (z : ℂ) :
    (Matrix.diagonal (fun _ => z) - closedLoop gain).det =
      cubic (1 + gain) (1 + gain) (1 / 2 + (29 / 2) * gain) z := by
  rw [Matrix.det_fin_three]
  simp [Matrix.sub_apply, closedLoop, cubic,
    Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_mul]
  ring

private theorem cubic_stability (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : c < a * b)
    (z : ℂ) (hz : cubic a b c z = 0) : z.re < 0 := by
  by_contra! hx
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [cubic, pow_succ, pow_zero, one_mul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.zero_im, zero_mul, add_zero, sub_zero]
    at hre him
  by_cases hy : z.im = 0
  · simp [hy] at hre
    have hnonneg : 0 ≤ z.re ^ 3 + a * z.re ^ 2 + b * z.re := by positivity
    linarith
  · have him' : z.im * (3 * z.re ^ 2 - z.im ^ 2 + 2 * a * z.re + b) = 0 := by
      linear_combination him
    have hquad := (mul_eq_zero.mp him').resolve_left hy
    -- Eliminate the imaginary square using the imaginary part divided by z.im.
    have helim : 2 * z.re * ((2 * z.re + a) ^ 2 + b) + a * b = c := by
      linear_combination (3 * z.re + a) * hquad - hre
    have hnonneg : 0 ≤ 2 * z.re * ((2 * z.re + a) ^ 2 + b) := by positivity
    linarith

private theorem unstable_one :
    ∃ z : ℂ, (Matrix.diagonal (fun _ => z) - closedLoop 1).det = 0 ∧ 0 < z.re := by
  let z : ℂ := ⟨1 / 2, Real.sqrt 19 / 2⟩
  have hsqrt : (Real.sqrt 19) ^ 2 = 19 := Real.sq_sqrt (by norm_num)
  have hquad : z ^ 2 - z + 5 = 0 := by
    apply Complex.ext
    · simp [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, z]
      nlinarith
    · simp [pow_two, Complex.add_im, Complex.sub_im, Complex.mul_im, z]
      ring
  refine ⟨z, ?_, by norm_num [z]⟩
  rw [characteristic]
  calc
    cubic (1 + 1) (1 + 1) (1 / 2 + (29 / 2) * 1) z = (z + 3) * (z ^ 2 - z + 5) := by
      simp [cubic, Complex.ofReal_add, Complex.ofReal_div]
      ring
    _ = 0 := by rw [hquad, mul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_402338.main := by
  have stable_of_bounds (g : ℝ) (h₁ : 0 < 1 + g) (h₂ : 0 < 1 / 2 + (29 / 2) * g)
      (h₃ : 1 / 2 + (29 / 2) * g < (1 + g) * (1 + g)) : Stable g := by
    intro z hz
    rw [characteristic] at hz
    exact cubic_stability _ _ _ h₁ h₁ h₂ h₃ z hz
  have hzero : Stable 0 := stable_of_bounds 0 (by norm_num) (by norm_num) (by norm_num)
  have hfifteen : Stable 15 := stable_of_bounds 15 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨characteristic, cubic_stability, hzero, hfifteen, unstable_one, ?_⟩
  intro hconnected
  have hone : Stable 1 :=
    hconnected.Icc_subset hzero hfifteen (by norm_num : (1 : ℝ) ∈ Set.Icc 0 15)
  obtain ⟨z, hz, hpos⟩ := unstable_one
  exact (not_lt_of_ge hpos.le) (hone z hz)
