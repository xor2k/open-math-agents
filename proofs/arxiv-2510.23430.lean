import OMAStatements.S_arxiv_2510_23430
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_23430.main := by
  intro p x y hp0 hp1 hx1 hx2 hy hxy
  have h1y : (0:ℝ) < 1 + y := by linarith
  refine ⟨fun z hz => ?_, fun m => ?_⟩
  · set w : ℂ := (y : ℂ) * z / (1 + y) with hw
    have h1yc : (1 + (y:ℂ)) ≠ 0 := by exact_mod_cast h1y.ne'
    have hwn : ‖w‖ < 1 := by
      rw [hw, norm_div, norm_mul]
      have : ‖(1 + (y:ℂ))‖ = 1 + y := by
        have : (1 + (y:ℂ)) = ((1 + y : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg h1y.le]
      rw [this, Complex.norm_real, Real.norm_of_nonneg hy, div_lt_one h1y]
      nlinarith [norm_nonneg z]
    have hg := (hasSum_geometric_of_norm_lt_one hwn).mul_left
      (((y:ℂ) - x) * z / (1 + y) ^ 2)
    have hden : (1 - w) ≠ 0 := by
      intro h
      rw [sub_eq_zero] at h
      rw [← h] at hwn; simp at hwn
    have hden2 : (1 - (y:ℂ) * (z - 1)) ≠ 0 := by
      intro h
      apply hden
      rw [hw]; field_simp; linear_combination h
    have hden3 : (1 + (y:ℂ) - y * z) ≠ 0 := by
      intro h; apply hden2; linear_combination h
    have hf : ∀ m : ℕ, ((OMA.S_arxiv_2510_23430.coeff x y m : ℝ) : ℂ) * z ^ (m + 1) =
        ((y:ℂ) - x) * z / (1 + y) ^ 2 * w ^ m := by
      intro m
      simp only [OMA.S_arxiv_2510_23430.coeff, hw]
      push_cast
      rw [div_pow, mul_pow]
      field_simp
      ring
    have hv : (1 - x * (z - 1)) / (1 - (y:ℂ) * (z - 1)) - (1 + x) / (1 + y) =
        ((y:ℂ) - x) * z / (1 + y) ^ 2 * (1 - w)⁻¹ := by
      have h1w : 1 - w = (1 + (y:ℂ) - y * z) / (1 + y) := by rw [hw]; field_simp
      rw [h1w, inv_div, div_sub_div _ _ hden2 h1yc,
        div_mul_div_comm, div_eq_div_iff (mul_ne_zero hden2 h1yc) (mul_ne_zero (pow_ne_zero 2 h1yc) hden3)]
      ring_nf
    rw [show (fun m : ℕ => ((OMA.S_arxiv_2510_23430.coeff x y m : ℝ) : ℂ) * z ^ (m + 1)) =
      fun m : ℕ => ((y:ℂ) - x) * z / (1 + y) ^ 2 * w ^ m from funext hf, hv]
    exact hg
  · unfold OMA.S_arxiv_2510_23430.coeff
    have : (0:ℝ) < 1 + y := h1y
    positivity
