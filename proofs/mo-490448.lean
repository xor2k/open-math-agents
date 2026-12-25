import OMAStatements.S_mo_490448

open Real MeasureTheory intervalIntegral OMA.S_mo_490448

theorem OMA.solution : type_of% @OMA.S_mo_490448.main := by
  have key : ∀ (f f1 f2 : ℝ → ℝ) (n R : ℝ), 0 < R → n ≠ 0 →
      (∀ r, HasDerivAt f (f1 r) r) → (∀ r, HasDerivAt f1 (f2 r) r) → Continuous f2 →
      (∀ r, r ∈ Set.Ioo 0 R → f r ≠ 0) →
        euler4 f f1 f2 n R =
          1 / (2 * n) * ((3 * f1 0 - f1 0 ^ 3) - (3 * f1 R - f1 R ^ 3)) ∧
        euler2 f f2 R = f1 0 - f1 R := by
    intro f f1 f2 n R hR hn h1 h2 hc hf
    have hc1 : Continuous f1 := continuous_iff_continuousAt.2 fun r => (h2 r).continuousAt
    have hae : ∀ᵐ r ∂volume, r ∈ Set.uIoc 0 R → f r ≠ 0 := by
      have : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ R := by
        simp [ae_iff, measure_singleton]
      filter_upwards [this] with r hr hm
      rw [Set.uIoc_of_le hR.le] at hm
      exact hf r ⟨hm.1, lt_of_le_of_ne hm.2 hr⟩
    constructor
    · have e1 : euler4 f f1 f2 n R = ∫ r in (0 : ℝ)..R, 3 / (2 * n) * (-(f2 r) * (1 - f1 r ^ 2)) := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with r hr hm
        have := hr hm
        have hp := pi_ne_zero
        field_simp
        ring
      have e2 : ∫ r in (0 : ℝ)..R, 3 / (2 * n) * (-(f2 r) * (1 - f1 r ^ 2)) =
          3 / (2 * n) * (-(f1 R - f1 R ^ 3 / 3)) - 3 / (2 * n) * (-(f1 0 - f1 0 ^ 3 / 3)) := by
        refine integral_eq_sub_of_hasDerivAt
          (f := fun r => 3 / (2 * n) * (-(f1 r - f1 r ^ 3 / 3))) (fun r _ => ?_) ?_
        · have := (((h2 r).sub (((h2 r).pow 3).div_const 3)).neg).const_mul (3 / (2 * n))
          refine this.congr_deriv ?_
          push_cast
          ring
        · exact (by fun_prop : Continuous fun r => 3 / (2 * n) * (-(f2 r) * (1 - f1 r ^ 2))).intervalIntegrable _ _
      rw [e1, e2]
      field_simp
      ring
    · have e1 : ∫ r in (0 : ℝ)..R, (-(f2 r) / f r) * (f r * (2 * π)) =
          ∫ r in (0 : ℝ)..R, -(f2 r) * (2 * π) := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with r hr hm
        have := hr hm
        field_simp
      have e2 : ∫ r in (0 : ℝ)..R, -(f2 r) * (2 * π) =
          -(f1 R) * (2 * π) - -(f1 0) * (2 * π) := by
        refine integral_eq_sub_of_hasDerivAt (f := fun r => -(f1 r) * (2 * π)) (fun r _ => ?_) ?_
        · exact ((h2 r).neg).mul_const (2 * π)
        · exact (by fun_prop : Continuous fun r => -(f2 r) * (2 * π)).intervalIntegrable _ _
      unfold euler2
      rw [e1, e2]
      have hp := pi_ne_zero
      field_simp
      ring
  have hs : ∀ (n R : ℝ), 0 < R → R ≤ π → n ≠ 0 →
      euler4 sin cos (fun r => -sin r) n R = 1 / (2 * n) * (2 - (3 * cos R - cos R ^ 3)) := by
    intro n R hR hR' hn
    have := (key sin cos (fun r => -sin r) n R hR hn hasDerivAt_sin hasDerivAt_cos
      (by fun_prop) (fun r hr => (sin_pos_of_pos_of_lt_pi hr.1 (lt_of_lt_of_le hr.2 hR')).ne')).1
    rw [this, cos_zero]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f f1 f2 n R hR hn h1 h2 hc hf
    obtain ⟨a, b⟩ := key f f1 f2 n R hR hn h1 h2 hc hf
    refine ⟨a, fun h0 hr => ?_, b, fun h0 hr => ?_⟩
    · rw [a, h0, hr]
      field_simp
      ring
    · rw [b, h0, hr, sub_zero]
  · intro n R
    simp [euler4]
  · intro n hn
    rw [hs n (π / 2) (by positivity) (by linarith [pi_pos]) hn, cos_pi_div_two]
    field_simp
    ring
  · rw [hs 1 π pi_pos le_rfl one_ne_zero, cos_pi]
    norm_num
  · intro n hn
    have h1 : (1 : ℝ) < n := by exact_mod_cast hn
    have h2 : 1 / (n : ℝ) < 1 := by rw [div_lt_one (by linarith)]; exact h1
    have h3 : 0 < 1 / (n : ℝ) := by positivity
    refine ⟨h2.ne, fun z hz => ?_⟩
    rw [hz] at h2 h3
    have a : (0 : ℤ) < z := by exact_mod_cast h3
    have b : z < 1 := by exact_mod_cast h2
    omega
