import OMAStatements.S_mo_235223

open MeasureTheory
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_235223.main := by
  intro n d
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 (1 / 2)
  have hsub : Set.pi Set.univ (fun _ : Fin n => B) ⊆ OMA.S_mo_235223.config n d := by
    intro x hx
    have hx' : ∀ i, ‖x i‖ < 1 / 2 := by
      intro i
      simpa [B, Metric.mem_ball, dist_zero_right] using hx i (Set.mem_univ i)
    refine ⟨fun i => lt_trans (hx' i) (by norm_num), fun i j => ?_⟩
    calc
      ‖x i - x j‖ ≤ ‖x i‖ + ‖x j‖ := norm_sub_le _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add (hx' i) (hx' j)
      _ = 1 := by norm_num
  have hvol_pi : volume (Set.pi Set.univ (fun _ : Fin n => B)) = volume B ^ n := by
    rw [MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    simp
  have h1 : volume B ^ n ≤ volume (OMA.S_mo_235223.config n d) := by
    rw [← hvol_pi]
    exact measure_mono hsub
  refine ⟨h1, ?_⟩
  have hscale :
      (1 / 2 : ENNReal) ^ d * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤ volume B := by
    have hball : B = (1 / 2 : ℝ) • Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [smul_ball (by norm_num) (0 : EuclideanSpace ℝ (Fin d)) 1]
      simp [B, smul_zero]
    rw [hball, MeasureTheory.Measure.addHaar_smul]
    simp only [finrank_euclideanSpace_fin, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ d)]
    rw [ENNReal.ofReal_pow (by norm_num)]
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (1 / 2 : ENNReal) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    rw [hhalf]
  calc
    (1 / 2 : ENNReal) ^ (n * d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ^ n
        = ((1 / 2 : ENNReal) ^ d * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ n := by
          rw [mul_pow, ← pow_mul, mul_comm d n]
    _ ≤ volume B ^ n := pow_le_pow_left' hscale n
    _ ≤ volume (OMA.S_mo_235223.config n d) := h1
