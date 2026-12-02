import OMAStatements.S_mo_429443
import Mathlib

namespace OMA.H429443

lemma A : (UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ)).toTopologicalSpace
    = (inferInstance : UniformSpace ℝ).toTopologicalSpace := by
  rw [UniformSpace.toTopologicalSpace_comap]
  exact Real.isOpenEmbedding_exp.toIsInducing.eq_induced.symm

lemma B : UniformSpace.comap Real.exp (inferInstance : UniformSpace ℝ)
    ≠ (inferInstance : UniformSpace ℝ) := by
  intro h
  have hu : UniformContinuous Real.exp := by
    rw [uniformContinuous_iff_le_comap]
    exact le_of_eq h.symm
  rw [Metric.uniformContinuous_iff] at hu
  obtain ⟨δ, hδ, H⟩ := hu 1 one_pos
  have hx := H (a := Real.log (2/δ)) (b := Real.log (2/δ) + δ/2)
    (by rw [Real.dist_eq]; rw [abs_of_neg (by linarith)]; linarith)
  rw [Real.dist_eq, Real.exp_add, Real.exp_log (by positivity)] at hx
  have h1 := Real.add_one_le_exp (δ/2)
  have : (2/δ) * (δ/2) = 1 := by field_simp
  have h2 : 1 ≤ |2/δ - 2/δ * Real.exp (δ/2)| := by
    rw [abs_sub_comm, abs_of_nonneg (by nlinarith [show (0:ℝ) < 2/δ by positivity])]
    nlinarith [show (0:ℝ) < 2/δ by positivity]
  linarith

end OMA.H429443

theorem OMA.solution : type_of% @OMA.S_mo_429443.main := by
  intro ordinary exponential
  exact ⟨OMA.H429443.A, OMA.H429443.B⟩
