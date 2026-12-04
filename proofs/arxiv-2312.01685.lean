import OMAStatements.S_arxiv_2312_01685

open OMA.S_arxiv_2312_01685

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_01685.main := by
  intro H _ _ _ A μ hA hμ
  let B := A - μ⁻¹ • ContinuousLinearMap.id ℝ _
  have : CompleteSpace B.ker := B.isComplete_ker.completeSpace_coe
  change B.ker.starProjection = μ • B.ker.starProjection.comp A
  ext x : 1
  have hx : B x ∈ B.kerᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    have hy' : A y = μ⁻¹ • y := by
      change B y = 0 at hy
      exact sub_eq_zero.mp (show A y - μ⁻¹ • y = 0 from hy)
    change inner ℝ y (A x - μ⁻¹ • x) = 0
    rw [inner_sub_right, real_inner_smul_right]
    have hsym : inner ℝ (A y) x = inner ℝ y (A x) := hA y x
    rw [← hsym]
    rw [hy', real_inner_smul_left, sub_self]
  have hz : B.ker.starProjection (B x) = 0 := by
    rw [← Submodule.ker_starProjection B.ker] at hx
    exact hx
  change B.ker.starProjection (A x - μ⁻¹ • x) = 0 at hz
  rw [map_sub, map_smul] at hz
  change B.ker.starProjection x = μ • B.ker.starProjection (A x)
  rw [sub_eq_zero.mp hz, smul_smul, mul_inv_cancel₀ (ne_of_gt hμ), one_smul]
