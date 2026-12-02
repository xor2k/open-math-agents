import OMAStatements.S_mo_412537
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

namespace OMA.S_mo_412537

open Matrix

private theorem exists_normal (x : Fin 3 → ℝ) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ v ⬝ᵥ x = 0 := by
  by_cases h : x 0 = 0 ∧ x 1 = 0
  · refine ⟨![1, 0, 0], ?_, ?_⟩
    · intro hv
      simpa using congrFun hv 0
    · simp [dotProduct, Fin.sum_univ_three, h.1]
  · refine ⟨![-x 1, x 0, 0], ?_, ?_⟩
    · intro hv
      apply h
      exact ⟨by simpa using congrFun hv 1, by simpa using congrFun hv 0⟩
    · simp [dotProduct, Fin.sum_univ_three]
      ring

private theorem exists_reflection (x : Fin 3 → ℝ) :
    ∃ R : Matrix (Fin 3) (Fin 3) ℝ,
      R ∈ orthogonalGroup (Fin 3) ℝ ∧ R.det = -1 ∧ R.mulVec x = x := by
  obtain ⟨v, hv, hvx⟩ := exists_normal x
  have hd : v ⬝ᵥ v ≠ 0 := fun h => hv (dotProduct_self_eq_zero.mp h)
  let c : ℝ := -2 / (v ⬝ᵥ v)
  let u := c • v
  have huv : u ⬝ᵥ v = -2 := by
    change (c • v) ⬝ᵥ v = -2
    rw [smul_dotProduct, smul_eq_mul]
    exact div_mul_cancel₀ _ hd
  let P := vecMulVec v u
  have hPt : Pᵀ = P := by
    simp [P, u, transpose_vecMulVec]
  have hPP : P * P = -(P + P) := by
    change vecMulVec v u * vecMulVec v u = -(vecMulVec v u + vecMulVec v u)
    rw [vecMulVec_mul_vecMulVec, huv, vecMulVec_smul, neg_smul, two_smul]
  refine ⟨1 + P, ?_, ?_, ?_⟩
  · rw [mem_orthogonalGroup_iff, transpose_add, transpose_one, hPt]
    simp only [add_mul, mul_add, one_mul, mul_one, hPP]
    abel
  · change (1 + vecMulVec v u).det = -1
    rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow, huv]
    norm_num
  · have hux : u ⬝ᵥ x = 0 := by
      simp [u, smul_dotProduct, hvx]
    simp [add_mulVec, P, vecMulVec_mulVec, hux]

end OMA.S_mo_412537

open Matrix OMA.S_mo_412537

theorem OMA.solution : type_of% @OMA.S_mo_412537.main := by
  intro S hS A hA x hx
  have hdet : A.det * A.det = 1 := by
    have h := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin 3) ℝ).mp hA)
    simpa only [det_mul, det_transpose, det_one] using h
  rcases mul_self_eq_one_iff.mp hdet with hA₁ | hAneg
  · exact hS A (mem_specialOrthogonalGroup_iff.mpr ⟨hA, hA₁⟩) x hx
  · obtain ⟨R, hR, hRdet, hRx⟩ := exists_reflection x
    have hAR : A * R ∈ specialOrthogonalGroup (Fin 3) ℝ := by
      refine mem_specialOrthogonalGroup_iff.mpr ⟨(orthogonalGroup (Fin 3) ℝ).mul_mem hA hR, ?_⟩
      rw [det_mul, hAneg, hRdet]
      norm_num
    simpa only [← mulVec_mulVec, hRx] using hS (A * R) hAR x hx
