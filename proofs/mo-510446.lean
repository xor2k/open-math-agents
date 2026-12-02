import OMAStatements.S_mo_510446
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510446.main := by
  intro U hU
  have h := (Matrix.mem_unitaryGroup_iff).mp hU
  have e : ∀ i k : Fin 3, ∑ j : Fin 3, U i j * star (U k j) = if i = k then 1 else 0 := by
    intro i k
    have := congrFun (congrFun h i) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have e00 := e 0 0
  have e01 := e 0 1
  have e10 := e 1 0
  have e11 := e 1 1
  simp only [Fin.sum_univ_three] at e00 e01 e10 e11
  simp at e00 e01 e10 e11
  by_cases hz : U 0 2 = 0 ∧ U 1 2 = 0
  · refine ⟨![1, 0], ?_, ?_⟩
    · intro hv; have := congrFun hv 0; simp at this
    · funext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, OMA.S_mo_510446.trunc, Matrix.mul_apply,
          Matrix.conjTranspose_apply, hz.1, hz.2]
      · simp only [hz.1, hz.2, map_zero, mul_zero, add_zero] at e00; linear_combination e00
      · simp only [hz.1, hz.2, map_zero, mul_zero, add_zero] at e10; linear_combination e10
  · refine ⟨![(starRingEnd ℂ) (U 1 2), -(starRingEnd ℂ) (U 0 2)], ?_, ?_⟩
    · intro hv; apply hz
      have a := congrFun hv 0; have b := congrFun hv 1
      simp at a b; exact ⟨b, a⟩
    · funext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, OMA.S_mo_510446.trunc, Matrix.mul_apply,
          Matrix.conjTranspose_apply]
      · linear_combination (starRingEnd ℂ) (U 1 2) * e00 - (starRingEnd ℂ) (U 0 2) * e01
      · linear_combination (starRingEnd ℂ) (U 1 2) * e10 - (starRingEnd ℂ) (U 0 2) * e11
