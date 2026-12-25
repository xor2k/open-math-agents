import OMAStatements.S_mo_314438
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_314438.main := by
  intro n
  refine ⟨?_, ?_⟩
  · intro A hA
    have h : (A * A).trace = -∑ i, ∑ j, A i j ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h1 : A j i = -A i j := by
        have := congrFun (congrFun hA i) j
        simpa using this
      rw [h1]; ring
    have h0 : ∀ i, 0 ≤ ∑ j, A i j ^ 2 := fun i => Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [h]
    refine ⟨neg_nonpos.mpr (Finset.sum_nonneg fun i _ => h0 i), fun h2 => ?_⟩
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 i).mp (neg_eq_zero.mp h2)
    ext i j
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (A i j)).mp
      (h3 i (Finset.mem_univ i)) j (Finset.mem_univ j)
    simpa using h4
  · intro B hB
    refine ⟨!![0, 1; 0, 0], ?_, by simp [Matrix.trace_fin_two], ?_⟩
    · intro h
      have := congrFun (congrFun h 0) 1
      simp at this
    · have h := hB !![0, 1; 0, 0] !![1, 0; 0, -1] !![0, 1; 0, 0]
        (by simp [Matrix.trace_fin_two]) (by simp [Matrix.trace_fin_two])
        (by simp [Matrix.trace_fin_two])
      have e1 : (!![0, 1; 0, 0] * !![1, 0; 0, -1] - !![1, 0; 0, -1] * !![0, 1; 0, 0] :
          Matrix (Fin 2) (Fin 2) ℝ) = (-2 : ℝ) • !![0, 1; 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      have e2 : (!![1, 0; 0, -1] * !![0, 1; 0, 0] - !![0, 1; 0, 0] * !![1, 0; 0, -1] :
          Matrix (Fin 2) (Fin 2) ℝ) = (2 : ℝ) • !![0, 1; 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      rw [e1, e2, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at h
      linarith
