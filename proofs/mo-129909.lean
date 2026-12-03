import OMAStatements.S_mo_129909
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_129909.main := by
  intro R _ k m v j
  refine ⟨?_, ?_⟩
  · have key : OMA.S_mo_129909.detVec v j = ∑ r : Fin (k+1),
        ((-1:R)^(r:ℕ) * Matrix.det (Matrix.of fun (a : Fin k) (c : Fin k) => v (r.succAbove a) (j c))) • v r := by
      funext i
      unfold OMA.S_mo_129909.detVec
      rw [Matrix.det_succ_column_zero]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      have : (Matrix.of fun r c => v r ((Fin.cons i j : Fin (k + 1) → Fin m) c)).submatrix r.succAbove Fin.succ
          = Matrix.of fun (a : Fin k) (c : Fin k) => v (r.succAbove a) (j c) := by
        ext a c; simp
      rw [this]
      simp
      ring
    rw [key]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · intro l
    unfold OMA.S_mo_129909.detVec
    apply Matrix.det_zero_of_column_eq (i := 0) (j := l.succ) (Fin.succ_ne_zero l).symm
    intro r
    simp
