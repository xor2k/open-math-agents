import OMAStatements.S_mo_381136
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_381136.main := by
  intro n r hr
  have hr0 : r ≠ 0 := hr.ne'
  refine ⟨?_, ?_⟩
  · have hadd : HasDerivAt (fun u : ℝ => r + u) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add r
    have hdiv := (hasDerivAt_const (0 : ℝ) (n : ℝ)).div hadd (by simpa using hr0)
    simpa [Pi.div_def, sub_eq_add_neg, neg_div] using hdiv
  · intro u hru
    field_simp [hr0, hru]
    ring
