import OMAStatements.S_mo_441973

open OMA.S_mo_441973

theorem OMA.solution : type_of% @OMA.S_mo_441973.main := by
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).pow 2
    change HasDerivAt (fun t : ℝ => t ^ 2) _ 0 at h
    simpa using h
  have hsub : HasDerivAt (fun t : ℝ => t - 1) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).sub_const 1
  refine ⟨by norm_num, ?_, ?_, ?_⟩
  · have h := (hasDerivAt_const (0 : ℝ) ((0 : ℝ) ^ 2)).sub (hsq.mul hsub)
    change HasDerivAt (fun x : ℝ => (0 : ℝ) ^ 2 - x ^ 2 * (x - 1)) _ 0 at h
    simpa using h
  · simpa using hsq.sub_const ((0 : ℝ) ^ 2 * (0 - 1))
  · intro x y
    ring
