import OMAStatements.S_mo_352172

open OMA.S_mo_352172

theorem OMA.solution : type_of% @OMA.S_mo_352172.main := by
  intro t x
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h :=
      (hasDerivAt_const t (x ^ 3)).sub
        (((hasDerivAt_id t).const_mul (3 : ℝ)).mul_const x)
    change HasDerivAt (fun z : ℝ => x ^ 3 - 3 * z * x) _ t at h
    convert h using 1 <;> norm_num <;> ring
  · have h :=
      ((hasDerivAt_id x).pow 3).sub
        ((hasDerivAt_id x).const_mul (3 * t))
    change HasDerivAt (fun z : ℝ => z ^ 3 - 3 * t * z) _ x at h
    convert h using 1 <;> norm_num <;> ring
  · have h :=
      (((hasDerivAt_id x).pow 2).const_mul (3 : ℝ)).sub
        (hasDerivAt_const x (3 * t))
    change HasDerivAt (fun z : ℝ => 3 * z ^ 2 - 3 * t) _ x at h
    convert h using 1 <;> norm_num <;> ring
  · ring
