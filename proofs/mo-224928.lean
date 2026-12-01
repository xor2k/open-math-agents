import OMAStatements.S_mo_224928

open Matrix OMA.S_mo_224928

theorem OMA.solution : type_of% @OMA.S_mo_224928.main := by
  let A : M := !![Complex.I, 0; 0, -Complex.I]
  let R : M := !![((3 / 5 : ℝ) : ℂ), ((4 / 5 : ℝ) : ℂ);
    -((4 / 5 : ℝ) : ℂ), ((3 / 5 : ℝ) : ℂ)]
  have hAA : A * A.conjTranspose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.I_mul_I]
  let U : G := ⟨A, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff,
      Matrix.star_eq_conjTranspose]
    exact ⟨hAA, by simp [A, Matrix.det_fin_two_of, Complex.I_mul_I]⟩⟩
  let V : G := ⟨R, by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff,
      Matrix.star_eq_conjTranspose]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        norm_num [R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_fin_two,
          Matrix.conjTranspose_apply, Complex.conj_ofNat, Complex.mul_re, Complex.mul_im,
          Complex.div_re, Complex.div_im, Complex.normSq_apply]
    · apply Complex.ext <;>
        norm_num [R, Matrix.det_fin_two_of, Complex.mul_re, Complex.mul_im]⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.conjTranspose_apply]
  · simp [A, Matrix.trace_fin_two_of]
  · intro hc
    have hU : generator A U = 0 := by
      change A * A * A.conjTranspose - A = 0
      rw [Matrix.mul_assoc, hAA, mul_one, sub_self]
    have h := hc U V
    rw [hU, mul_zero, zero_mul, zero_add] at h
    change (A * R) * A * (A * R).conjTranspose - A = R * A * R.conjTranspose - A at h
    -- The upper-right entries have imaginary parts 24/25 and -24/25.
    have entry := congrArg (fun B : M => (B 0 1).im) h
    norm_num [A, R, Matrix.conjTranspose_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, -Matrix.cons_mul, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] at entry
