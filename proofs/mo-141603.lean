import OMAStatements.S_mo_141603

open OMA.S_mo_141603

theorem OMA.solution : type_of% @OMA.S_mo_141603.main := by
  refine ⟨?_, ?_, ?_, zero_ne_one⟩
  · unfold F
    fun_prop
  · simp [F]
  · have h : Complex.sin (2 * (Real.pi : ℂ)) = 0 := by
      calc
        Complex.sin (2 * (Real.pi : ℂ)) =
            (↑(Real.sin (2 * Real.pi)) : ℂ) := by
              rw [Complex.ofReal_sin, Complex.ofReal_mul] <;> norm_num
        _ = 0 := by simp [Real.sin_two_pi]
    simp [F, h]
