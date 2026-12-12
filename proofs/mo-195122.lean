import OMAStatements.S_mo_195122

theorem OMA.solution : type_of% @OMA.S_mo_195122.main := by
  constructor
  · intro a c u u' u'' hu hu'
    have hpow (z : ℝ) (hz : z > 0) :
        HasDerivAt (fun t => t ^ (1 - c)) ((1 - c) * z ^ (-c)) z := by
      simpa only [show 1 - c - 1 = -c by ring] using
        (Real.hasDerivAt_rpow_const (p := 1 - c) (Or.inl hz.ne'))
    refine ⟨fun t => (1 - c) * t ^ (-c) * u t + t ^ (1 - c) * u' t,
      fun t => ((1 - c) * (-c * t ^ (-c - 1)) * u t + (1 - c) * t ^ (-c) * u' t) +
        ((1 - c) * t ^ (-c) * u' t + t ^ (1 - c) * u'' t), ?_, ?_, ?_⟩
    · intro z hz
      exact (hpow z hz).mul (hu z hz)
    · intro z hz
      have h := Real.hasDerivAt_rpow_const (p := -c) (Or.inl hz.ne')
      exact ((h.const_mul (1 - c)).mul (hu z hz)).add ((hpow z hz).mul (hu' z hz))
    · intro z hz
      have hr (p : ℝ) : z ^ p = z ^ (p - 1) * z := by
        rw [← Real.rpow_add_one hz.ne', sub_add_cancel]
      have h₁ : z ^ (1 - c) = z ^ (-c) * z := by
        simpa only [show 1 - c - 1 = -c by ring] using hr (1 - c)
      dsimp only
      rw [h₁, hr (-c)]
      ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_195122.paramMatrix, Matrix.mul_apply, Fin.sum_univ_three]
