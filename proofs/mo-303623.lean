import OMAStatements.S_mo_303623

open OMA.S_mo_303623

private lemma normSq_units_pos (z : ℂˣ) : 0 < Complex.normSq (z : ℂ) :=
  Complex.normSq_pos.mpr z.ne_zero

theorem OMA.solution : type_of% @OMA.S_mo_303623.main := by
  intro a b c z
  rcases a with ⟨ba, za⟩
  rcases b with ⟨bb, zb⟩
  rcases c with ⟨bc, zc⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases ba <;> cases bb <;> cases bc <;> apply Prod.ext <;>
      first | rfl | (apply Units.ext; simp [WRmul, mul_assoc, mul_neg, neg_mul])
  · cases ba <;> apply Prod.ext <;> first | rfl | (apply Units.ext; simp [WRmul, WRone])
  · cases ba <;> apply Prod.ext <;> first | rfl | (apply Units.ext; simp [WRmul, WRone])
  · cases ba <;> apply Prod.ext <;> first | rfl | (apply Units.ext; simp [WRmul, WRinv, WRone])
  · cases ba <;> apply Prod.ext <;> first | rfl | (apply Units.ext; simp [WRmul, WRinv, WRone])
  · apply Prod.ext <;> first | rfl | (apply Units.ext; simp [WRmul, jElem])
  · apply Prod.ext <;> first | rfl | (apply Units.ext; simp [WRmul, WRinv, jElem])
  · cases ba <;> cases bb <;>
      simp [phi, WRmul, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_conj, mul_neg, neg_mul]
  · cases ba <;> simp [phi] <;> exact (normSq_units_pos za).ne'
  · intro r hr
    by_cases hpos : 0 < r
    · let u : ℂ := Real.sqrt r
      have hu : u ≠ 0 := by
        simp [u, (Real.sqrt_pos.mpr hpos).ne']
      refine ⟨(false, Units.mk0 u hu), ?_⟩
      simp [phi, u, Complex.normSq_ofReal, Real.mul_self_sqrt hpos.le]
    · have hneg : 0 < -r := by linarith [lt_of_le_of_ne (not_lt.mp hpos) hr]
      let u : ℂ := Real.sqrt (-r)
      have hu : u ≠ 0 := by
        simp [u, (Real.sqrt_pos.mpr hneg).ne']
      refine ⟨(true, Units.mk0 u hu), ?_⟩
      simp [phi, u, Complex.normSq_ofReal, Real.mul_self_sqrt hneg.le]
  · cases ba
    · simp [phi]
    · simp [phi]
      linarith [normSq_units_pos za]
