import OMAStatements.S_mo_364927

open scoped NumberField

theorem OMA.solution : type_of% @OMA.S_mo_364927.main := by
  intro K _ _ a
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · refine Or.inr ⟨Ideal.span {a}, h, ?_, Ideal.subset_span rfl, ?_⟩
      · simp [ha]
      · exact (Ideal.absNorm_span_singleton a).symm
  · rintro (rfl | ⟨P, hP, hPbot, haP, hnorm⟩)
    · rw [Set.singleton_zero, Ideal.span_zero]
      exact Ideal.isPrime_bot
    · have hle : Ideal.span {a} ≤ P := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haP)
      obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.mpr hle
      have hmul : Ideal.absNorm (Ideal.span {a}) = Ideal.absNorm P * Ideal.absNorm Q := by
        rw [hQ, map_mul]
      have hpos : 0 < Ideal.absNorm P :=
        Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hPbot)
      have hQ1 : Ideal.absNorm Q = 1 := by
        have h1 : Ideal.absNorm P * 1 = Ideal.absNorm P * Ideal.absNorm Q := by
          rw [mul_one, ← hmul, Ideal.absNorm_span_singleton, hnorm]
        exact (Nat.mul_left_cancel hpos h1).symm
      have hQtop : Q = ⊤ := Ideal.absNorm_eq_one_iff.mp hQ1
      rw [hQ, hQtop, Ideal.mul_top]
      exact hP
