import OMAStatements.S_mo_22395

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_22395.main := by
  refine ⟨?_, ?_⟩
  · intro P hP hne hmin
    obtain ⟨f, hfP, hf⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hP hne
    refine ⟨f, hf, ?_⟩
    have hprime : (Ideal.span {f} : Ideal ℤ[X]).IsPrime :=
      (Ideal.span_singleton_prime hf.ne_zero).mpr hf
    have hbot : (Ideal.span {f} : Ideal ℤ[X]) ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact hf.ne_zero
    have hle : (Ideal.span {f} : Ideal ℤ[X]) ≤ P :=
      (Ideal.span_singleton_le_iff_mem P).mpr hfP
    exact (hmin _ hprime hbot hle).symm
  · intro K _ _
    have : Finite (ClassGroup (NumberField.RingOfIntegers K)) := inferInstance
    refine ⟨inferInstance, ?_⟩
    intro c
    exact pow_card_eq_one'
