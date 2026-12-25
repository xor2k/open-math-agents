import OMAStatements.S_mo_49402

open OMA.S_mo_49402

theorem OMA.solution : type_of% @OMA.S_mo_49402.main := by
  intro n S _ I J
  have hmul : ∀ A B : MatN n S, hasEntriesIn I A → hasEntriesIn J B →
      hasEntriesIn (I * J) (A * B) := by
    intro A B hA hB i j
    simp only [Matrix.mul_apply]
    exact Submodule.sum_mem _ fun k _ => Ideal.mul_mem_mul (hA i k) (hB k j)
  refine ⟨hmul, ?_, ?_⟩
  · intro A B hA hB
    have hcomm : (1 + A) * (1 + B) - (1 + B) * (1 + A) = A * B - B * A := by
      noncomm_ring
    refine ⟨hcomm, ?_⟩
    rw [hcomm]
    intro i j
    have h1 : (A * B) i j ∈ I * J := hmul A B hA hB i j
    have h2 : (B * A) i j ∈ I * J := by
      rw [mul_comm I J]
      simp only [Matrix.mul_apply]
      exact Submodule.sum_mem _ fun k _ => Ideal.mul_mem_mul (hB i k) (hA k j)
    exact Submodule.sub_mem _ h1 h2
  · intro hI2
    have hzero : ∀ A B : MatN n S, hasEntriesIn I A → hasEntriesIn I B → A * B = 0 := by
      intro A B hA hB
      ext i j
      have hmem : (A * B) i j ∈ I * I := by
        simp only [Matrix.mul_apply]
        exact Submodule.sum_mem _ fun k _ => Ideal.mul_mem_mul (hA i k) (hB k j)
      rw [hI2] at hmem
      exact hmem
    refine ⟨?_, ?_, ?_⟩
    · intro A B hA hB
      have hAB : A * B = 0 := hzero A B hA hB
      have hBA : B * A = 0 := hzero B A hB hA
      constructor
      · calc (1 + A) * (1 + B) = 1 + (A + B) + A * B := by noncomm_ring
          _ = 1 + (A + B) := by rw [hAB, add_zero]
      · calc (1 + A) * (1 + B) = 1 + (A + B) + A * B := by noncomm_ring
          _ = 1 + (A + B) := by rw [hAB, add_zero]
          _ = 1 + (B + A) + B * A := by rw [hBA, add_zero, add_comm A B]
          _ = (1 + B) * (1 + A) := by noncomm_ring
    · intro A hA
      have hAA : A * A = 0 := hzero A A hA hA
      constructor
      · calc (1 + A) * (1 - A) = 1 - A * A := by noncomm_ring
          _ = 1 := by rw [hAA, sub_zero]
      · calc (1 - A) * (1 + A) = 1 - A * A := by noncomm_ring
          _ = 1 := by rw [hAA, sub_zero]
    · intro g A
      calc (g : MatN n S) * (1 + A) * (↑g⁻¹ : MatN n S)
          = (g : MatN n S) * (↑g⁻¹ : MatN n S) + (g : MatN n S) * A * (↑g⁻¹ : MatN n S) := by
            noncomm_ring
        _ = 1 + (g : MatN n S) * A * (↑g⁻¹ : MatN n S) := by simp
