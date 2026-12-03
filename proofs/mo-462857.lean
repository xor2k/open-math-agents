import OMAStatements.S_mo_462857

open OMA.S_mo_462857

theorem OMA.solution : type_of% @OMA.S_mo_462857.main := by
  classical
  intro n Ω instFintype instDecidableEq alpha weights labels law
  unfold IsCRPDiscoveryLaw at law
  unfold expectedArrivalTimeSum arrivalTimeSum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← law.2.2.2 i, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω hω
  by_cases h : IsNewSpecies (labels ω) i
  · simp [h, mul_comm]
  · simp [h]
