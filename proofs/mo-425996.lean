import OMAStatements.S_mo_425996

open scoped BigOperators in
theorem OMA.solution : type_of% @OMA.S_mo_425996.main := by
  intro A _ _ χ f hχ t
  rw [Finset.mul_sum]
  calc
    _ = ∑ k, χ (k + t) * f (k + t) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← mul_assoc, ← hχ t k, add_comm t k]
    _ = _ := Equiv.sum_comp (Equiv.addRight t) (fun k => χ k * f k)
