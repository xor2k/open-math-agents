import OMAStatements.S_mo_424284

theorem OMA.solution : type_of% @OMA.S_mo_424284.main := by
  intro f
  have h : ∀ m : ZMod 3, (∑ n : ZMod 3, f (m + n)) = ∑ k : ZMod 3, f k := by
    intro m
    exact Fintype.sum_equiv (Equiv.addLeft m) _ f (fun _ => rfl)
  simp_rw [← Finset.mul_sum, h, ← Finset.sum_mul, sq]
