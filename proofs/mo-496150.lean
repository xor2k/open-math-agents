import OMAStatements.S_mo_496150

theorem OMA.solution : type_of% @OMA.S_mo_496150.main := by
  intro G _ v hv_mul hv_inv hv_pow p hp a n c
  let k := -(a + n)
  change v c = k ↔ ∃ u : G, v u = 0 ∧ c = p ^ k * u
  have hpk : v (p ^ k) = k := by rw [hv_pow, hp, mul_one]
  constructor
  · intro hc
    refine ⟨(p ^ k)⁻¹ * c, ?_, (mul_inv_cancel_left (p ^ k) c).symm⟩
    rw [hv_mul, hv_inv, hpk, hc, neg_add_cancel]
  · rintro ⟨u, hu, rfl⟩
    rw [hv_mul, hpk, hu, add_zero]
