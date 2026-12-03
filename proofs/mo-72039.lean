import OMAStatements.S_mo_72039

theorem OMA.solution : type_of% @OMA.S_mo_72039.main := by
  intro t z u ht hz h
  have hden : z - (1 - u) / t ≠ 0 := by
    intro h0
    rw [h0, inv_zero, neg_zero] at h
    exact ht h
  have h1 : t * (z - (1 - u) / t) = -1 := by
    calc
      t * (z - (1 - u) / t) = -(z - (1 - u) / t)⁻¹ * (z - (1 - u) / t) := by
        conv_lhs => arg 1; rw [h]
      _ = -((z - (1 - u) / t)⁻¹ * (z - (1 - u) / t)) := by ring
      _ = -1 := by rw [inv_mul_cancel₀ hden]
  have h2 : t * z = -u := by
    have h1' : t * z - (1 - u) = -1 := by
      calc
        t * z - (1 - u) = t * (z - (1 - u) / t) := by field_simp [ht]
        _ = -1 := h1
    linear_combination h1'
  rw [eq_div_iff hz]
  calc
    t ^ 2 * z = t * (t * z) := by ring
    _ = t * (-u) := by rw [h2]
    _ = -(t * u) := by ring
