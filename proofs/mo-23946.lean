import OMAStatements.S_mo_23946

-- adapted from `ZonotopeFacets.dg` in SpectralSetProduct.isSpectral_right_of_product_two_dimensional.lean
theorem OMA.solution : type_of% @OMA.S_mo_23946.main := by
  intro x
  rw [mul_comm Real.pi x]
  constructor
  · intro hs
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
    exact ⟨n, mul_right_cancel₀ Real.pi_ne_zero hn⟩
  · rintro ⟨n, rfl⟩
    exact Real.sin_int_mul_pi n
