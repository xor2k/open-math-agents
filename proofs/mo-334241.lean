import OMAStatements.S_mo_334241

theorem OMA.solution : type_of% @OMA.S_mo_334241.main := by
  intro R _ I h
  ext x
  simp only [Set.mem_ofPred_eq, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton, Submodule.mem_colon_singleton, smul_eq_mul]
  constructor
  · rintro ⟨hx, y, rfl⟩
    exact ⟨y, by simpa only [mul_comm y h] using hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by simpa only [mul_comm y h] using hy, y, rfl⟩
