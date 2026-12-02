import OMAStatements.S_mo_35928

theorem OMA.solution : type_of% @OMA.S_mo_35928.main := by
  intro x y hx hy
  have hsum : 0 < x + y := add_pos hx hy
  refine ⟨div_pos (mul_pos (mul_pos (by norm_num) hx) hy) hsum, ?_, ?_⟩
  · -- adapted from `real_amgm_step` in proofs/mo-475220.lean
    rw [div_le_iff₀ hsum]
    nlinarith only [sq_nonneg (x - y)]
  · rw [div_eq_iff hsum.ne']
    constructor
    · intro h
      have hsq : (x - y) ^ 2 = 0 := by nlinarith only [h]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · rintro rfl
      ring
