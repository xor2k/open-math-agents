import OMAStatements.S_mo_36260

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_36260.main := by
  intro p n m hp Q
  have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [Finset.sum_comm]
  simp_rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card,
    Nat.cast_ite, Nat.cast_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← Fintype.card_subtype, mul_div_cancel_right₀ _ hp₀]
