import OMAStatements.S_mo_225402

open OMA.S_mo_225402

theorem OMA.solution : type_of% @OMA.S_mo_225402.main := by
  intro n hn a b s k
  simp only [ZMod.dft_apply, correlation, smul_eq_mul, mul_neg, neg_neg]
  conv_lhs =>
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  -- Translate the output index by the signed input index.
  refine Fintype.sum_equiv (Equiv.addRight (signedIndex s y)) _ _ fun x => ?_
  have h : -(x * k) = y * signedIndex s k + -((x + signedIndex s y) * k) := by
    cases s <;> simp [signedIndex] <;> ring
  simp only [Equiv.coe_addRight]
  rw [h, AddChar.map_add_eq_mul]
  ac_rfl
