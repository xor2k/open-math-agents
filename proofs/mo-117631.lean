import OMAStatements.S_mo_117631

theorem OMA.solution : type_of% @OMA.S_mo_117631.main := by
  constructor
  · intro G K M _ _ _ Φ heq hinj g κ
    rw [← heq, hinj.eq_iff]
  · intro G V _ _ _ _ _ _ C hC hstable κ hκ
    constructor
    · rw [Finset.smul_sum]
      refine hC.sum_mem (w := fun _ : G => (Fintype.card G : ℝ)⁻¹)
        (z := fun g : G => g • κ) (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
        ?_ (fun g _ => hstable g κ hκ)
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    · intro h
      rw [smul_comm h, Finset.smul_sum]
      simp only [← mul_smul]
      exact congrArg (fun v : V => (Fintype.card G : ℝ)⁻¹ • v)
        (Equiv.sum_comp (Equiv.mulLeft h) (fun g : G => g • κ))
