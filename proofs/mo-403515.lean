import OMAStatements.S_mo_403515

theorem OMA.solution : type_of% @OMA.S_mo_403515.main := by
  constructor
  · intro G A _ a
    refine ⟨{
      toFun := fun F => ⟨fun x => F (Quotient.mk _ x), ?_⟩
      invFun := fun f => Quotient.lift f.1 ?_
      left_inv := ?_
      right_inv := ?_
    }, fun _ _ => rfl⟩
    · intro n x
      apply congrArg F
      symm
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using Subgroup.zpow_mem_zpowers a n
    · intro x y hxy
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (QuotientGroup.rightRel_apply.mp hxy)
      have hy : a ^ n * x = y := by
        rw [hn, mul_assoc, inv_mul_cancel, mul_one]
      simpa only [hy] using (f.2 n x).symm
    · intro F
      funext q
      exact Quotient.inductionOn q (fun _ => rfl)
    · intro f
      exact Subtype.ext rfl
  · intro ω hω f
    constructor
    · intro h t
      calc
        f ⟨Real.exp (t + Real.log ω), Real.exp_pos _⟩ =
            f ⟨ω ^ (1 : ℤ) * Real.exp t, mul_pos (zpow_pos hω 1) (Real.exp_pos t)⟩ := by
              apply congrArg f
              apply Subtype.ext
              change Real.exp (t + Real.log ω) = ω ^ (1 : ℤ) * Real.exp t
              rw [Real.exp_add, Real.exp_log hω, zpow_one, mul_comm]
        _ = f ⟨Real.exp t, Real.exp_pos t⟩ := h 1 ⟨Real.exp t, Real.exp_pos t⟩
    · intro h n x
      calc
        f ⟨ω ^ n * x.1, mul_pos (zpow_pos hω n) x.2⟩ =
            f ⟨Real.exp (Real.log x.1 + (n : ℝ) * Real.log ω), Real.exp_pos _⟩ := by
              apply congrArg f
              apply Subtype.ext
              change ω ^ n * x.1 = Real.exp (Real.log x.1 + (n : ℝ) * Real.log ω)
              rw [← Real.log_zpow, Real.exp_add, Real.exp_log x.2,
                Real.exp_log (zpow_pos hω n), mul_comm]
        _ = f ⟨Real.exp (Real.log x.1), Real.exp_pos _⟩ := h.int_mul n (Real.log x.1)
        _ = f x := congrArg f (Subtype.ext (Real.exp_log x.2))
