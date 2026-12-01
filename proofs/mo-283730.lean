import OMAStatements.S_mo_283730

theorem OMA.solution : type_of% @OMA.S_mo_283730.main := by
  constructor
  · intro E _ _ S hS c a b p hp hopt
    constructor
    · intro _ x hx _
      exact hopt x hx
    · intro hbp x hx hxb
      have hden : 0 < a p - a x := sub_pos.mpr (hxb.trans_lt hbp)
      let t := (b - a x) / (a p - a x)
      have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxb) hden.le
      have ht₁ : t ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
      refine ⟨t, ht₀, ht₁, hS hx hp (sub_nonneg.mpr ht₁) ht₀ (by ring), ?_, ?_⟩
      · have ht_mul : t * (a p - a x) = b - a x :=
          div_mul_cancel₀ _ hden.ne'
        simp only [map_add, map_smul, smul_eq_mul]
        calc
          (1 - t) * a x + t * a p = a x + t * (a p - a x) := by ring
          _ = b := by
            rw [ht_mul]
            ring
      · simp only [map_add, map_smul, smul_eq_mul]
        nlinarith [mul_nonneg ht₀ (sub_nonneg.mpr (hopt x hx))]
  · dsimp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num
    · intro x hx
      rcases hx with ⟨_, hx₁, _, hx₂⟩
      linarith
    · norm_num
    · norm_num
    · norm_num
    · intro x hx
      have hx₂ : x.2 = 1 - x.1 := by linarith
      rw [hx₂]
      nlinarith [sq_nonneg (x.1 - 1 / 2)]
    · refine ⟨(1, 0), ?_⟩
      norm_num
