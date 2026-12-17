import OMAStatements.S_mo_232708

open Module LinearMap

theorem OMA.solution : type_of% @OMA.S_mo_232708.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ _ _ V _ _ B h symm pos neg
    constructor
    · apply eq_bot_iff.mpr
      intro x hx
      have hz := LinearMap.mem_ker.mp hx
      have ho : B h x = 0 := by rw [symm h x, hz]; rfl
      change x = 0
      by_contra hn
      have hl := neg x ho hn
      rw [hz, LinearMap.zero_apply] at hl
      exact lt_irrefl _ hl
    · intro v
      refine ⟨B h v / B h h, ?_⟩
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ pos.ne', sub_self]
  · intro K _ U V _ _ _ _ _ _ P A C L f g left right
    have hm : A.map L.toLinearMap = C := by
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        exact f x hx
      · intro y hy
        exact ⟨L.symm y, g y hy, L.apply_symm_apply y⟩
    refine ⟨(L.ofSubmodules A C hm).finrank_eq, ?_, ?_⟩
    · intro x hx h
      exact left x hx fun y hy => h (L y) (f y hy)
    · intro y hy h
      have hz := right (L.symm y) (g y hy) fun x hx => by
        rw [L.apply_symm_apply]
        exact h x hx
      simpa using congrArg L hz
  · intro K _ A B _ _ _ _ _ _ Φ
    have hr := Subspace.finrank_add_finrank_dualCoannihilator_eq (LinearMap.range Φ)
    rw [LinearMap.dualCoannihilator_range_eq_ker_flip] at hr
    have hq : finrank K (A ⧸ ker Φ) = finrank K (B ⧸ ker Φ.flip) := by
      rw [Φ.quotKerEquivRange.finrank_eq]
      exact Nat.add_right_cancel (hr.trans (ker Φ.flip).finrank_quotient_add_finrank.symm)
    refine ⟨hq, fun hd => ?_⟩
    have hk : finrank K (ker Φ) = finrank K (ker Φ.flip) := by
      apply Nat.add_left_cancel (n := finrank K (A ⧸ ker Φ))
      rw [Submodule.finrank_quotient_add_finrank, hq,
        Submodule.finrank_quotient_add_finrank, hd]
    rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero, hk]
