import OMAStatements.S_mo_444974

open OMA.S_mo_444974

theorem OMA.solution : type_of% @OMA.S_mo_444974.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K L _ _ _ _ v h
    obtain ⟨x, y, hx, _, hxy⟩ := h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (v y) hx
    exact (hxy n).not_gt hn
  · intro K _ _ _
    refine ⟨⟨abs_nonneg, fun x => abs_eq_zero, abs_one, abs_mul, abs_add_le⟩, ?_⟩
    intro h
    have h₁ := h (1 : K) 1
    rw [abs_of_pos (add_pos zero_lt_one zero_lt_one), abs_one, max_self] at h₁
    exact (lt_add_of_pos_right (1 : K) zero_lt_one).not_ge h₁
  · -- Every standard real is strictly below the infinite hyperreal ω.
    have htwo : (1 : Hyperreal) < 2 := one_lt_two
    have homega : (1 : Hyperreal) < Hyperreal.omega := Hyperreal.coe_lt_omega 1
    refine ⟨2, Hyperreal.omega, ?_⟩
    rw [abs_of_pos (zero_lt_one.trans htwo), Hyperreal.abs_omega]
    refine ⟨htwo, homega, fun n => ?_⟩
    change (Hyperreal.coeRingHom (2 : ℝ)) ^ n < Hyperreal.omega
    rw [← map_pow]
    exact Hyperreal.coe_lt_omega ((2 : ℝ) ^ n)
