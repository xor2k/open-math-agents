import OMAStatements.S_mo_110910

open OMA.S_mo_110910

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_110910.main) := by
  intro hmain
  let R := MonoidAlgebra ℤ_[2] Unit
  let φ : R →+* ℚ_[2] :=
    (MonoidAlgebra.lift ℤ_[2] ℚ_[2] Unit (1 : Unit →* ℚ_[2])).toRingHom
  letI : Module R ℚ_[2] := Module.compHom _ φ
  have hdec : Decomposable R (ℚ_[2] × ℚ_[2]) := by
    refine ⟨_, _, ?_, ?_, LinearMap.isCompl_range_inl_inr⟩
    · intro h
      simpa using LinearMap.congr_fun (LinearMap.range_eq_bot.mp h) 1
    · intro h
      simpa using LinearMap.congr_fun (LinearMap.range_eq_bot.mp h) 1
  obtain ⟨k, _, U, V, hU, _, _⟩ := (hmain 2 Unit (ℚ_[2] × ℚ_[2])).1.mp hdec
  have htop : pPowerSubmodule R (ℚ_[2] × ℚ_[2]) 2 k = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro x
    have hn : ((2 ^ k : ℕ) : ℚ_[2]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (pow_ne_zero k (by decide))
    refine ⟨((2 ^ k : ℕ) : ℚ_[2])⁻¹ • x, ?_⟩
    rw [LinearMap.smul_apply, LinearMap.id_apply, ← Nat.cast_smul_eq_nsmul ℚ_[2],
      smul_inv_smul₀ hn]
  apply hU
  rw [Submodule.eq_bot_iff]
  intro q _
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.Quotient.mk_eq_zero, htop]
  trivial
