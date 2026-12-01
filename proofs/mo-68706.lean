import OMAStatements.S_mo_68706

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_68706.main := by
  constructor
  · intro R S _ _ _ _ x hx
    -- A singly generated algebra is a quotient of the polynomial ring.
    rw [← Polynomial.ringKrullDim_of_isNoetherianRing]
    exact ringKrullDim_le_of_surjective (aeval x).toRingHom hx
  · intro R _ _ _
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
    let f := algebraMap R (FractionRing R)
    have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
    have hπ₀ : f π ≠ 0 := (map_ne_zero_iff f hf).2 hπ.ne_zero
    refine ⟨(f π)⁻¹, hf, ?_, ?_, ?_, ringKrullDim_eq_zero_of_field _,
      IsDiscreteValuationRing.ringKrullDim_eq_one R⟩
    · intro z
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R z
      -- Every nonzero denominator is a unit times a power of the uniformizer.
      obtain ⟨n, u, rfl⟩ :=
        IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (mem_nonZeroDivisors_iff_ne_zero.mp hb) hπ
      refine ⟨C (a * ↑u⁻¹) * X ^ n, ?_⟩
      rw [map_mul, aeval_C, aeval_X_pow]
      change f (a * ↑u⁻¹) * (f π)⁻¹ ^ n = f a / f (↑u * π ^ n)
      have hu : f (↑u⁻¹) = (f ↑u)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← map_mul, Units.inv_mul, map_one]
      rw [map_mul, hu, div_eq_mul_inv, map_mul, map_pow, mul_inv, ← inv_pow, mul_assoc]
    · refine ⟨C π * X - 1, ?_, ?_⟩
      · intro h
        simpa [coeff_sub] using congrArg (fun p : R[X] => p.coeff 0) h
      · simp [f, hπ₀]
    · intro hx
      -- adapted from `principal_of_colon` in AuslanderReiten.auslander_reiten.variants.normal.lean
      obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hx
      have ha' : f a = (f π)⁻¹ := ha
      apply hπ.not_isUnit
      refine isUnit_of_dvd_one ⟨a, ?_⟩
      apply hf
      rw [map_one, map_mul, ha', mul_inv_cancel₀ hπ₀]
