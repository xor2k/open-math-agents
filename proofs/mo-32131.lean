import OMAStatements.S_mo_32131

open OMA.S_mo_32131 (Series zeta)
open MvPowerSeries

private theorem exists_zeta_square_root :
    ∃ f : Series, constantCoeff f = 1 ∧ f ^ 2 = zeta := by
  have hz : constantCoeff (zeta - 1) = 0 := by
    rw [map_sub, map_one, show constantCoeff zeta = 1 from rfl, sub_self]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hz
  let b := PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)
  let φ : PowerSeries ℚ →ₐ[ℚ] Series := PowerSeries.substAlgHom hs
  refine ⟨φ b, ?_, ?_⟩
  · change constantCoeff (PowerSeries.substAlgHom hs b) = 1
    rw [PowerSeries.coe_substAlgHom hs, PowerSeries.constantCoeff_subst hs, finsum_eq_single _ 0]
    · simp [b]
    · intro n hn
      simp [map_pow, hz, zero_pow hn]
  · -- The binomial square identity is also used in oeis-a119967.
    have hb : b ^ 2 = 1 + PowerSeries.X := by
      dsimp only [b]
      rw [sq, ← PowerSeries.binomialSeries_add,
        show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num,
        PowerSeries.binomialSeries_nat, pow_one]
    rw [← map_pow, hb, map_add, map_one,
      show φ PowerSeries.X = zeta - 1 from PowerSeries.substAlgHom_X hs]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_32131.main := by
  let p : OMA.S_mo_32131.Prime := ⟨2, Nat.prime_two⟩
  have hc : constantCoeff (pderiv ℚ p zeta) = 1 := by
    have h (e : OMA.S_mo_32131.Prime →₀ ℕ) : coeff e zeta = 1 := rfl
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_pderiv]
    simp [h]
  obtain ⟨u, hu⟩ : IsUnit (pderiv ℚ p zeta) :=
    isUnit_iff_constantCoeff.mpr (hc.symm ▸ isUnit_one)
  let D : Derivation ℚ Series Series := (↑(u⁻¹) : Series) • pderiv ℚ p
  have hD : D zeta = 1 := by
    change (↑(u⁻¹) : Series) * pderiv ℚ p zeta = 1
    rw [← hu]
    exact u.inv_mul
  obtain ⟨f, hf₀, hf₂⟩ := exists_zeta_square_root
  refine ⟨D, f, ?_, hf₀, hf₂, ?_⟩
  · intro k
    rw [D.leibniz_pow, smul_eq_mul, hD, mul_one, nsmul_eq_mul]
  · calc
      2 * f * D f = D (f ^ 2) := by
        rw [sq, D.leibniz, smul_eq_mul, ← two_mul, mul_assoc]
      _ = 1 := by rw [hf₂, hD]
