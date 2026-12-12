import OMAStatements.S_mo_98860

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_98860.main := by
  intro n A b hA hb
  dsimp only
  set y : Fin n → ℝ := A⁻¹ *ᵥ b
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hAy : A *ᵥ y = b := by
    change A *ᵥ (A⁻¹ *ᵥ b) = b
    rw [Matrix.mulVec_mulVec, hAAinv, Matrix.one_mulVec]
  have hy0 : y ≠ 0 := by
    intro hy
    apply hb
    rw [← hAy, hy, Matrix.mulVec_zero]
  have hc_eq : b ⬝ᵥ y = y ⬝ᵥ (A *ᵥ y) := by
    rw [← hAy, dotProduct_comm]
  have hc_pos : 0 < b ⬝ᵥ y := by
    rw [hc_eq]
    simpa using hA.dotProduct_mulVec_pos hy0
  have hc_ne : b ⬝ᵥ y ≠ 0 := hc_pos.ne'
  set c : ℝ := b ⬝ᵥ y
  set xStar : Fin n → ℝ := c⁻¹ • y
  have hbx : b ⬝ᵥ xStar = 1 := by
    change b ⬝ᵥ (c⁻¹ • y) = 1
    rw [dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hc_ne]
  have hxAx : xStar ⬝ᵥ (A *ᵥ xStar) = c⁻¹ := by
    change (c⁻¹ • y) ⬝ᵥ (A *ᵥ (c⁻¹ • y)) = c⁻¹
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← hc_eq, inv_mul_cancel₀ hc_ne, mul_one]
  refine ⟨hc_pos, hbx, hxAx, fun x hbx_eq => ?_⟩
  set d : Fin n → ℝ := x - xStar
  have hbd : b ⬝ᵥ d = 0 := by
    change b ⬝ᵥ (x - xStar) = 0
    rw [dotProduct_sub, hbx_eq, hbx, sub_self]
  have hAxStar : A *ᵥ xStar = c⁻¹ • b := by
    change A *ᵥ (c⁻¹ • y) = c⁻¹ • b
    rw [Matrix.mulVec_smul, hAy]
  have hdAxStar : d ⬝ᵥ (A *ᵥ xStar) = 0 := by
    rw [hAxStar, dotProduct_smul, smul_eq_mul, dotProduct_comm, hbd, mul_zero]
  have hAT : Aᵀ = A := by
    simpa [Matrix.IsHermitian] using hA.isHermitian
  have hxStarAd : xStar ⬝ᵥ (A *ᵥ d) = 0 := by
    have h1 : xStar ⬝ᵥ (A *ᵥ d) = (Aᵀ *ᵥ xStar) ⬝ᵥ d := by
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rw [h1, hAT, dotProduct_comm, hdAxStar]
  have hdecomp : x ⬝ᵥ (A *ᵥ x) = xStar ⬝ᵥ (A *ᵥ xStar) + d ⬝ᵥ (A *ᵥ d) := by
    have hx_eq : x = xStar + d := (add_sub_cancel xStar x).symm
    conv_lhs => rw [hx_eq]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hxStarAd, hdAxStar, add_zero, zero_add]
  have hd_nonneg : 0 ≤ d ⬝ᵥ (A *ᵥ d) := by
    by_cases hd0 : d = 0
    · simp [hd0]
    · exact (by simpa using hA.dotProduct_mulVec_pos hd0 : 0 < d ⬝ᵥ (A *ᵥ d)).le
  refine ⟨by linarith, ?_⟩
  rw [hdecomp]
  constructor
  · intro h
    have hd_zero : d ⬝ᵥ (A *ᵥ d) = 0 := by linarith
    by_contra hxne
    have hd0 : d ≠ 0 := sub_ne_zero.mpr hxne
    have hpos : 0 < d ⬝ᵥ (A *ᵥ d) := by simpa using hA.dotProduct_mulVec_pos hd0
    linarith
  · intro h
    simp [d, h]
