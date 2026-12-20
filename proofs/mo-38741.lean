import OMAStatements.S_mo_38741

open Polynomial OMA.S_mo_38741

theorem OMA.solution : type_of% @OMA.S_mo_38741.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _ n M hM a b
    simp only [cartierEquation, QuotientGroup.mk'_apply, QuotientGroup.eq]
    have : (b / a)⁻¹ * jacobian M hM = (b / (a * jacobian M hM))⁻¹ := by
      simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]; ac_rfl
    rw [this, inv_mem_iff]
  · intro R _ _ n M hM P Q
    have hP : IsUnit P.val.det := (Matrix.isUnit_iff_isUnit_det _).mp P.isUnit
    have hQ : IsUnit Q.val.det := (Matrix.isUnit_iff_isUnit_det _).mp Q.isUnit
    have h' : (P.val * M * Q.val).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero hP.ne_zero hM) hQ.ne_zero
    refine ⟨h', ?_⟩
    simp only [cartierEquation, QuotientGroup.mk'_apply, QuotientGroup.eq]
    refine ⟨(hP.unit * hQ.unit)⁻¹, ?_⟩
    apply Units.ext
    simp only [jacobian, Units.coe_map, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
      Matrix.det_mul, MonoidHom.coe_coe, map_inv₀, map_mul, RingHom.toMonoidHom_eq_coe,
      IsUnit.unit_spec]
    have hM' : algebraMap R (FractionRing R) M.det ≠ 0 :=
      fun h => hM (IsFractionRing.to_map_eq_zero_iff.mp h)
    field_simp
    rw [eq_div_iff, ← map_mul, ← map_mul]
    · have e : ((hP.unit * hQ.unit)⁻¹ : Rˣ).val * (P.val.det * Q.val.det) = 1 :=
        (hP.unit * hQ.unit).inv_mul
      rw [e, map_one]
    · rw [← map_mul]
      exact fun h => (hP.mul hQ).ne_zero (IsFractionRing.to_map_eq_zero_iff.mp h)
  · simp only [cartierEquation, QuotientGroup.mk'_apply, ne_eq, QuotientGroup.eq]
    rintro ⟨u, hu⟩
    have h2 : (affineLineCoordinate / 1)⁻¹ * jacobian (1 : Matrix (Fin 1) (Fin 1) ℚ[X]) (by simp)
        = affineLineCoordinate⁻¹ := by
      apply Units.ext; simp [jacobian]
    rw [h2] at hu
    have h3 := congrArg (fun v => ((v⁻¹ : (FractionRing ℚ[X])ˣ) : FractionRing ℚ[X])) hu
    simp only [inv_inv, affineLineCoordinate, Units.val_mk0] at h3
    have h4 : ((u⁻¹ : ℚ[X]ˣ) : ℚ[X]) = X := by
      apply IsFractionRing.injective ℚ[X] (FractionRing ℚ[X])
      rw [← h3]; simp
    exact Polynomial.not_isUnit_X (h4 ▸ (u⁻¹).isUnit)
