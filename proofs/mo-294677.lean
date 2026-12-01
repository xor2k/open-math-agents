import OMAStatements.S_mo_294677

namespace OMA.S_mo_294677

open Matrix

private abbrev shear (t : ℝ) : SL3 :=
  SpecialLinearGroup.transvection (by decide : (0 : Fin 3) ≠ 1) t

private theorem continuous_shear : Continuous shear := by
  apply continuous_induced_rng.mpr
  change Continuous (fun t : ℝ => (1 : Matrix (Fin 3) (Fin 3) ℝ) + Matrix.single 0 1 t)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.add_apply, Matrix.single_apply]
  apply continuous_const.add
  split_ifs
  · exact continuous_id
  · exact continuous_const

private theorem shear_one_ne : shear 1 ≠ 1 := by
  intro h
  have hEntry := congrArg (fun x : SL3 => x 0 1) h
  change Matrix.transvection (0 : Fin 3) 1 (1 : ℝ) 0 1 =
    (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 1 at hEntry
  simp [Matrix.transvection, show (0 : Fin 3) ≠ 1 by decide] at hEntry

private theorem shear_mul_diagonal (t : ℝ) (ht : t ≠ 0) :
    shear t * SpecialLinearGroup.diag2n (by decide : (0 : Fin 3) ≠ 2) t ht =
      SpecialLinearGroup.diag2n (by decide : (0 : Fin 3) ≠ 2) t ht * shear 1 := by
  apply Subtype.ext
  let a : Fin 3 → ℝ := fun k => if k = 0 then t else if k = 2 then t⁻¹ else 1
  change (1 + Matrix.single 0 1 t) * Matrix.diagonal a =
    Matrix.diagonal a * (1 + Matrix.single 0 1 (1 : ℝ))
  simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one]
  congr 1
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.single_apply]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    simp [a, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide]
  · simp

end OMA.S_mo_294677

theorem OMA.solution : type_of% @OMA.S_mo_294677.main := by
  open OMA.S_mo_294677 in
  intro d hContinuous hNonneg hSeparate hLeft
  have hZero : d (shear 0) 1 = 0 := by
    rw [show shear 0 = 1 from Matrix.SpecialLinearGroup.transvection_coeff_zero _]
    exact (hSeparate 1 1).2 rfl
  refine ⟨d (shear 1) 1, ?_, ?_⟩
  · exact lt_of_le_of_ne (hNonneg _ _) (Ne.symm (fun h => shear_one_ne ((hSeparate _ _).1 h)))
  · intro ε hε
    have hAt : ContinuousAt (fun t => d (shear t) 1) 0 :=
      (hContinuous.comp continuous_shear).continuousAt
    obtain ⟨δ, hδ, hClose⟩ := Metric.continuousAt_iff.mp hAt ε hε
    obtain ⟨t, ht, htδ⟩ := exists_between hδ
    have hSmall := hClose (show dist t 0 < δ by simpa [Real.dist_eq, abs_of_pos ht] using htδ)
    rw [hZero, Real.dist_eq, sub_zero, abs_of_nonneg (hNonneg _ _)] at hSmall
    let y : SL3 := Matrix.SpecialLinearGroup.diag2n (by decide : (0 : Fin 3) ≠ 2) t ht.ne'
    refine ⟨shear t, y, hSmall, ?_⟩
    rw [show shear t * y = y * shear 1 from shear_mul_diagonal t ht.ne']
    simpa only [mul_one] using hLeft (shear 1) 1 y
