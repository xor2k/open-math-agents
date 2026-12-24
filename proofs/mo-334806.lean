import OMAStatements.S_mo_334806
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334806.main := by
  intro K L _ _ _ t12 t13 t23 z1 z2 z3 h1 h2 h3 h12 h13 h23
  have e12 : z1 - z2 ≠ 0 := sub_ne_zero.mpr h12
  have e13 : z1 - z3 ≠ 0 := sub_ne_zero.mpr h13
  have e23 : z2 - z3 ≠ 0 := sub_ne_zero.mpr h23
  have s21 : (z2 - z1)⁻¹ = -(z1 - z2)⁻¹ := by rw [← inv_neg, neg_sub]
  have s31 : (z3 - z1)⁻¹ = -(z1 - z3)⁻¹ := by rw [← inv_neg, neg_sub]
  have s32 : (z3 - z2)⁻¹ = -(z2 - z3)⁻¹ := by rw [← inv_neg, neg_sub]
  have key : (z1 - z2)⁻¹ * (z2 - z3)⁻¹
      = (z1 - z2)⁻¹ * (z1 - z3)⁻¹ + (z1 - z3)⁻¹ * (z2 - z3)⁻¹ := by
    field_simp
    ring
  rw [s21, s31, s32]
  generalize (z1 - z2)⁻¹ = x at *
  generalize (z1 - z3)⁻¹ = y at *
  generalize (z2 - z3)⁻¹ = w at *
  have r1 : ⁅t13, t12⁆ = -⁅t12, t13⁆ := (lie_skew _ _).symm
  have r2 : ⁅t23, t12⁆ = -⁅t12, t23⁆ := (lie_skew _ _).symm
  have r3 : ⁅t23, t13⁆ = -⁅t13, t23⁆ := (lie_skew _ _).symm
  rw [lie_add] at h1 h2
  have b : ⁅t12, t23⁆ = -⁅t12, t13⁆ := (neg_eq_of_add_eq_zero_right h1).symm
  have c : ⁅t13, t23⁆ = ⁅t12, t13⁆ := by
    rw [r1] at h2
    exact (neg_add_eq_zero.mp h2).symm
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [lie_add, add_lie, lie_smul, smul_lie, neg_smul, lie_neg, neg_lie, lie_self,
      r1, r2, r3, b, c, smul_zero, smul_neg, neg_neg, neg_zero]
    generalize ⁅t12, t13⁆ = a
    match_scalars
    first
      | linear_combination key
      | linear_combination -key
