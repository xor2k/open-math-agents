import OMAStatements.S_mo_290828
import Mathlib

open OMA.S_mo_290828

theorem OMA.solution : type_of% @OMA.S_mo_290828.main := by
  intro n _ hn μ _ _
  have h : 0 < (Real.sqrt (n : ℝ))⁻¹ := by
    exact inv_pos.mpr (Real.sqrt_pos.2 (by exact_mod_cast hn))
  congr 1
  funext s
  have hs := spectrum.unit_smul_eq_smul (sampleMatrix n s) (Units.mk0 _ h.ne')
  simp only [Units.smul_def, Units.val_mk0] at hs
  rw [largestEigenvalue, hs, Real.sSup_smul_of_nonneg h.le]
  rw [largestEigenvalue, smul_eq_mul, div_eq_mul_inv, mul_comm]
