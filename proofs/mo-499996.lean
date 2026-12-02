import OMAStatements.S_mo_499996
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_499996.main := by
  intro p _ F _ _ a b
  rw [map_add, Derivation.leibniz_pow]
  have h : p • (a ^ (p - 1) • KaehlerDifferential.D ℤ F a) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero F p, zero_smul]
  rw [h, add_zero]
