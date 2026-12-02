import OMAStatements.S_mo_202645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_202645.main := by
  intro x hx
  have hq : (x : ℚ) ≠ 0 := by exact_mod_cast hx
  have hv := padicNorm.eq_zpow_of_nonzero (p := 2) hq
  rw [padicValRat.of_int] at hv
  have hd : (2 : ℤ) ^ (padicValInt 2 x) ∣ x := by
    have := padicValInt_dvd (p := 2) x
    exact_mod_cast this
  have hle : (2 : ℤ) ^ (padicValInt 2 x) ≤ |x| := by
    have := Int.le_of_dvd (abs_pos.mpr hx) ((dvd_abs _ _).mpr hd)
    exact this
  have hle' : (2 : ℚ) ^ (padicValInt 2 x) ≤ |(x : ℚ)| := by
    have : ((2 : ℤ) ^ (padicValInt 2 x) : ℤ) ≤ |x| := hle
    exact_mod_cast this
  rw [hv]
  push_cast
  rw [zpow_neg, zpow_natCast]
  have hp : (0:ℚ) < 2 ^ (padicValInt 2 x) := by positivity
  rw [not_lt, ← div_eq_mul_inv, one_le_div hp]
  exact hle'
