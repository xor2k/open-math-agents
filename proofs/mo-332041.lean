import OMAStatements.S_mo_332041
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped RealInnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_332041.main := by
  intro H _ _ p hp u v
  by_cases h : u = v
  · subst v
    simp
  have hq : 0 ≤ p - 2 := sub_nonneg.mpr hp
  have hs : 0 < ‖u‖ ^ (p - 2) + ‖v‖ ^ (p - 2) := by
    by_cases hu : u = 0
    · have hv : v ≠ 0 := fun hv => h (hu.trans hv.symm)
      exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg (norm_nonneg u) _)
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr hv) _)
    · exact add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) _)
        (Real.rpow_nonneg (norm_nonneg v) _)
  have hm : 0 ≤ (‖u‖ ^ (p - 2) - ‖v‖ ^ (p - 2)) * (‖u‖ ^ 2 - ‖v‖ ^ 2) := by
    rcases le_total ‖u‖ ‖v‖ with huv | hvu
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow (norm_nonneg u) huv hq))
        (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg u) huv 2))
    · exact mul_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow (norm_nonneg v) hvu hq))
        (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg v) hvu 2))
  have hd : 0 < ⟪u - v, u - v⟫ := real_inner_self_pos.mpr (sub_ne_zero.mpr h)
  have ht : 0 < ⟪‖u‖ ^ (p - 2) • u - ‖v‖ ^ (p - 2) • v, u - v⟫ := by
    have ha := mul_pos hs hd
    simp only [inner_sub_left, real_inner_smul_left, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_comm u v] at ha ⊢
    linarith only [ha, hm]
  exact ⟨ht.le, iff_of_false ht.ne' h⟩
