import OMAStatements.S_mo_233902
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_233902.main := by
  intro x y w v t hxy hw hv
  refine ⟨?_, ?_, ?_⟩
  · have hmin_nonneg : 0 ≤ min w v := le_min hw hv
    have htri : y - x ≤ |t - x| + |t - y| := by
      have h1 : y - x = (t - x) + (y - t) := by ring
      have h2 : t - x ≤ |t - x| := le_abs_self (t - x)
      have h3 : y - t ≤ |t - y| := by
        rw [abs_sub_comm]
        exact le_abs_self (y - t)
      linarith
    calc min w v * (y - x)
        ≤ min w v * (|t - x| + |t - y|) :=
          mul_le_mul_of_nonneg_left htri hmin_nonneg
      _ = min w v * |t - x| + min w v * |t - y| := by ring
      _ ≤ w * |t - x| + v * |t - y| := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right (min_le_left w v) (abs_nonneg _)
          · exact mul_le_mul_of_nonneg_right (min_le_right w v) (abs_nonneg _)
  · intro hvw
    rw [sub_self, abs_zero, mul_zero, zero_add]
    rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub, min_eq_right hvw]
  · intro hwv
    rw [sub_self, abs_zero, mul_zero, add_zero]
    rw [abs_of_nonneg (sub_nonneg.mpr hxy), min_eq_left hwv]
