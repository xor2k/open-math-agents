import OMAStatements.S_mo_334813
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_mo_334813.main := by
  intro M n A d G hn hA hG
  constructor
  · intro l hl p q hd
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hl _), Real.mul_rpow hl.le hd.le,
      mul_left_comm A]
    exact mul_le_mul_of_nonneg_left (hG p q hd) (Real.rpow_nonneg hl.le _)
  intro C u d' hC hu hlow hdist p q hd
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 < (n : ℝ) - 2 := by linarith
  have bound (x : M) : (u x)⁻¹ ≤ C ^ (((n : ℝ) - 2) / 2) := by
    have h := Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hC) (hlow x)
      (show -(((n : ℝ) - 2) / 2) ≤ 0 by linarith)
    rw [← Real.rpow_mul (hu x).le,
      show (2 : ℝ) / (n - 2) * -(((n : ℝ) - 2) / 2) = -1 by field_simp,
      Real.rpow_neg (hu x).le, Real.rpow_one, Real.inv_rpow hC.le,
      Real.rpow_neg hC.le, inv_inv] at h
    exact h
  obtain ⟨hl, hr⟩ := hdist p q hd
  have hd' := lt_of_lt_of_le (mul_pos (inv_pos.mpr hC) hd) hl
  have h := Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hC) hd')
    ((inv_mul_le_iff₀ hC).mpr hr) (show (2 : ℝ) - n ≤ 0 by linarith)
  rw [Real.mul_rpow (inv_pos.mpr hC).le hd'.le, Real.inv_rpow hC.le,
    ← Real.rpow_neg hC.le, neg_sub] at h
  rw [abs_mul, abs_of_pos (mul_pos (inv_pos.mpr (hu p)) (inv_pos.mpr (hu q)))]
  calc
    _ ≤ C ^ (((n : ℝ) - 2) / 2) * C ^ (((n : ℝ) - 2) / 2) *
        (A * (C ^ ((n : ℝ) - 2) * d' p q ^ ((2 : ℝ) - n))) := by
      exact mul_le_mul (mul_le_mul (bound p) (bound q) (inv_pos.mpr (hu q)).le
        (Real.rpow_nonneg hC.le _)) ((hG p q hd).trans (mul_le_mul_of_nonneg_left h hA))
        (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hC, show ((n : ℝ) - 2) / 2 + (n - 2) / 2 = n - 2 by ring,
        two_mul, Real.rpow_add hC]
      ring
