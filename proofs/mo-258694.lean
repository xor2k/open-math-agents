import OMAStatements.S_mo_258694
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_258694.main := by
  rintro ⟨p, hp, h1, h2⟩
  set r : ℝ := (126 : ℝ) ^ (0.525 : ℝ) with hr
  have hr0 : 0 ≤ r := by positivity
  have h40 : r ^ 40 = 126 ^ 21 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hr13 : r < 13 := by
    by_contra hc
    push_neg at hc
    have : (13 : ℝ) ^ 40 ≤ r ^ 40 := pow_le_pow_left₀ (by norm_num) hc 40
    rw [h40] at this
    norm_num at this
  have hp1 : (113 : ℝ) < p := by linarith
  have hp2 : 113 < p := by exact_mod_cast hp1
  have hp3 : p ≤ 126 := by exact_mod_cast h2
  interval_cases p <;> norm_num at hp
