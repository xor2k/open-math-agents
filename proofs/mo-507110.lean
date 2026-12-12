import OMAStatements.S_mo_507110
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Set

theorem OMA.solution : type_of% @OMA.S_mo_507110.main := by
  constructor
  · intro M hM
    have H (R : ℝ) (hR : 0 ≤ R) :
        (∫ s in (0 : ℝ)..R, (1 / (s + M) ^ 2 - 2 * s / (s + M) ^ 3)) =
          R / (R + M) ^ 2 := by
      have pos (s : ℝ) (hs : s ∈ uIcc 0 R) : 0 < s + M := by
        rw [uIcc_of_le hR] at hs
        exact add_pos_of_nonneg_of_pos hs.1 hM
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => s / (s + M) ^ 2)]
      · simp
      · intro s hs
        have h := (pos s hs).ne'
        convert (hasDerivAt_id' s).div (((hasDerivAt_id' s).add_const M).pow 2)
          (pow_ne_zero 2 h) using 1
        <;> first | rfl | (norm_num; field_simp)
      · apply ContinuousOn.intervalIntegrable
        exact (continuousOn_const.div ((continuousOn_id.add continuousOn_const).pow 2)
          (fun s hs => pow_ne_zero 2 (pos s hs).ne')).sub
          ((continuousOn_const.mul continuousOn_id).div
            ((continuousOn_id.add continuousOn_const).pow 3)
            (fun s hs => pow_ne_zero 3 (pos s hs).ne'))
    refine ⟨H, tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds tendsto_inv_atTop_zero ?_ ?_⟩
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      rw [H R hR]
      exact div_nonneg hR (sq_nonneg _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [H R hR.le, ← one_div]
      have hp := add_pos hR hM
      rw [div_le_div_iff₀ (pow_pos hp 2) hR, one_mul, ← sq]
      exact pow_le_pow_left₀ hR.le (le_add_of_nonneg_right hM.le) 2
  · intro X b c hX hp hm
    rw [show (X + c) ^ 2 - b ^ 2 = (X + b + c) * (X - b + c) by ring]
    field_simp
    ring
