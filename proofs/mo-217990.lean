import OMAStatements.S_mo_217990
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217990.main := by
  constructor
  · intro x
    dsimp [OMA.S_mo_217990.fluxThreeHalves, OMA.S_mo_217990.flux3]
    by_cases hx : 0 ≤ x
    · have hmul : 0 ≤ x * |x| := mul_nonneg hx (abs_nonneg x)
      rw [if_pos hmul, abs_of_nonneg hx, Real.sqrt_mul_self hx]
    · have hxlt : x < 0 := lt_of_not_ge hx
      have hneg : ¬ (0 ≤ x * |x|) := by
        rw [abs_of_neg hxlt]
        nlinarith
      rw [if_neg hneg, abs_of_neg hxlt]
      have hsq : -(x * -x) = (-x) * (-x) := by ring
      rw [hsq, Real.sqrt_mul_self (by linarith)]
      ring
  · intro y
    dsimp [OMA.S_mo_217990.fluxThreeHalves, OMA.S_mo_217990.flux3]
    by_cases hy : 0 ≤ y
    · rw [if_pos hy, abs_of_nonneg (Real.sqrt_nonneg y), Real.mul_self_sqrt hy]
    · have hylt : y < 0 := lt_of_not_ge hy
      have hnonneg : 0 ≤ -y := by linarith
      rw [if_neg hy, abs_neg, abs_of_nonneg (Real.sqrt_nonneg (-y))]
      nlinarith [Real.mul_self_sqrt hnonneg]
