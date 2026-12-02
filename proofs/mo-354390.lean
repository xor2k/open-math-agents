import OMAStatements.S_mo_354390
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354390.main := by
  intro α _hα hroot n
  set b : ℤ := ⌊α ^ (n + 3)⌋ - 2 * ⌊α ^ (n + 2)⌋ + ⌊α ^ (n + 1)⌋ - ⌊α ^ n⌋
  have h_eq : (b : ℝ) =
      2 * (α ^ (n + 2) - ⌊α ^ (n + 2)⌋) + (α ^ n - ⌊α ^ n⌋) -
      (α ^ (n + 3) - ⌊α ^ (n + 3)⌋) - (α ^ (n + 1) - ⌊α ^ (n + 1)⌋) := by
    have hpow : α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n = 0 := by
      calc
        α ^ (n + 3) - 2 * α ^ (n + 2) + α ^ (n + 1) - α ^ n
            = α ^ n * (α ^ 3 - 2 * α ^ 2 + α - 1) := by ring
        _ = 0 := by rw [hroot, mul_zero]
    push_cast [b]
    linarith
  have hb_lt : b < 3 := by
    have h1 := Int.floor_le (α ^ (n + 3))
    have h2 := Int.lt_floor_add_one (α ^ (n + 2))
    have h3 := Int.floor_le (α ^ (n + 1))
    have h4 := Int.lt_floor_add_one (α ^ n)
    have hreal : (b : ℝ) < (3 : ℤ) := by
      push_cast
      linarith
    exact Int.cast_lt.mp hreal
  have hb_gt : -2 < b := by
    have h1 := Int.lt_floor_add_one (α ^ (n + 3))
    have h2 := Int.floor_le (α ^ (n + 2))
    have h3 := Int.lt_floor_add_one (α ^ (n + 1))
    have h4 := Int.floor_le (α ^ n)
    have hreal : ((-2 : ℤ) : ℝ) < (b : ℝ) := by
      push_cast
      linarith
    exact Int.cast_lt.mp hreal
  refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_of_lt hb_gt, le_of_lt hb_lt⟩) ?_
  simp [b]
