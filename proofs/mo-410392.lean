import OMAStatements.S_mo_410392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_410392.main := by
  refine ⟨![(0,0),(1,0),(0,1),(1,1)], ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> simp
  · intro k l h
    fin_cases k <;> fin_cases l <;> simp at h ⊢ <;> norm_num [Real.le_sqrt]
  · have h1 : (5:ℝ) / Real.pi < 2 := by
      rw [div_lt_iff₀ Real.pi_pos]; linarith [Real.pi_gt_three]
    have h0 : (0:ℝ) ≤ 5 / Real.pi := by positivity
    have : Int.floor ((1 + 4 * 1) / (Real.pi * 1 ^ 2)) ≤ 1 := by
      rw [Int.floor_le_iff]; norm_num; linarith
    omega
