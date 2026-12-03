import OMAStatements.S_mo_309177
import Mathlib

open OMA.S_mo_309177

theorem OMA.solution : type_of% @OMA.S_mo_309177.main := by
  intro x
  split_ifs with hx
  · ext z
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro hz
    have hsq : 0 ≤ z ^ 2 := sq_nonneg z
    linarith
  · ext z
    simp only [Set.mem_setOf_eq, Set.mem_Icc]
    have h0 : 0 ≤ x + 1 := by linarith
    have hs : 0 ≤ Real.sqrt (x + 1) := Real.sqrt_nonneg (x + 1)
    have hsq : Real.sqrt (x + 1) ^ 2 = x + 1 := Real.sq_sqrt h0
    constructor
    · intro hz
      constructor
      · by_contra hlt
        have h1 : 0 < -z - Real.sqrt (x + 1) := by linarith
        have h2 : 0 < -z + Real.sqrt (x + 1) := by linarith
        have h3 : 0 < (-z - Real.sqrt (x + 1)) * (-z + Real.sqrt (x + 1)) := mul_pos h1 h2
        have h4 : (-z - Real.sqrt (x + 1)) * (-z + Real.sqrt (x + 1)) = z ^ 2 - Real.sqrt (x + 1) ^ 2 := by ring
        linarith
      · by_contra hgt
        have h1 : 0 < z - Real.sqrt (x + 1) := by linarith
        have h2 : 0 < z + Real.sqrt (x + 1) := by linarith
        have h3 : 0 < (z - Real.sqrt (x + 1)) * (z + Real.sqrt (x + 1)) := mul_pos h1 h2
        have h4 : (z - Real.sqrt (x + 1)) * (z + Real.sqrt (x + 1)) = z ^ 2 - Real.sqrt (x + 1) ^ 2 := by ring
        linarith
    · rintro ⟨h1, h2⟩
      have h3 : 0 ≤ Real.sqrt (x + 1) - z := by linarith
      have h4 : 0 ≤ Real.sqrt (x + 1) + z := by linarith
      have h5 : 0 ≤ (Real.sqrt (x + 1) - z) * (Real.sqrt (x + 1) + z) := mul_nonneg h3 h4
      have h6 : (Real.sqrt (x + 1) - z) * (Real.sqrt (x + 1) + z) = Real.sqrt (x + 1) ^ 2 - z ^ 2 := by ring
      linarith
