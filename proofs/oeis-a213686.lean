import OMAStatements.S_oeis_a213686
import Mathlib

open OMA.S_oeis_a213686

theorem OMA.solution : type_of% @OMA.S_oeis_a213686.main := by
  intro k t
  have hp : 0 < esValue k t := by
    unfold esValue
    omega
  have hd : 0 < firstDenominator k t := by
    unfold firstDenominator
    omega
  have hb : 0 < factorB k := by
    unfold factorB
    omega
  have hc : 0 < factorC k t := by
    unfold factorC
    omega
  refine ⟨hp, hd, ?_⟩
  have hpq : (esValue k t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp)
  have hdq : (firstDenominator k t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hbq : (factorB k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb)
  have hcq : (factorC k t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc)
  field_simp
  unfold esValue firstDenominator factorB factorC
  push_cast
  ring
