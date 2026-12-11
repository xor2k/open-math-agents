import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1
import Mathlib

/-! Each power is at least `2 ^ 3`, so their sum exceeds `8`. -/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H3_R1_H1_R1.H1 := by
  intro a b p q ha hb _ _ _ _ hp hpq _ _ _ _
  have eight_le_pow {x n : Nat} (hx : 1 < x) (hn : 2 < n) : 8 ≤ x ^ n := calc
    8 = (2 : Nat) ^ 3 := rfl
    _ ≤ x ^ 3 := Nat.pow_le_pow_left hx 3
    _ ≤ x ^ n := Nat.pow_le_pow_right (Nat.zero_lt_of_lt hx) hn
  have hsum : 16 ≤ a ^ p + b ^ q :=
    Nat.add_le_add (eight_le_pow ha hp) (eight_le_pow hb (Nat.lt_trans hp hpq))
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 8 < 16) hsum)
