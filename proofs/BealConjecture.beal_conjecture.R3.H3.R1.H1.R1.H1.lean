import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1
import Mathlib

/-! An exact cubic quotient would give a nonzero solution to the Fermat equation. -/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1.H1 := by
  intro a b s t ha hb _ _ hs ht hquot
  have hdvd : a + b ∣ a ^ 3 + b ^ 3 :=
    (by decide : Odd (3 : ℕ)).nat_add_dvd_pow_add_pow a b
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
    omega
  have ht0 : t ≠ 0 := by omega
  apply fermatLastTheoremThree a b (s * t) ha.ne' hb.ne' (mul_ne_zero hs0 ht0)
  calc
    a ^ 3 + b ^ 3 = (a ^ 3 + b ^ 3) / (a + b) * (a + b) := (Nat.div_mul_cancel hdvd).symm
    _ = t ^ 3 * s ^ 3 := by rw [hquot, hs]
    _ = (s * t) ^ 3 := by rw [mul_pow, mul_comm]
