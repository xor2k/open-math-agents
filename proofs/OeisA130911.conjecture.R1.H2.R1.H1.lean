import OMAReductions.R_OeisA130911_conjecture_R1_H2_R1
import Mathlib

/-! The first four weights sum to zero, so the tail count determines the signed sum. -/

theorem OMA.solution : OMA.R_OeisA130911_conjecture_R1_H2_R1.H1 := by
  intro h n hn
  have h4 : 4 ≤ n := by omega
  have hcount := h n hn
  have htail : OeisA130911.a n =
      ∑ i ∈ Finset.Ico 4 n, OeisA130911.signWeight (Nat.nth Nat.Prime i) := by
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun i => OeisA130911.signWeight (Nat.nth Nat.Prime i)) h4
    change OeisA130911.a 4 + _ = OeisA130911.a n at hsplit
    simpa only [OeisA130911.a_4, zero_add] using hsplit.symm
  -- The signed sum counts odd weights positively and even weights negatively.
  -- adapted from `KT.sum_sign_eq` in OeisA130911.conjecture.R1.H1.lean
  have hweight (i : ℕ) : OeisA130911.signWeight (Nat.nth Nat.Prime i) =
      2 * (if (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1 then (1 : ℤ) else 0) - 1 := by
    by_cases hi : (Nat.digits 2 (Nat.nth Nat.Prime i)).sum % 2 = 1 <;>
      norm_num [OeisA130911.signWeight, hi]
  rw [htail]
  simp only [hweight, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
  omega
