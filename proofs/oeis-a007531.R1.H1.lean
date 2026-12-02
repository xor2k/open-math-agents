import OMAReductions.R_oeis_a007531_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a007531_R1.H1 := by
  intro n k hk heq
  have hfact : k.factorial ≤ 720 :=
    (Nat.factorial_le hk).trans (by decide)
  have hn : n < 10 := by
    by_contra! h
    have hsq : 100 ≤ n ^ 2 := Nat.pow_le_pow_left h 2
    have hcube : 100 * n ≤ n ^ 3 := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right n hsq
    omega
  have hfinite : ∀ (a : Fin 10) (b : Fin 7),
      a.val ^ 3 - a.val = b.val.factorial → a.val ∈ ({2, 3, 5, 9} : Finset ℕ) := by
    decide
  exact hfinite ⟨n, hn⟩ ⟨k, Nat.lt_succ_of_le hk⟩ heq
