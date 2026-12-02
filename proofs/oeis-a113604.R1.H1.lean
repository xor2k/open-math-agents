import OMAReductions.R_oeis_a113604_R1
import Mathlib

open OMA.S_oeis_a113604

/-- Every nonmultiple of three up to 200 reaches a prime within fourteen iterations. -/
private theorem bounded_prime_iterate :
    ∀ n : Fin 201, 3 ∣ n.val ∨ ∃ k : Fin 15, (f^[k.val] n.val).Prime := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a113604_R1.H1 := by
  intro n hn _ hvanishes
  rcases bounded_prime_iterate ⟨n, Nat.lt_succ_of_le hn⟩ with h | ⟨k, hk⟩
  · exact h
  · exact (hvanishes k.val hk).elim
