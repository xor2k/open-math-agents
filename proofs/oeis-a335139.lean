import OMAStatements.S_oeis_a335139
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a335139.main) := by
  intro h
  have h3 := h.2.2 1 one_pos
  have : OMA.S_oeis_a335139.partialSum 1 = 1 := by
    simp [OMA.S_oeis_a335139.partialSum, OMA.S_oeis_a335139.a, OMA.S_oeis_a335139.p, Nat.nth_prime_one_eq_three]
  rw [this] at h3
  norm_num at h3
