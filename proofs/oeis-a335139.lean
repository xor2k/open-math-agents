import OMAStatements.S_oeis_a335139

open OMA.S_oeis_a335139

-- adapted from `p_one` in proofs/oeis-a358214.lean
private theorem secondPrime : p 2 = 3 :=
  Nat.nth_prime_one_eq_three

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a335139.main) := by
  intro h
  have hsum : partialSum 1 = 1 := by
    rw [partialSum, Finset.sum_range_one]
    change 2 * (2 : ℤ) - (p 2 : ℤ) = 1
    rw [secondPrime]
    norm_num
  have hbound := h.2.2 1 (by decide)
  rw [hsum] at hbound
  norm_num at hbound
