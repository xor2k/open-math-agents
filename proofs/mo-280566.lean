import OMAStatements.S_mo_280566

open OMA.S_mo_280566

theorem OMA.solution : type_of% @OMA.S_mo_280566.main := by
  intro a ν hν h
  have hpos : 0 < ν := hν
  have htwo : (2 : ℕ) - 1 = 1 := rfl
  simpa only [Nat.totient_prime_pow Nat.prime_two hpos, htwo, mul_one]
    using Nat.ModEq.pow_totient h
