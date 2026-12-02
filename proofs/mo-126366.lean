import OMAStatements.S_mo_126366

theorem OMA.solution : type_of% @OMA.S_mo_126366.main := by
  intro p a hp hndvd
  -- The gcd divides p, so the only possible common divisor other than 1 is p itself.
  -- adapted from `gA` in mo-487119.R1.H1.lean
  have hcop : a.Coprime p := by
    change a.gcd p = 1
    rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_right a p) with h | h
    · exact h
    · exact (hndvd (h ▸ Nat.gcd_dvd_left a p)).elim
  simpa only [Nat.totient_prime hp] using Nat.ModEq.pow_totient hcop
