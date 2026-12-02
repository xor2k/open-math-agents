import OMAStatements.S_mo_403921

-- adapted from `isUnit_intCast_padic` in proofs/oeis-a219562.lean
private lemma intCast_isUnit_of_not_dvd {p : ℕ} [Fact p.Prime] {z : ℤ}
    (hz : ¬ (p : ℤ) ∣ z) : IsUnit (z : ℤ_[p]) := by
  rw [PadicInt.isUnit_iff]
  refine le_antisymm (PadicInt.norm_le_one _) (not_lt.mp fun h => hz ?_)
  exact (PadicInt.norm_int_lt_one_iff_dvd z).mp h

theorem OMA.solution : type_of% @OMA.S_mo_403921.main := by
  intro p hp
  constructor
  · rintro ⟨u, hu, hu4⟩
    by_contra h
    -- For the primes below seven, the order of the residue field's unit group divides four.
    have hprime := hp.out
    have htwo := hprime.two_le
    have hlt : p < 7 := Nat.lt_of_not_ge h
    have hd : (p - 1) ∣ 4 := by
      interval_cases p <;> first | decide | norm_num at hprime
    let red : ℤ_[p] →+* ZMod p := PadicInt.toZMod
    have hu0 : red (u : ℤ_[p]) ≠ 0 := (hu.map red).ne_zero
    have hpow : red (u : ℤ_[p]) ^ 4 = 1 := by
      obtain ⟨k, hk⟩ := hd
      rw [hk, pow_mul, ZMod.pow_card_sub_one_eq_one hu0, one_pow]
    have hne := (hu4.map red).ne_zero
    exact hne (by rw [map_sub, map_pow, map_one, hpow, sub_self])
  · intro h
    -- The witness two gives the second integer fifteen.
    have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
    have h15 : ¬ p ∣ 15 := by
      rw [show (15 : ℕ) = 3 * 5 by decide, hp.out.dvd_mul]
      exact not_or_intro
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
        (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    refine ⟨2, intCast_isUnit_of_not_dvd (Int.natCast_dvd_natCast.not.mpr h2), ?_⟩
    norm_num
    exact intCast_isUnit_of_not_dvd (Int.natCast_dvd_natCast.not.mpr h15)
