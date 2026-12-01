import OMAStatements.S_mo_164333

private theorem cube_eq_one_mod_two_pow (n : ℕ) (b : ZMod (2 ^ n))
    (hb : b ^ 3 = 1) : b = 1 := by
  cases n with
  | zero => exact (ZMod.subsingleton_iff.mpr (pow_zero 2)).elim _ _
  | succ n =>
    let u : (ZMod (2 ^ (n + 1)))ˣ :=
      ⟨b, b ^ 2, by simpa [pow_succ, mul_comm] using hb, by simpa [pow_succ] using hb⟩
    have hu : u ^ 3 = 1 := Units.ext (by simpa [u] using hb)
    -- adapted from `a293483_two_pow_ge3` in proofs/oeis-a293483.lean
    have hcard : Fintype.card (ZMod (2 ^ (n + 1)))ˣ = 2 ^ n := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow_succ Nat.prime_two]
      simp
    have hcop : Nat.Coprime 3 (2 ^ n) := (by decide : Nat.Coprime 3 2).pow_right n
    have hd : orderOf u ∣ 2 ^ n := by
      rw [← hcard]
      exact orderOf_dvd_card
    have horder : orderOf u = 1 := by
      have h := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hu) hd
      rw [hcop.gcd_eq_one] at h
      exact Nat.dvd_one.mp h
    have huOne : u = 1 := orderOf_eq_one_iff.mp horder
    exact congrArg Units.val huOne

theorem OMA.solution : type_of% @OMA.S_mo_164333.main := by
  intro f hf hCube x
  let a := f 1
  -- The natural numbers are dense, and additivity determines the map on them.
  have hScalar (y : ℤ_[2]) : f y = a * y := by
    refine (PadicInt.denseRange_natCast (p := 2)).induction_on y
      (isClosed_eq hf (continuous_const.mul continuous_id)) ?_
    intro n
    simpa only [nsmul_eq_mul, mul_one, mul_comm] using map_nsmul f n (1 : ℤ_[2])
  have ha : a ^ 3 = 1 := by
    simpa only [hScalar, pow_succ, pow_zero, one_mul, mul_one, mul_assoc] using hCube 1
  -- Each finite quotient has a unit group of 2-power order.
  have haOne : a = 1 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    rw [map_one]
    apply cube_eq_one_mod_two_pow
    rw [← map_pow, ha, map_one]
  rw [hScalar, haOne, one_mul]
