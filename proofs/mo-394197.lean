import OMAStatements.S_mo_394197

theorem OMA.solution : type_of% @OMA.S_mo_394197.main := by
  intro k _
  have hp : Prime (PowerSeries.X : PowerSeries k) := PowerSeries.X_prime
  constructor
  · intro n x y hxy
    have hdvd : x ∣ (PowerSeries.X : PowerSeries k) ^ n := ⟨y, hxy.symm⟩
    obtain ⟨i, hi, u, hu⟩ := (dvd_prime_pow hp n).1 hdvd
    refine ⟨i, hi, u⁻¹, ?_, ?_⟩
    · rw [← hu, mul_comm, mul_assoc, Units.mul_inv, mul_one]
    · rw [inv_inv]
      have hXi : (PowerSeries.X : PowerSeries k) ^ i ≠ 0 := pow_ne_zero i hp.ne_zero
      have hx : x = (PowerSeries.X : PowerSeries k) ^ i * ((u⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) := by
        rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      have e : (PowerSeries.X : PowerSeries k) ^ i * (((u⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) * y)
          = (PowerSeries.X : PowerSeries k) ^ i * PowerSeries.X ^ (n - i) := by
        rw [← mul_assoc, ← hx, hxy, ← pow_add, Nat.add_sub_cancel' hi]
      have e2 := mul_left_cancel₀ hXi e
      rw [← e2, ← mul_assoc, Units.mul_inv, one_mul]
  · rintro i j ⟨w, hw⟩
    have h1 : (PowerSeries.X : PowerSeries k) ^ j ∣ PowerSeries.X ^ i := ⟨w, by rw [hw, mul_comm]⟩
    have h2 : (PowerSeries.X : PowerSeries k) ^ i ∣ PowerSeries.X ^ j :=
      ⟨((w⁻¹ : (PowerSeries k)ˣ) : PowerSeries k), by
        rw [hw, mul_comm, ← mul_assoc, Units.inv_mul, one_mul]⟩
    have a1 := (pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).1 h1
    have a2 := (pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).1 h2
    omega
