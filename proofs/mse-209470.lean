import OMAStatements.S_mse_209470

open OMA.S_mse_209470

lemma OMA.fermat_rad_bound (m : ℕ) (hm : 0 < m) : rad m ≤ m := by
  apply Nat.le_of_dvd hm
  unfold rad
  exact Nat.prod_primeFactors_dvd m

lemma OMA.fermat_rad_pow (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    rad (m ^ n) = rad m := by
  unfold rad
  congr 1
  ext p
  rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, _⟩
    exact ⟨hp, hp.dvd_of_dvd_pow hd, hm⟩
  · rintro ⟨hp, hd, _⟩
    exact ⟨hp, dvd_trans hd (dvd_pow_self m hn), pow_ne_zero _ hm⟩

lemma OMA.fermat_lt_pow (z : ℕ) (hz : 2 ≤ z) (k : ℕ) : k < z ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hmul := Nat.mul_le_mul_left (z ^ k) hz
    omega

theorem OMA.solution : type_of% @OMA.S_mse_209470.main := by
  intro K hK abc x y z n hx hy hz hc hn h
  have hxz : x < z := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle n
    have hypos : 0 < y ^ n := pow_pos hy _
    omega
  have hyz : y < z := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle n
    have hxpos : 0 < x ^ n := pow_pos hx _
    omega
  have hrad : rad (x ^ n * y ^ n * z ^ n) ≤ z ^ 3 := by
    rw [← mul_pow, ← mul_pow, OMA.fermat_rad_pow _ _ (by positivity) (by omega)]
    calc
      rad (x * y * z) ≤ x * y * z := OMA.fermat_rad_bound _ (by positivity)
      _ ≤ z * z * z :=
        Nat.mul_le_mul_right z (Nat.mul_le_mul (Nat.le_of_lt hxz) (Nat.le_of_lt hyz))
      _ = z ^ 3 := by ring
  have habc := abc (x ^ n) (y ^ n) (z ^ n) (pow_pos hx _) (pow_pos hy _)
    ((hc.pow_left n).pow_right n) h
  have hbound : z ^ n ≤ K * z ^ 6 := calc
    z ^ n ≤ K * rad (x ^ n * y ^ n * z ^ n) ^ 2 := habc
    _ ≤ K * (z ^ 3) ^ 2 := Nat.mul_le_mul_left K (Nat.pow_le_pow_left hrad 2)
    _ = K * z ^ 6 := by rw [← pow_mul]
  by_contra! hlarge
  have hpow : z ^ (K + 6) ≤ z ^ n := Nat.pow_le_pow_right (by omega) hlarge
  rw [pow_add] at hpow
  have hkpow : K < z ^ K := OMA.fermat_lt_pow z (by omega) K
  exact (not_lt_of_ge (hpow.trans hbound))
    (mul_lt_mul_of_pos_right hkpow (pow_pos hz _))
