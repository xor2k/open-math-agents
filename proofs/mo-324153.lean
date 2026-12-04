import OMAStatements.S_mo_324153

open OMA.S_mo_324153

lemma mo324153_val_mul (p : ℕ) [Fact p.Prime] (x y : ℤ)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    padicValInt p (x * y) = padicValInt p x + padicValInt p y := by
  unfold padicValInt
  rw [Int.natAbs_mul, padicValNat.mul (by simpa using hx) (by simpa using hy)]

lemma mo324153_val_pow (p : ℕ) [Fact p.Prime] (x : ℤ) (hx : x ≠ 0) (k : ℕ) :
    padicValInt p (x ^ k) = k * padicValInt p x := by
  induction k with
  | zero => simp [padicValInt]
  | succ k ih =>
    rw [pow_succ, mo324153_val_mul p _ _ (pow_ne_zero _ hx) hx, ih, Nat.succ_mul]

lemma mo324153_val_prime (p : ℕ) [Fact p.Prime] : padicValInt p (p : ℤ) = 1 := by
  simpa [padicValInt] using (padicValNat.self (p := p))

lemma mo324153_val_unit (p : ℕ) [Fact p.Prime] (x : ℤ) (hx : ¬ (p : ℤ) ∣ x) :
    padicValInt p x = 0 := by
  unfold padicValInt
  apply padicValNat.eq_zero_of_not_dvd
  intro h
  exact hx (Int.natAbs_dvd_natAbs.mp (by simpa using h))

lemma mo324153_clear_power (q : ℝ) (hq : 0 ≤ q) (a k : ℕ)
    (hk : k ≠ 0) :
    (q ^ ((a : ℝ) / (k : ℝ))) ^ k = q ^ a := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq, div_mul_cancel₀ _ hk',
    Real.rpow_natCast]

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_324153.main := by
  intro p f m d hp hf hd P Q hunit hscale
  letI : Fact p.Prime := ⟨hp⟩
  let q : ℝ := (p : ℝ) ^ f
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpZ : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
  have hq : 0 < q := by
    dsimp [q]
    positivity
  let k : ℕ := 2 * d
  have hk : k ≠ 0 := by dsimp [k]; omega
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  have hfQ : (0 : ℚ) < f := by exact_mod_cast hf
  have hcoeff (i : ℕ) :
      q ^ ((P.natDegree : ℝ) / 2) * (P.coeff i : ℝ) =
        q ^ ((m : ℝ) / d) * q ^ i * (Q.coeff i : ℝ) := hscale i
  have hzero (i : ℕ) : P.coeff i = 0 ↔ Q.coeff i = 0 := by
    constructor
    · intro hi
      have hh := hcoeff i
      rw [hi, Int.cast_zero, mul_zero] at hh
      have hz := (mul_eq_zero.mp hh.symm).resolve_left (by positivity)
      exact_mod_cast hz
    · intro hi
      have hh := hcoeff i
      rw [hi, Int.cast_zero, mul_zero] at hh
      have hz := (mul_eq_zero.mp hh).resolve_left (by positivity)
      exact_mod_cast hz
  have hvalue (i : ℕ) (hi : P.coeff i ≠ 0) :
      (P.natDegree : ℚ) / 2 - i + (padicValInt p (P.coeff i) : ℚ) / f =
        (m : ℚ) / d + (padicValInt p (Q.coeff i) : ℚ) / f := by
    have hj : Q.coeff i ≠ 0 := fun h => hi ((hzero i).mpr h)
    let a : ℕ := P.natDegree * d
    let b : ℕ := 2 * m + i * k
    have haR : (a : ℝ) / (k : ℝ) = (P.natDegree : ℝ) / 2 := by
      dsimp [a, k]
      push_cast
      field_simp
    have hbR : (b : ℝ) / (k : ℝ) = (m : ℝ) / d + i := by
      dsimp [b, k]
      push_cast
      field_simp
      <;> ring
    have heq : q ^ ((a : ℝ) / (k : ℝ)) * (P.coeff i : ℝ) =
        q ^ ((b : ℝ) / (k : ℝ)) * (Q.coeff i : ℝ) := by
      rw [haR, hbR, Real.rpow_add hq, Real.rpow_natCast]
      exact hcoeff i
    have hpow := congrArg (fun t : ℝ => t ^ k) heq
    change (q ^ ((a : ℝ) / (k : ℝ)) * (P.coeff i : ℝ)) ^ k =
        (q ^ ((b : ℝ) / (k : ℝ)) * (Q.coeff i : ℝ)) ^ k at hpow
    rw [mul_pow, mul_pow, mo324153_clear_power q hq.le a k hk,
      mo324153_clear_power q hq.le b k hk] at hpow
    have hz : ((p : ℤ) ^ f) ^ a * (P.coeff i) ^ k =
        ((p : ℤ) ^ f) ^ b * (Q.coeff i) ^ k := by
      dsimp [q] at hpow
      exact_mod_cast hpow
    have hv := congrArg (padicValInt p) hz
    rw [mo324153_val_mul p _ _ (pow_ne_zero _ (pow_ne_zero _ hpZ)) (pow_ne_zero _ hi),
      mo324153_val_mul p _ _ (pow_ne_zero _ (pow_ne_zero _ hpZ)) (pow_ne_zero _ hj),
      mo324153_val_pow p _ (pow_ne_zero _ hpZ), mo324153_val_pow p _ (pow_ne_zero _ hpZ),
      mo324153_val_pow p _ hpZ, mo324153_val_prime p,
      mo324153_val_pow p _ hi, mo324153_val_pow p _ hj, mul_one] at hv
    have hvQ : (a : ℚ) * f + (k : ℚ) * padicValInt p (P.coeff i) =
        (b : ℚ) * f + (k : ℚ) * padicValInt p (Q.coeff i) := by
      exact_mod_cast hv
    dsimp [a, b, k] at hvQ
    push_cast at hvQ
    field_simp
    linear_combination hvQ
  constructor
  · obtain ⟨i, hi⟩ := hunit
    have hqi : Q.coeff i ≠ 0 := by
      intro he
      apply hi
      simp [he]
    have hpi : P.coeff i ≠ 0 := fun h => hqi ((hzero i).mp h)
    refine ⟨i, hpi, ?_⟩
    simpa [mo324153_val_unit p _ hi] using (hvalue i hpi).symm
  · rintro y ⟨i, hi, rfl⟩
    rw [hvalue i hi]
    have hn : (0 : ℚ) ≤ (padicValInt p (Q.coeff i) : ℚ) / f := by positivity
    linarith
