import OMAStatements.S_oeis_a353063

open Function OMA.S_oeis_a353063

/-!
OEIS A353063 describes the progressions on the residue classes, whose
slopes gain a factor of three at each odd step. The affine induction
adapts the analogous argument in `proofs/oeis-a033493.lean`.
-/

private def multiplier (k : ℕ) : ℕ :=
  if k % 2 = 0 then 1 else 3

private theorem step_add_even (k q : ℕ) :
    step (k + 2 * q) = step k + multiplier k * q := by
  have hmod : (k + 2 * q) % 2 = k % 2 := by omega
  by_cases hk : k % 2 = 0 <;> simp only [step, multiplier, hmod, hk, if_true, if_false] <;> omega

private def iterateSlope : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, k => multiplier k * iterateSlope m (step k)

private theorem slope_odd (m k : ℕ) : Odd (iterateSlope m k) := by
  induction m generalizing k with
  | zero => simp [iterateSlope]
  | succ m ih =>
    have h : Odd (multiplier k) := by
      unfold multiplier
      split <;> decide
    rw [iterateSlope]
    exact h.mul (ih (step k))

private theorem iterate_affine (m k t : ℕ) :
    (step^[m]) (k + t * 2^m) = (step^[m]) k + t * iterateSlope m k := by
  induction m generalizing k t with
  | zero => simp [iterateSlope]
  | succ m ih =>
    have hshift : t * 2^(m + 1) = 2 * (t * 2^m) := by rw [pow_succ]; ring
    rw [iterate_succ_apply, iterate_succ_apply, hshift, step_add_even, ← mul_assoc, ih, iterateSlope]
    ring

private theorem step_lt_scaled {k q : ℕ} (h : k < 2 * q) :
    step k < multiplier k * q := by
  unfold step multiplier
  split <;> simp_all <;> omega

-- A strict upper bound by a multiple of the modulus persists with the same slope.
private theorem iterate_lt_scaled (m k t : ℕ) (hk : k < t * 2^m) :
    (step^[m]) k < t * iterateSlope m k := by
  induction m generalizing k t with
  | zero => simpa [iterateSlope] using hk
  | succ m ih =>
    have hshift : t * 2^(m + 1) = 2 * (t * 2^m) := by rw [pow_succ]; ring
    rw [hshift] at hk
    have h := step_lt_scaled hk
    rw [← mul_assoc] at h
    rw [iterate_succ_apply, iterateSlope, ← mul_assoc]
    exact ih (step k) (t * multiplier k) (by rwa [mul_comm t (multiplier k)])

private theorem four_step_delta (x : ℕ) :
    4 * ((step x : ℤ) - (x : ℤ)) = 1 - (-1 : ℤ)^x * (2 * (x : ℤ) + 1) := by
  rcases Nat.even_or_odd x with he | ho
  · have hmod := Nat.even_iff.mp he
    rw [he.neg_one_pow, step, if_pos hmod]
    omega
  · have hmod := Nat.odd_iff.mp ho
    rw [ho.neg_one_pow, step, if_neg (by omega : x % 2 ≠ 0)]
    omega

private def residuePair (a b : ℕ) : ℤ × ℤ :=
  let sign := -((-1 : ℤ)^a)
  (sign * (2 * (a : ℤ) + 1 - 2 * (b : ℤ)), sign * (b : ℤ))

private theorem residuePair_spec {m k a b : ℕ} (hodd : Odd b)
    (h : ∀ t : ℕ, (step^[m]) (k + t * 2^m) = a + t * b) :
    ResidueCoefficients m k (residuePair a b).1 (residuePair a b).2 := by
  intro t
  dsimp only [delta, residuePair]
  rw [iterate_succ_apply', h, four_step_delta, pow_add, mul_comm t b, pow_mul,
    hodd.neg_one_pow]
  push_cast
  ring

private theorem residuePair_unique {m k : ℕ} {A B A' B' : ℤ}
    (h : ResidueCoefficients m k A B) (h' : ResidueCoefficients m k A' B') :
    (A, B) = (A', B') := by
  have h₀ := (h 0).symm.trans (h' 0)
  have h₁ := (h 1).symm.trans (h' 1)
  norm_num at h₀ h₁
  exact Prod.ext (by omega) (by omega)

private theorem residuePair_value {a b : ℕ} (hab : a < b) :
    |(residuePair a b).2| - (|(residuePair a b).1| + 1) / 2 = (a : ℤ) := by
  have hab' : (a : ℤ) < b := by exact_mod_cast hab
  have ha : 2 * (a : ℤ) + 1 - 2 * (b : ℤ) ≤ 0 := by omega
  simp only [residuePair, abs_mul, abs_neg, abs_neg_one_pow, one_mul,
    abs_of_nonneg (Int.natCast_nonneg b), abs_of_nonpos ha]
  omega

private theorem iterate_coefficients (m k : ℕ) :
    ResidueCoefficients m k (residuePair ((step^[m]) k) (iterateSlope m k)).1
      (residuePair ((step^[m]) k) (iterateSlope m k)).2 :=
  residuePair_spec (slope_odd m k) (iterate_affine m k)

private theorem coefficient_value {m k : ℕ} (hk : k < 2^m) {A B : ℤ}
    (h : ResidueCoefficients m k A B) :
    |B| - (|A| + 1) / 2 = ((step^[m]) k : ℤ) := by
  have heq := residuePair_unique h (iterate_coefficients m k)
  have hs : (step^[m]) k < iterateSlope m k := by
    simpa using iterate_lt_scaled m k 1 (by simpa using hk)
  have hA : A = _ := congrArg Prod.fst heq
  have hB : B = _ := congrArg Prod.snd heq
  rw [hA, hB]
  exact residuePair_value hs

private theorem step_even_mul (q : ℕ) : step (2 * q) = q := by
  simpa only [zero_add, show step 0 = 0 by rfl, show multiplier 0 = 1 by rfl, one_mul]
    using step_add_even 0 q

private theorem iterate_multiple (m q : ℕ) : (step^[m]) (q * 2^m) = q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply, pow_succ, mul_comm (2^m) 2, mul_left_comm q 2,
      step_even_mul, ih]

private theorem endpoint_coefficients (m : ℕ) : ResidueCoefficients m (2^m) 1 1 := by
  have h (t : ℕ) : (step^[m]) (2^m + t * 2^m) = 1 + t * 1 := by
    rw [show 2^m + t * 2^m = (1 + t) * 2^m by ring, iterate_multiple, mul_one]
  simpa [residuePair] using residuePair_spec (by decide : Odd (1 : ℕ)) h

private theorem iterate_pos (m : ℕ) {k : ℕ} (hk : 0 < k) : 0 < (step^[m]) k := by
  induction m with
  | zero => exact hk
  | succ m ih =>
    rw [iterate_succ_apply', step]
    split <;> omega

private theorem iterate_even_one (n : ℕ) : (step^[2 * n]) 1 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, iterate_add_apply]
    exact ih

private theorem threshold_iff_reachesOne : Threshold ↔ ReachesOne := by
  constructor
  · intro h k hk
    obtain ⟨m, hm, A, B, hAB, hle⟩ := h k hk
    rw [coefficient_value hm hAB] at hle
    have hpos := iterate_pos m hk
    have hsmall : (step^[m]) k = 1 ∨ (step^[m]) k = 2 := by omega
    rcases hsmall with h₁ | h₂
    · exact ⟨m, h₁⟩
    · exact ⟨m + 1, by rw [iterate_succ_apply', h₂]; rfl⟩
  · intro h k hk
    obtain ⟨m, hm⟩ := h k hk
    let M := 2 * k + m
    have hlarge : k < 2^M := Nat.lt_two_pow_self.trans_le
      (Nat.pow_le_pow_right (by decide) (by dsimp [M]; omega))
    have hval : (step^[M]) k = 1 := by
      dsimp only [M]
      rw [iterate_add_apply, hm, iterate_even_one]
    have hAB := iterate_coefficients M k
    refine ⟨M, hlarge, _, _, hAB, ?_⟩
    rw [coefficient_value hlarge hAB, hval]
    decide

theorem OMA.solution : type_of% @OMA.S_oeis_a353063.main := by
  refine ⟨?_, ?_, endpoint_coefficients, threshold_iff_reachesOne⟩
  · intro m k _ _
    refine ⟨residuePair ((step^[m]) k) (iterateSlope m k), iterate_coefficients m k, ?_⟩
    rintro ⟨A, B⟩ h
    exact residuePair_unique h (iterate_coefficients m k)
  · intro m k _ hk A B h
    exact coefficient_value hk h
