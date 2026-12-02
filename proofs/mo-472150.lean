import OMAStatements.S_mo_472150

open OMA.S_mo_472150
open ArithmeticFunction
open scoped ArithmeticFunction.zeta

private lemma jordan_prime_pow_succ (k p i : ℕ) (hp : p.Prime) :
    jordan k (p ^ (i + 1)) = ((p : ℚ) ^ (i + 1)) ^ k - ((p : ℚ) ^ i) ^ k := by
  simp only [jordan, Nat.primeFactors_pow_succ, hp.primeFactors, Finset.prod_singleton,
    Nat.cast_pow]
  rw [pow_succ _ i, mul_pow]
  have hp0 : (p : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  field_simp

private lemma jordan_sum_prime_pow (k p i : ℕ) (hp : p.Prime) :
    ∑ d ∈ (p ^ i).divisors, jordan k d = ((p : ℚ) ^ i) ^ k := by
  rw [Nat.sum_divisors_prime_pow hp]
  induction i with
  | zero => simp [jordan]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, jordan_prime_pow_succ k p i hp]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_472150.main := by
  intro k n hn
  let J : ArithmeticFunction ℚ := ⟨fun d => if d = 0 then 0 else jordan k d, by simp⟩
  have hJ (d : ℕ) (hd : d ≠ 0) : J d = jordan k d := if_neg hd
  have hmul : J.IsMultiplicative := by
    refine IsMultiplicative.iff_ne_zero.mpr ⟨?_, ?_⟩
    · rw [hJ 1 one_ne_zero]
      simp [jordan]
    · intro a b ha hb hab
      rw [hJ _ (mul_ne_zero ha hb), hJ _ ha, hJ _ hb]
      simp only [jordan, hab.primeFactors_mul, Finset.prod_union hab.disjoint_primeFactors,
        Nat.cast_mul, mul_pow]
      ac_rfl
  have hsum (d : ℕ) : (J * (ζ : ArithmeticFunction ℚ)) d = ∑ e ∈ d.divisors, jordan k e := by
    rw [coe_mul_zeta_apply]
    exact Finset.sum_congr rfl fun e he => hJ e (Nat.pos_of_mem_divisors he).ne'
  have hpow (d : ℕ) (hd : d ≠ 0) :
      (↑(ArithmeticFunction.pow k) : ArithmeticFunction ℚ) d = (d : ℚ) ^ k := by
    simp [ArithmeticFunction.pow_apply, hd]
  have heq :
      J * (ζ : ArithmeticFunction ℚ) = (↑(ArithmeticFunction.pow k) : ArithmeticFunction ℚ) := by
    refine (IsMultiplicative.eq_iff_eq_on_prime_powers _
      (hmul.mul isMultiplicative_zeta.natCast) _ isMultiplicative_pow.natCast).mpr ?_
    intro p i hp
    rw [hsum, hpow _ (pow_ne_zero _ hp.ne_zero), Nat.cast_pow]
    exact jordan_sum_prime_pow k p i hp
  rw [← hsum, heq, hpow n hn.ne']
