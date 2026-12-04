import OMAStatements.S_mo_141003
open OMA.S_mo_141003

def mo141003_term (n : ℕ) : ℚ :=
  (ArithmeticFunction.moebius n : ℚ) / (n : ℚ) ^ 2

lemma mo141003_term_mul {a b : ℕ} (h : a.Coprime b) :
    mo141003_term (a * b) = mo141003_term a * mo141003_term b := by
  simp only [mo141003_term, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h,
    Int.cast_mul, Nat.cast_mul, mul_pow, div_mul_div_comm]

lemma mo141003_sum_mul {a b : ℕ} (h : a.Coprime b) :
    ∑ r ∈ (a * b).divisors, mo141003_term r =
      (∑ r ∈ a.divisors, mo141003_term r) * (∑ r ∈ b.divisors, mo141003_term r) := by
  rw [h.divisors_mul, Finset.sum_map]
  change ∑ x ∈ (a.divisors ×ˢ b.divisors).attach, mo141003_term (x.val.1 * x.val.2) = _
  rw [Finset.sum_attach _ (fun x : ℕ × ℕ => mo141003_term (x.1 * x.2)),
    Finset.sum_product, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  exact mo141003_term_mul
    ((h.coprime_dvd_left (Nat.dvd_of_mem_divisors hx)).coprime_dvd_right
      (Nat.dvd_of_mem_divisors hy))

lemma mo141003_sum_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    ∑ r ∈ (p ^ k).divisors, mo141003_term r = 1 - 1 / (p : ℚ) ^ 2 := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  change ∑ i ∈ Finset.range (k + 1), mo141003_term (p ^ i) = _
  cases k with
  | zero => omega
  | succ k =>
    clear hk
    induction k with
    | zero =>
      simp [Finset.sum_range_succ, mo141003_term, ArithmeticFunction.moebius_apply_prime hp,
        sub_eq_add_neg, neg_div]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hmu : ArithmeticFunction.moebius (p ^ (k.succ.succ)) = 0 := by
        rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), if_neg (by omega)]
      simp [mo141003_term, hmu]

theorem OMA.solution : type_of% @OMA.S_mo_141003.main := by
  intro d hd
  change (∑ r ∈ d.divisors, mo141003_term r) =
    ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℚ) ^ 2)
  induction d using Nat.recOnPrimePow with
  | zero => omega
  | one => simp [mo141003_term]
  | prime_pow_mul a p k hp hpa hk ih =>
    have ha : a ≠ 0 := by
      intro ha
      apply hpa
      simp [ha]
    have hpk : p ^ k ≠ 0 := pow_ne_zero _ hp.ne_zero
    have hc : (p ^ k).Coprime a := (hp.coprime_iff_not_dvd.mpr hpa).pow_left k
    have hdis : Disjoint (p ^ k).primeFactors a.primeFactors := by
      rw [Nat.primeFactors_pow _ hk.ne', hp.primeFactors, Finset.disjoint_singleton_left]
      exact fun h => hpa (Nat.dvd_of_mem_primeFactors h)
    rw [mo141003_sum_mul hc, mo141003_sum_pow hp hk, ih (Nat.pos_of_ne_zero ha),
      Nat.primeFactors_mul hpk ha, Finset.prod_union hdis,
      Nat.primeFactors_pow _ hk.ne', hp.primeFactors, Finset.prod_singleton]
