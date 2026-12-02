import OMAStatements.S_oeis_a401236

namespace OMA.P_oeis_a401236

open OMA.S_oeis_a401236

private theorem primeAt_prime (i : ℕ) : (primeAt i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem primeWeight_succ (i : ℕ) :
    primeWeight (i + 1) = primeWeight i * primeAt i :=
  Finset.prod_range_succ _ _

private theorem lt_primeWeight (i : ℕ) : i < primeWeight i := by
  induction i with
  | zero => simp [primeWeight]
  | succ i ih =>
      rw [primeWeight_succ]
      calc
        i + 1 < primeWeight i + primeWeight i := by omega
        _ = primeWeight i * 2 := (Nat.mul_two _).symm
        _ ≤ primeWeight i * primeAt i :=
          Nat.mul_le_mul_left _ (primeAt_prime i).two_le

-- As in oeis-a399369, multiplication concatenates the lists of prime factors up to permutation.
private theorem primorialLog_mul {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) :
    primorialLog (x * y) = primorialLog x + primorialLog y := by
  unfold primorialLog
  rw [((Nat.perm_primeFactorsList_mul hx hy).map _).sum_eq, List.map_append, List.sum_append]

private theorem primorialLog_primeAt_pow (i e : ℕ) :
    primorialLog (primeAt i ^ e) = e * primeWeight i := by
  have hcount : Nat.count Nat.Prime (primeAt i) = i :=
    Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
  simp [primorialLog, (primeAt_prime i).primeFactorsList_pow, List.map_replicate, hcount]

private theorem primorialLog_prod (m k : ℕ) :
    primorialLog (∏ i ∈ Finset.range k, primeAt i ^ primeDigit m i) =
      ∑ i ∈ Finset.range k, primeDigit m i * primeWeight i := by
  induction k with
  | zero => simp [primorialLog]
  | succ k ih =>
      have hprod : (∏ i ∈ Finset.range k, primeAt i ^ primeDigit m i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (primeAt_prime i).ne_zero
      rw [Finset.prod_range_succ, Finset.sum_range_succ,
        primorialLog_mul hprod (pow_ne_zero _ (primeAt_prime k).ne_zero),
        ih, primorialLog_primeAt_pow]

-- The first k digits account for the part of m below the quotient at weight k.
private theorem sum_digits_add_quotient (m k : ℕ) :
    (∑ i ∈ Finset.range k, primeDigit m i * primeWeight i) +
      m / primeWeight k * primeWeight k = m := by
  induction k with
  | zero => simp [primeWeight]
  | succ k ih =>
      have hsplit :
          primeDigit m k * primeWeight k + m / primeWeight (k + 1) * primeWeight (k + 1) =
            m / primeWeight k * primeWeight k := by
        rw [primeDigit, primeWeight_succ, ← Nat.div_div_eq_div_mul]
        calc
          _ = (m / primeWeight k % primeAt k +
              primeAt k * (m / primeWeight k / primeAt k)) * primeWeight k := by ring
          _ = _ := by rw [Nat.mod_add_div]
      rw [Finset.sum_range_succ, add_assoc, hsplit, ih]

private theorem primorialLog_exp (m : ℕ) : primorialLog (primorialExp m) = m := by
  rw [primorialExp, primorialLog_prod]
  simpa [Nat.div_eq_of_lt (lt_primeWeight m)] using sum_digits_add_quotient m m

end OMA.P_oeis_a401236

theorem OMA.solution : type_of% @OMA.S_oeis_a401236.main := by
  intro n
  rw [OMA.S_oeis_a401236.a, OMA.P_oeis_a401236.primorialLog_exp]
  exact (Nat.find_spec (Nat.exists_infinite_primes (OMA.S_oeis_a401236.primeWeight n + 2))).2
