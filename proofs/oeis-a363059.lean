import OMAStatements.S_oeis_a363059

namespace A363059

private def a : Fin 3 → ℕ := ![1, 2, 128]
private def b : Fin 3 → ℕ := ![0, 1, 1]

private theorem admissible (p : ℕ) (hp : p.Prime) :
    ∃ n, ∀ i, ¬ p ∣ a i * n + b i := by
  -- The products of the three forms at 1 and 2 are coprime.
  by_cases h : p ∣ 387
  · have h' : ¬ p ∣ 2570 := by
      intro hd
      have hg := Nat.dvd_gcd h hd
      change p ∣ 1 at hg
      exact hp.ne_one (Nat.dvd_one.mp hg)
    refine ⟨2, fun i hi => h' (hi.trans ?_)⟩
    fin_cases i <;> decide
  · refine ⟨1, fun i hi => h (hi.trans ?_)⟩
    fin_cases i <;> decide

private theorem count_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p ^ e).divisors.card = e + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

private theorem good_family {q : ℕ} (hq : q.Prime) (hlarge : 2 < q)
    (hp : (2 * q + 1).Prime) (hr : (128 * q + 1).Prime) :
    OMA.S_oeis_a363059.Good (2 * (2 * q + 1) * (128 * q + 1)) := by
  have h2p := (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  have h2r := (Nat.coprime_primes Nat.prime_two hr).2 (by omega)
  have hpr := (Nat.coprime_primes hp hr).2 (by omega)
  have h2q := (Nat.coprime_primes Nat.prime_two hq).2 (by omega)
  have htot : Nat.totient (2 * (2 * q + 1) * (128 * q + 1)) = 2 ^ 8 * q ^ 2 := by
    rw [Nat.totient_mul (h2r.mul_left hpr), Nat.totient_mul h2p,
      Nat.totient_prime Nat.prime_two, Nat.totient_prime hp, Nat.totient_prime hr]
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
    ring
  refine ⟨by positivity, ?_⟩
  rw [htot, mul_pow, mul_pow,
    ((h2r.pow 2 2).mul_left (hpr.pow 2 2)).card_divisors_mul,
    (h2p.pow 2 2).card_divisors_mul, (h2q.pow 8 2).card_divisors_mul,
    count_prime_pow Nat.prime_two, count_prime_pow hp, count_prime_pow hr,
    count_prime_pow Nat.prime_two, count_prime_pow hq]

end A363059

open A363059 in
theorem OMA.solution : type_of% @OMA.S_oeis_a363059.main := by
  intro hd
  have hinf := hd a b (by intro i; fin_cases i <;> decide) admissible
  apply Set.infinite_of_forall_exists_gt
  intro m
  obtain ⟨q, hq, hmq⟩ := hinf.exists_gt (max m 2)
  change ∀ i, (a i * q + b i).Prime at hq
  have hq' : q.Prime := by simpa [a, b] using hq 0
  have hp : (2 * q + 1).Prime := hq 1
  have hr : (128 * q + 1).Prime := hq 2
  refine ⟨2 * (2 * q + 1) * (128 * q + 1),
    good_family hq' (lt_of_le_of_lt (le_max_right m 2) hmq) hp hr, ?_⟩
  exact (lt_of_le_of_lt (le_max_left m 2) hmq).trans_le
    ((show q ≤ 2 * (2 * q + 1) by omega).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
