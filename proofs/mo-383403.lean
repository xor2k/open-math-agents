import OMAStatements.S_mo_383403

open OMA.S_mo_383403

-- adapted from `B2_g_mul_coprime` in proofs/oeis-a138313.lean
private theorem cycleCoefficient_mul {C : ℕ → ℕ → Type*} {m n : ℕ}
    (hmn : m.Coprime n) :
    cycleCoefficient C (m * n) = cycleCoefficient C m * cycleCoefficient C n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [cycleCoefficient]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [cycleCoefficient]
  simp only [cycleCoefficient, if_neg (mul_ne_zero hm hn), if_neg hm, if_neg hn]
  rw [Nat.factorization_mul_of_coprime hmn,
    Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors]

-- adapted from `primeExtension_power` in proofs/Erdos239.erdos_239.R1.H2.R1.H2.lean
private theorem cycleCoefficient_prime_pow (C : ℕ → ℕ → Type*)
    (empty : ∀ p, Nat.card (C p 0) = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    cycleCoefficient C (p ^ k) = Nat.card (C p k) := by
  rw [cycleCoefficient, if_neg (pow_ne_zero k hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index (empty p)]

theorem OMA.solution : type_of% @OMA.S_mo_383403.main := by
  intro C _ empty s hs
  let f : ℕ → ℂ := fun n => (cycleCoefficient C n : ℂ) * (n : ℂ) ^ (-s)
  have hzero : f 0 = 0 := by simp [f, cycleCoefficient]
  have hone : f 1 = 1 := by simp [f, cycleCoefficient]
  have hmul {m n : ℕ} (hmn : m.Coprime n) : f (m * n) = f m * f n := by
    simp only [f, cycleCoefficient_mul hmn, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ac_rfl
  have hlocal (p : Nat.Primes) (k : ℕ) :
      f ((p : ℕ) ^ k) = (Nat.card (C p k) : ℂ) * (p : ℕ) ^ (-(k : ℂ) * s) := by
    dsimp only [f]
    rw [cycleCoefficient_prime_pow C empty p.prop, Nat.cast_pow, neg_mul, ← mul_neg,
      Complex.natCast_cpow_natCast_mul]
  simpa only [hlocal] using EulerProduct.eulerProduct_tprod hone (fun {_ _} => hmul) hs hzero
