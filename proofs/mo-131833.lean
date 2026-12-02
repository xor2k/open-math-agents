import OMAStatements.S_mo_131833

open Polynomial

private noncomputable def quadraticNorm (n : ℕ) (A B : ℤ[X]) : ℤ[X] :=
  A ^ 2 - (-1) ^ ((n - 1) / 2) * (n : ℤ[X]) * B ^ 2

private theorem norm_identity_of_mul {n : ℕ} {M P : ℤ[X]} (hM : M ≠ 0)
    (hcycl : cyclotomic n ℤ * M = P)
    (h : ∃ A B, quadraticNorm n A B * M = 4 * P) :
    ∃ A B, 4 * cyclotomic n ℤ = quadraticNorm n A B := by
  obtain ⟨A, B, hAB⟩ := h
  refine ⟨A, B, (mul_left_inj' hM).mp ?_⟩
  rw [mul_assoc, hcycl, hAB]

private theorem prime_product {p : ℕ} (hp : p.Prime) :
    cyclotomic p ℤ * (X - 1) = X ^ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  exact cyclotomic_prime_mul_X_sub_one ℤ p

private theorem prime_norm_identity {p : ℕ} (hp : p.Prime)
    (h : ∃ A B, quadraticNorm p A B * (X - 1) = 4 * (X ^ p - 1)) :
    ∃ A B, 4 * cyclotomic p ℤ = quadraticNorm p A B :=
  norm_identity_of_mul (by simpa using X_sub_C_ne_zero (1 : ℤ)) (prime_product hp) h

private theorem semiprime_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : ¬ q ∣ p) :
    cyclotomic (p * q) ℤ * ((X ^ p - 1) * (X ^ q - 1)) = (X ^ (p * q) - 1) * (X - 1) := by
  have h := congrArg (expand ℤ q) (prime_product hp)
  simp only [map_mul, map_sub, map_pow, expand_X, map_one, ← pow_mul,
    cyclotomic_expand_eq_cyclotomic_mul hq hqp] at h
  calc
    _ = ((cyclotomic (p * q) ℤ * cyclotomic p ℤ) * (X ^ q - 1)) * (X - 1) := by
      rw [← prime_product hp]
      ring
    _ = _ := by rw [h, Nat.mul_comm q p]

private theorem semiprime_norm_identity {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : ¬ q ∣ p)
    (h : ∃ A B, quadraticNorm (p * q) A B * ((X ^ p - 1) * (X ^ q - 1)) =
      4 * ((X ^ (p * q) - 1) * (X - 1))) :
    ∃ A B, 4 * cyclotomic (p * q) ℤ = quadraticNorm (p * q) A B :=
  norm_identity_of_mul (mul_ne_zero
    (by simpa using X_pow_sub_C_ne_zero hp.pos (1 : ℤ))
    (by simpa using X_pow_sub_C_ne_zero hq.pos (1 : ℤ))) (semiprime_product hp hq hqp) h

theorem OMA.solution : type_of% @OMA.S_mo_131833.main := by
  intro n hn ho hs
  change ∃ A B, 4 * cyclotomic n ℤ = quadraticNorm n A B
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hn
  have hodd := Nat.odd_iff.mp ho
  have h9 := (Nat.squarefree_iff_prime_squarefree.mp hs) 3 (by decide)
  have h25 := (Nat.squarefree_iff_prime_squarefree.mp hs) 5 (by decide)
  interval_cases n <;> try omega
  -- Partitioning the primitive roots by the Jacobi symbol gives two conjugate factors.
  -- Twice either factor has the form A + √D * B, where D = (-1)^((n - 1) / 2) * n.
  -- The witnesses below use the coefficients from Newton's identities, with B's sign
  -- chosen freely since only its square enters the norm.
  case' «3» =>
    apply prime_norm_identity (by decide)
    refine ⟨2 * X + 1, 1, ?_⟩
  case' «5» =>
    apply prime_norm_identity (by decide)
    refine ⟨2 * X ^ 2 + X + 2, X, ?_⟩
  case' «7» =>
    apply prime_norm_identity (by decide)
    refine ⟨2 * X ^ 3 + X ^ 2 - X - 2, X ^ 2 + X, ?_⟩
  case' «11» =>
    apply prime_norm_identity (by decide)
    refine ⟨2 * X ^ 5 + X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - X - 2, X ^ 4 + X, ?_⟩
  case' «13» =>
    apply prime_norm_identity (by decide)
    refine ⟨
      2 * X ^ 6 + X ^ 5 + 4 * X ^ 4 - X ^ 3 + 4 * X ^ 2 + X + 2,
      X ^ 5 + X ^ 3 + X,
      ?_⟩
  case' «15» =>
    apply semiprime_norm_identity (p := 3) (q := 5) (by decide) (by decide) (by decide)
    refine ⟨2 * X ^ 4 - X ^ 3 - 4 * X ^ 2 - X + 2, X ^ 3 - X, ?_⟩
  case' «17» =>
    apply prime_norm_identity (by decide)
    refine ⟨
      2 * X ^ 8 + X ^ 7 + 5 * X ^ 6 + 7 * X ^ 5 + 4 * X ^ 4 + 7 * X ^ 3 + 5 * X ^ 2 + X + 2,
      X ^ 7 + X ^ 6 + X ^ 5 + 2 * X ^ 4 + X ^ 3 + X ^ 2 + X,
      ?_⟩
  case' «19» =>
    apply prime_norm_identity (by decide)
    refine ⟨
      2 * X ^ 9 + X ^ 8 - 4 * X ^ 7 + 3 * X ^ 6 + 5 * X ^ 5 - 5 * X ^ 4 - 3 * X ^ 3
        + 4 * X ^ 2 - X - 2,
      X ^ 8 - X ^ 6 + X ^ 5 + X ^ 4 - X ^ 3 + X,
      ?_⟩
  case' «21» =>
    apply semiprime_norm_identity (p := 3) (q := 7) (by decide) (by decide) (by decide)
    refine ⟨
      2 * X ^ 6 - X ^ 5 + 5 * X ^ 4 - 7 * X ^ 3 + 5 * X ^ 2 - X + 2,
      X ^ 5 - X ^ 4 + X ^ 3 - X ^ 2 + X,
      ?_⟩
  case' «23» =>
    apply prime_norm_identity (by decide)
    refine ⟨
      2 * X ^ 11 + X ^ 10 - 5 * X ^ 9 - 8 * X ^ 8 - 7 * X ^ 7 - 4 * X ^ 6 + 4 * X ^ 5
        + 7 * X ^ 4 + 8 * X ^ 3 + 5 * X ^ 2 - X - 2,
      X ^ 10 + X ^ 9 - X ^ 7 - 2 * X ^ 6 - 2 * X ^ 5 - X ^ 4 + X ^ 2 + X,
      ?_⟩
  case' «29» =>
    apply prime_norm_identity (by decide)
    refine ⟨
      2 * X ^ 14 + X ^ 13 + 8 * X ^ 12 - 3 * X ^ 11 + X ^ 10 - 2 * X ^ 9 + 3 * X ^ 8
        + 9 * X ^ 7 + 3 * X ^ 6 - 2 * X ^ 5 + X ^ 4 - 3 * X ^ 3 + 8 * X ^ 2 + X + 2,
      X ^ 13 + X ^ 11 - X ^ 10 + X ^ 8 + X ^ 7 + X ^ 6 - X ^ 4 + X ^ 3 + X,
      ?_⟩
  case' «31» =>
    apply prime_norm_identity (by decide)
    refine ⟨
      2 * X ^ 15 + X ^ 14 - 7 * X ^ 13 - 11 * X ^ 12 + 2 * X ^ 11 + 8 * X ^ 10 - 3 * X ^ 9
        - 5 * X ^ 8 + 5 * X ^ 7 + 3 * X ^ 6 - 8 * X ^ 5 - 2 * X ^ 4 + 11 * X ^ 3 + 7 * X ^ 2 - X
        - 2,
      X ^ 14 + X ^ 13 - X ^ 12 - 2 * X ^ 11 + X ^ 9 - X ^ 8 - X ^ 7 + X ^ 6 - 2 * X ^ 4
        - X ^ 3 + X ^ 2 + X,
      ?_⟩
  case' «33» =>
    apply semiprime_norm_identity (p := 3) (q := 11) (by decide) (by decide) (by decide)
    refine ⟨
      2 * X ^ 10 - X ^ 9 + 8 * X ^ 8 + 5 * X ^ 7 + 2 * X ^ 6 + 14 * X ^ 5 + 2 * X ^ 4
        + 5 * X ^ 3 + 8 * X ^ 2 - X + 2,
      X ^ 9 + X ^ 7 + 2 * X ^ 6 + 2 * X ^ 4 + X ^ 3 + X,
      ?_⟩
  case' «35» =>
    apply semiprime_norm_identity (p := 5) (q := 7) (by decide) (by decide) (by decide)
    refine ⟨
      2 * X ^ 12 - X ^ 11 - 9 * X ^ 10 + 13 * X ^ 9 - 5 * X ^ 8 - 13 * X ^ 7 + 24 * X ^ 6
        - 13 * X ^ 5 - 5 * X ^ 4 + 13 * X ^ 3 - 9 * X ^ 2 - X + 2,
      X ^ 11 - X ^ 10 - X ^ 9 + 3 * X ^ 8 - 3 * X ^ 7 + 3 * X ^ 5 - 3 * X ^ 4 + X ^ 3 + X ^ 2
        - X,
      ?_⟩
  all_goals
    try simp only [Nat.reduceMul]
    simp only [quadraticNorm, Nat.reduceSub, Nat.reduceDiv]
    ring
