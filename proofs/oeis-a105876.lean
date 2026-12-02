import OMAStatements.S_oeis_a105876

open OMA.S_oeis_a105876

private theorem neg_four_maximal_exponent (k : ℕ) (hk : ∃ b : ℤ, b ^ k = -4) :
    k ≤ 1 := by
  obtain ⟨b, hb⟩ := hk
  by_contra! hk
  have habs : b.natAbs ^ k = 4 := by
    simpa using congrArg Int.natAbs hb
  have hbase : 2 ≤ b.natAbs := by
    by_contra! hsmall
    have hcases : b.natAbs = 0 ∨ b.natAbs = 1 := by omega
    rcases hcases with hzero | hone
    · simp [hzero, show k ≠ 0 by omega] at habs
    · simp [hone] at habs
  have hk₂ : k = 2 := by
    by_contra hne
    have hthree : 3 ≤ k := by omega
    have hlarge : (2 : ℕ) ^ 3 ≤ b.natAbs ^ k :=
      (Nat.pow_le_pow_right (by decide) hthree).trans (Nat.pow_le_pow_left hbase k)
    omega
  subst k
  have hnonneg : 0 ≤ b ^ 2 := sq_nonneg b
  rw [hb] at hnonneg
  norm_num at hnonneg

theorem OMA.solution : type_of% @OMA.S_oeis_a105876.main := by
  intro artin
  have hnonsquare : ¬ IsSquare (-4 : ℤ) := by
    rintro ⟨b, hb⟩
    nlinarith [sq_nonneg b]
  have hdensity : artinDensity 1 (-1) = artinConstant := by
    rw [artinDensity, if_neg (by decide : ¬ (-1 : ℤ) % 4 = 1)]
    unfold artinFactor artinConstant
    apply congrArg (fun f : Nat.Primes → ℝ => ∏' q, f q)
    funext q
    simp [Nat.dvd_one, q.property.ne_one]
  simpa only [hdensity] using
    artin (-4) 1 (-1) 2 (by decide) hnonsquare ⟨-4, by simp⟩
      neg_four_maximal_exponent (by exact (isUnit_one.neg : IsUnit (-1 : ℤ)).squarefree)
      (by norm_num)
