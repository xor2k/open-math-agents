import OMAStatements.S_mo_220105

open OMA.S_mo_220105

theorem OMA.solution : type_of% @OMA.S_mo_220105.main := by
  have formula (n : ℕ) (hn : n ≠ 0) :
      meanPrimeFactor n =
        ⌊(n : ℝ) ^ ((1 : ℝ) / (ArithmeticFunction.cardFactors n : ℝ))⌋₊ := by
    rw [meanPrimeFactor, Nat.prod_primeFactorsList hn, ArithmeticFunction.cardFactors_apply]
  have primePower (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
      meanPrimeFactor (p ^ k) = p := by
    have hk₀ : k ≠ 0 := by omega
    rw [formula (p ^ k) (pow_ne_zero k hp.ne_zero),
      ArithmeticFunction.cardFactors_apply_prime_pow hp, Nat.cast_pow, one_div,
      Real.pow_rpow_inv_natCast (Nat.cast_nonneg p) hk₀, Nat.floor_natCast]
  refine ⟨?_, ?_, primePower, fun n hn => formula n (by omega)⟩
  · have factors : List.Perm [2, 2, 5, 5, 5, 13] (6500 : ℕ).primeFactorsList := by
      refine Nat.primeFactorsList_unique (by decide) ?_
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have count : ArithmeticFunction.cardFactors 6500 = 6 :=
      factors.length_eq.symm
    rw [formula 6500 (by decide), count, Nat.floor_eq_iff' (by decide : (4 : ℕ) ≠ 0)]
    change (4 : ℝ) ≤ (6500 : ℝ) ^ ((1 : ℝ) / (6 : ℕ)) ∧
      (6500 : ℝ) ^ ((1 : ℝ) / (6 : ℕ)) < (4 : ℝ) + 1
    constructor
    · rw [one_div, ← Real.pow_rpow_inv_natCast (x := (4 : ℝ)) (n := 6)
        (by norm_num) (by decide)]
      exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
    · rw [show (4 : ℝ) + 1 = 5 by norm_num, one_div,
        ← Real.pow_rpow_inv_natCast (x := (5 : ℝ)) (n := 6) (by norm_num) (by decide)]
      exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by positivity)
  · intro p hp
    simpa only [pow_one] using primePower p 1 hp le_rfl
