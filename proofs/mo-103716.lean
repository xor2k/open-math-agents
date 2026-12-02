import OMAStatements.S_mo_103716

open Filter Topology Finset

namespace OMA.S_mo_103716

private noncomputable def weight (p : ℕ) : ℝ :=
  ∑ d ∈ p.divisors, (d.totient : ℝ) * (2 : ℝ) ^ (p / d)

private noncomputable def factor (p : ℕ) : ℝ :=
  weight p / (2 * ((2 : ℝ) ^ p - 1))

private lemma factor_nonneg (p : ℕ) : 0 ≤ factor p := by
  have hpow : (1 : ℝ) ≤ 2 ^ p := one_le_pow₀ (by norm_num)
  unfold factor weight
  positivity

/-- The divisor (1) contributes (2^p), and all other exponents are at most
(lfloor p/2
floor). -/
private lemma weight_bound (p : ℕ) (hp : 1 ≤ p) :
    weight p ≤ (2 : ℝ) ^ p + (p : ℝ) * (2 : ℝ) ^ (p / 2) := by
  have h1 : 1 ∈ p.divisors := Nat.mem_divisors.mpr ⟨one_dvd p, by omega⟩
  unfold weight
  rw [← Finset.sum_erase_add _ _ h1]
  simp only [Nat.totient_one, Nat.cast_one, Nat.div_one, one_mul]
  rw [add_comm ((2 : ℝ) ^ p)]
  apply add_le_add_left
  calc
    (∑ d ∈ p.divisors.erase 1, (d.totient : ℝ) * (2 : ℝ) ^ (p / d))
        ≤ ∑ d ∈ p.divisors.erase 1, (d.totient : ℝ) * (2 : ℝ) ^ (p / 2) := by
      apply Finset.sum_le_sum
      intro d hd
      have hdpos := Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd)
      have hdne := Finset.ne_of_mem_erase hd
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (Nat.div_le_div_left (by omega) (by decide)))
        (by positivity)
    _ ≤ ∑ d ∈ p.divisors, (d.totient : ℝ) * (2 : ℝ) ^ (p / 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun d _ _ => by positivity
    _ = (p : ℝ) * (2 : ℝ) ^ (p / 2) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_totient]

private lemma linear_le_pow (k : ℕ) (hk : 6 ≤ k) : 4 * (2 * k + 1) ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      rw [pow_succ]
      omega

private lemma factor_bound (p : ℕ) (hp : 12 ≤ p) : factor p ≤ 3 / 4 := by
  have hlin : (4 : ℝ) * p ≤ (2 : ℝ) ^ (p / 2) := by
    exact_mod_cast (show 4 * p ≤ 2 ^ (p / 2) from
      (show 4 * p ≤ 4 * (2 * (p / 2) + 1) by omega).trans
        (linear_le_pow _ (by omega)))
  have hpow : (2 : ℝ) ^ (p / 2) * (2 : ℝ) ^ (p / 2) ≤ 2 ^ p := by
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsmall : (p : ℝ) * (2 : ℝ) ^ (p / 2) ≤ (2 : ℝ) ^ p / 4 := by
    have hmul := (mul_le_mul_of_nonneg_right hlin (by positivity)).trans hpow
    linarith
  have hlarge : (8 : ℝ) ≤ 2 ^ p := by
    calc
      (8 : ℝ) = 2 ^ (3 : ℕ) := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold factor
  apply (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (2 ^ p - 1))).mpr
  linarith [weight_bound p (by omega)]

-- adapted from `pow_le_two_mul_factorial` in ChebyshevBias.knapowski_turan_natural_density_false.R1.H3.lean
private lemma prod_Icc_cast (n : ℕ) : (∏ p ∈ Icc 1 n, (p : ℝ)) = n.factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma ratio_eq_prod (n : ℕ) :
    (∏ p ∈ Icc 1 n, N p 2) /
        ((2 : ℝ) ^ n / (n.factorial : ℝ) *
          ∏ p ∈ Icc 1 n, (1 - (2 : ℝ) ^ p) / (1 - (2 : ℝ))) =
      ∏ p ∈ Icc 1 n, factor p := by
  have hnorm : (∏ p ∈ Icc 1 n, (2 : ℝ) / p) = (2 : ℝ) ^ n / (n.factorial : ℝ) := by
    rw [Finset.prod_div_distrib, prod_Icc_cast, Finset.prod_const, Nat.card_Icc]
    congr 2
  rw [← hnorm, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp0 : (p : ℝ) ≠ 0 := by
    exact_mod_cast (show p ≠ 0 by have := (Finset.mem_Icc.mp hp).1; omega)
  have hN : N p 2 = (1 / (p : ℝ)) * weight p := by simp [N, weight]
  rw [hN, factor]
  rw [show (1 - (2 : ℝ) ^ p) / (1 - 2) = 2 ^ p - 1 by ring]
  rw [show (2 : ℝ) / p * (2 ^ p - 1) = (1 / p) * (2 * (2 ^ p - 1)) by ring]
  exact mul_div_mul_left _ _ (by positivity)

private lemma prod_tendsto_zero :
    Tendsto (fun n : ℕ => ∏ p ∈ Icc 1 n, factor p) atTop (𝓝 0) := by
  let P (n : ℕ) : ℝ := ∏ p ∈ Icc 1 n, factor p
  have hnonneg (n : ℕ) : 0 ≤ P n :=
    Finset.prod_nonneg fun p _ => factor_nonneg p
  have hbound (k : ℕ) : P (k + 12) ≤ P 12 * (3 / 4 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          P (k + 1 + 12) = P (k + 12) * factor (k + 12 + 1) := by
            rw [show k + 1 + 12 = k + 12 + 1 by omega]
            exact Finset.prod_Icc_succ_top (by omega) _
          _ ≤ P (k + 12) * (3 / 4) :=
            mul_le_mul_of_nonneg_left (factor_bound _ (by omega)) (hnonneg _)
          _ ≤ P 12 * (3 / 4 : ℝ) ^ (k + 1) := by
            rw [pow_succ, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right ih (by norm_num)
  have hlim : Tendsto (fun k : ℕ => P 12 * (3 / 4 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 3 / 4 by norm_num)
        (by norm_num)).const_mul (P 12)
  exact (tendsto_add_atTop_iff_nat 12).mp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k => hnonneg (k + 12)) hbound)

end OMA.S_mo_103716

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_103716.main) := by
  intro h
  have h1 := h 2 (by decide)
  push_cast at h1
  simp only [OMA.S_mo_103716.ratio_eq_prod] at h1
  have heq := tendsto_nhds_unique OMA.S_mo_103716.prod_tendsto_zero h1
  norm_num at heq
