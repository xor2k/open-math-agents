import OMAStatements.S_mo_488750

open Finset
open scoped BigOperators

private theorem two_pow_primeFactors_card_le (n : ℕ) (hn : n ≠ 0) :
    (2 : ℝ) ^ n.primeFactors.card ≤ (n.divisors.card : ℝ) := by
  have h : 2 ^ n.primeFactors.card ≤ n.divisors.card := by
    rw [← Finset.prod_const, Nat.card_divisors hn]
    apply Finset.prod_le_prod'
    intro p hp
    have hmem : p ∈ n.factorization.support := by simpa only [Nat.support_factorization] using hp
    have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
    omega
  exact_mod_cast h

private theorem sum_divisor_counts_le (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ)) ≤ (N : ℝ) * (1 + Real.log N) := by
  let s := Icc 1 N
  have hdivisors (n : ℕ) (hn : n ∈ s) : n.divisors = s.filter (· ∣ n) := by
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    ext d
    constructor
    · intro hd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        (Nat.divisor_le hd).trans hn₂⟩, Nat.dvd_of_mem_divisors hd⟩
    · intro hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, by omega⟩
  have hcard (d : ℕ) (hd : d ∈ s) : (s.filter (d ∣ ·)).card ≤ N / d := by
    have hdpos : 0 < d := (mem_Icc.mp hd).1
    calc
      _ ≤ (Icc 1 (N / d)).card := by
        refine card_le_card_of_injOn (fun n => n / d) ?_ ?_
        · intro n hn
          obtain ⟨hn, hdvd⟩ := mem_filter.mp (mem_coe.mp hn)
          obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
          exact mem_coe.mpr (mem_Icc.mpr
            ⟨Nat.div_pos (Nat.le_of_dvd hn₁ hdvd) hdpos, Nat.div_le_div_right hn₂⟩)
        · intro m hm n hn heq
          have hm' := Nat.div_mul_cancel (mem_filter.mp (mem_coe.mp hm)).2
          have hn' := Nat.div_mul_cancel (mem_filter.mp (mem_coe.mp hn)).2
          exact hm'.symm.trans ((congrArg (· * d) heq).trans hn')
      _ = N / d := by simp [Nat.card_Icc]
  calc
    (∑ n ∈ s, (n.divisors.card : ℝ)) = ∑ n ∈ s, ∑ d ∈ s, if d ∣ n then (1 : ℝ) else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [hdivisors n hn, ← sum_filter]
      simp
    _ = ∑ d ∈ s, ((s.filter (d ∣ ·)).card : ℝ) := by
      rw [sum_comm]
      simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ d ∈ s, (N : ℝ) * (d : ℝ)⁻¹ := by
      apply sum_le_sum
      intro d hd
      rw [← div_eq_mul_inv]
      exact (Nat.cast_le.mpr (hcard d hd)).trans Nat.cast_div_le
    _ = (N : ℝ) * (harmonic N : ℝ) := by
      simp only [s, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, mul_sum]
    _ ≤ (N : ℝ) * (1 + Real.log N) :=
      mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_488750.main := by
  intro x hx
  let N := ⌊x⌋₊ + 2
  let P := (range (⌊x⌋₊ + 1)).filter Nat.Prime
  change (∑ p ∈ P, (2 : ℝ) ^ (p + 2).primeFactors.card * Real.sqrt (p + 2) * Real.log p) ≤
    Real.sqrt N * Real.log x * N * (1 + Real.log N)
  have hple (p : ℕ) (hp : p ∈ P) : p ≤ ⌊x⌋₊ :=
    Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
  have hshift (p : ℕ) (hp : p ∈ P) : p + 2 ≤ N := Nat.add_le_add_right (hple p hp) 2
  have hcount : (∑ p ∈ P, ((p + 2).divisors.card : ℝ)) ≤ ∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) := by
    rw [← sum_image (f := fun n : ℕ => (n.divisors.card : ℝ)) (by
      intro a _ b _ hab
      exact Nat.add_right_cancel hab)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      exact mem_Icc.mpr ⟨by omega, hshift p hp⟩
    · intro n _ _
      positivity
  have hxlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  calc
    _ ≤ ∑ p ∈ P, (Real.sqrt N * Real.log x) * ((p + 2).divisors.card : ℝ) := by
      apply sum_le_sum
      intro p hp
      have hp₁ : (1 : ℝ) ≤ p := by
        exact_mod_cast (mem_filter.mp hp).2.one_lt.le
      have hpx : (p : ℝ) ≤ x := (Nat.cast_le.mpr (hple p hp)).trans (Nat.floor_le (by linarith))
      have hsqrt : Real.sqrt (p + 2) ≤ Real.sqrt N :=
        Real.sqrt_le_sqrt (by exact_mod_cast hshift p hp)
      have hlog := Real.log_le_log (by linarith : 0 < (p : ℝ)) hpx
      calc
        _ ≤ ((p + 2).divisors.card : ℝ) * Real.sqrt N * Real.log x :=
          mul_le_mul (mul_le_mul (two_pow_primeFactors_card_le _ (by omega)) hsqrt
            (Real.sqrt_nonneg _) (by positivity)) hlog (Real.log_nonneg hp₁) (by positivity)
        _ = _ := by ring
    _ = (Real.sqrt N * Real.log x) * ∑ p ∈ P, ((p + 2).divisors.card : ℝ) := by rw [mul_sum]
    _ ≤ (Real.sqrt N * Real.log x) * ((N : ℝ) * (1 + Real.log N)) :=
      mul_le_mul_of_nonneg_left (hcount.trans (sum_divisor_counts_le N))
        (mul_nonneg (Real.sqrt_nonneg _) hxlog)
    _ = _ := by ring
