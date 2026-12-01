import OMAStatements.S_arxiv_2606_31649

open Finset
open OMA.S_arxiv_2606_31649 (smoothRange)
open scoped BigOperators

private theorem inv_sqrt_add_one_le (t : ℝ) (ht : 0 ≤ t) :
    1 / Real.sqrt (t + 1) ≤ 2 * (Real.sqrt (t + 1) - Real.sqrt t) := by
  have ht' : 0 < t + 1 := by linarith
  apply (div_le_iff₀ (Real.sqrt_pos.mpr ht')).mpr
  nlinarith only [Real.sq_sqrt ht, Real.sq_sqrt ht'.le,
    sq_nonneg (Real.sqrt (t + 1) - Real.sqrt t)]

private theorem sum_inv_sqrt_le (N : ℕ) :
    ∑ n ∈ Ioc 0 N, 1 / Real.sqrt (n : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le N), Nat.cast_succ]
      linarith only [ih, inv_sqrt_add_one_le (N : ℝ) (Nat.cast_nonneg N)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_31649.main := by
  classical
  intro F hmul hF hsf c₀ hc₀ hprime x z hx hz
  let N := ⌊Real.log x⌋₊
  let primes := Nat.primesLE N
  let w (n : ℕ) := F n * Real.sqrt (n : ℝ)
  have hw (n : ℕ) : 0 ≤ w n := mul_nonneg (hF n) (Real.sqrt_nonneg _)
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hmem {n : ℕ} (hn : n ∈ smoothRange x z) :
      z ≤ (n : ℝ) ∧ ∀ p, Nat.Prime p → p ∣ n → (p : ℝ) ≤ Real.log x := by
    unfold smoothRange at hn
    obtain ⟨_, hnz, _, hnp⟩ := mem_filter.mp hn
    exact ⟨hnz, hnp⟩
  have hw_prime {p : ℕ} (hp : Nat.Prime p) : w p ≤ c₀ * (1 / Real.sqrt (p : ℝ)) := by
    have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    have hsqrt := Real.sqrt_pos.mpr hp'
    calc
      w p ≤ c₀ / (p : ℝ) * Real.sqrt (p : ℝ) :=
        mul_le_mul_of_nonneg_right (hprime p hp) hsqrt.le
      _ = c₀ * (1 / Real.sqrt (p : ℝ)) := by
        rw [div_mul_eq_mul_div, mul_one_div, div_eq_div_iff hp'.ne' hsqrt.ne',
          mul_assoc, Real.mul_self_sqrt hp'.le]
  have hrecip : ∑ p ∈ primes, 1 / Real.sqrt (p : ℝ) ≤ 2 * Real.sqrt (Real.log x) := calc
    _ ≤ ∑ n ∈ Ioc 0 N, 1 / Real.sqrt (n : ℝ) := by
      refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun n _ _ => by positivity)
      obtain ⟨hp', hprime⟩ := Nat.mem_primesLE.mp hp
      exact mem_Ioc.mpr ⟨hprime.pos, hp'⟩
    _ ≤ 2 * Real.sqrt (N : ℝ) := sum_inv_sqrt_le N
    _ ≤ 2 * Real.sqrt (Real.log x) := by
      gcongr
      exact Nat.floor_le hlog
  have hprimes : ∑ p ∈ primes, w p ≤ 2 * c₀ * Real.sqrt (Real.log x) := calc
    _ ≤ ∑ p ∈ primes, c₀ * (1 / Real.sqrt (p : ℝ)) :=
      sum_le_sum fun p hp => hw_prime (Nat.mem_primesLE.mp hp).2
    _ = c₀ * (∑ p ∈ primes, 1 / Real.sqrt (p : ℝ)) := (mul_sum ..).symm
    _ ≤ c₀ * (2 * Real.sqrt (Real.log x)) := mul_le_mul_of_nonneg_left hrecip hc₀.le
    _ = 2 * c₀ * Real.sqrt (Real.log x) := by ring
  let s := (smoothRange x z).filter Squarefree
  have hprod {n : ℕ} (hn : Squarefree n) : ∏ p ∈ n.primeFactors, w p = w n := by
    have hsqrt : (∏ p ∈ n.primeFactors, Real.sqrt (p : ℝ)) = Real.sqrt (n : ℝ) := by
      rw [← Real.sqrt_prod n.primeFactors (fun p _ => Nat.cast_nonneg p), ← Nat.cast_prod,
        Nat.prod_primeFactors_of_squarefree hn]
    simp only [w, prod_mul_distrib, hmul.prod_primeFactors hn, hsqrt]
  have hsub : s.image Nat.primeFactors ⊆ primes.powerset := by
    intro t ht
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ht
    refine mem_powerset.mpr (fun p hp => ?_)
    obtain ⟨hp', hpn, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ((hmem (mem_filter.mp hn).1).2 p hp' hpn), hp'⟩
  have hz' : 0 < z := by linarith
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hz')).mpr
  calc
    (∑ n ∈ smoothRange x z, F n) * Real.sqrt z =
        ∑ n ∈ smoothRange x z, F n * Real.sqrt z := sum_mul ..
    _ ≤ ∑ n ∈ smoothRange x z, w n :=
      sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hmem hn).1) (hF n)
    _ = ∑ n ∈ s, w n := by
      change _ = ∑ n ∈ (smoothRange x z).filter Squarefree, w n
      rw [sum_filter]
      refine sum_congr rfl (fun n _ => ?_)
      by_cases hn : Squarefree n
      · simp [hn]
      · simp [hn, w, hsf n hn]
    _ = ∑ n ∈ s, ∏ p ∈ n.primeFactors, w p :=
      sum_congr rfl fun n hn => (hprod (mem_filter.mp hn).2).symm
    _ = ∑ t ∈ s.image Nat.primeFactors, ∏ p ∈ t, w p := by
      symm
      refine sum_image (fun m hm n hn h => ?_)
      rw [← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hm).2,
        ← Nat.prod_primeFactors_of_squarefree (mem_filter.mp hn).2, h]
    _ ≤ ∑ t ∈ primes.powerset, ∏ p ∈ t, w p :=
      sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => prod_nonneg fun p _ => hw p
    _ = ∏ p ∈ primes, (1 + w p) := (prod_one_add primes).symm
    _ ≤ Real.exp (∑ p ∈ primes, w p) := Real.prod_one_add_le_exp_sum primes hw
    _ ≤ Real.exp (2 * c₀ * Real.sqrt (Real.log x)) := Real.exp_le_exp.mpr hprimes
