-- Credit: @GusEllerm
import OMAReductions.R_mo_291908_R1_H3_R1

open Finset

namespace OMA_mo_291908_R1_H3_R1_H2

private lemma two_mul_div_sub_le_one (n m : ℕ) : (2 * n) / m ≤ 2 * (n / m) + 1 := by
  by_cases hm : m = 0
  · subst hm; simp
  have h1 : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
  have h2 : n % m < m := Nat.mod_lt n (Nat.pos_of_ne_zero hm)
  have h3 : 2 * n < m * (2 * (n / m) + 2) := by nlinarith
  have h4 : (2 * n) / m < 2 * (n / m) + 2 := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hm)).mpr (by linarith)
  omega

/-- Every prime power dividing `C(2n, n)` is at most `2n`. -/
private lemma pow_factorization_choose_le {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    p ^ ((Nat.choose (2 * n) n).factorization p) ≤ 2 * n := by
  have : Fact p.Prime := ⟨hp⟩
  have hch_pos : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
  have hfac_n : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hmul : Nat.choose (2 * n) n * (n.factorial * n.factorial) = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    have hsub : 2 * n - n = n := by omega
    rw [hsub] at h
    linarith
  have hvp : padicValNat p (Nat.choose (2 * n) n) + 2 * padicValNat p n.factorial =
      padicValNat p (2 * n).factorial := by
    have h1 := congrArg (padicValNat p) hmul
    rw [padicValNat.mul hch_pos.ne' (mul_ne_zero hfac_n hfac_n),
      padicValNat.mul hfac_n hfac_n] at h1
    omega
  set b := Nat.log p (2 * n) + 1
  have hlog2 : Nat.log p (2 * n) < b := Nat.lt_succ_self _
  have hlog1 : Nat.log p n < b := lt_of_le_of_lt (Nat.log_mono_right (by omega)) hlog2
  rw [padicValNat_factorial hlog1, padicValNat_factorial hlog2] at hvp
  have hsum_le : ∑ i ∈ Finset.Ico 1 b, (2 * n) / p ^ i ≤
      2 * (∑ i ∈ Finset.Ico 1 b, n / p ^ i) + Nat.log p (2 * n) := by
    rw [Finset.mul_sum]
    have hcard : Nat.log p (2 * n) = ∑ _i ∈ Finset.Ico 1 b, (1 : ℕ) := by
      simp [b]
    rw [hcard, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => two_mul_div_sub_le_one n (p ^ i)
  have hle_log : (Nat.choose (2 * n) n).factorization p ≤ Nat.log p (2 * n) := by
    rw [Nat.factorization_def _ hp]
    omega
  calc p ^ ((Nat.choose (2 * n) n).factorization p)
      ≤ p ^ Nat.log p (2 * n) := Nat.pow_le_pow_right hp.pos hle_log
    _ ≤ 2 * n := Nat.pow_log_le_self p (by omega)

/-- Elementary Chebyshev lower bound: `4^n ≤ (2n + 1) * (2n)^(Nat.count Nat.Prime (2n + 1))`. -/
private lemma four_pow_le_chebyshev {n : ℕ} (hn : 1 ≤ n) :
    4 ^ n ≤ (2 * n + 1) * (2 * n) ^ (Nat.count Nat.Prime (2 * n + 1)) := by
  have hch_pos : 0 < Nat.choose (2 * n) n := Nat.choose_pos (by omega)
  have hsum : 4 ^ n ≤ (2 * n + 1) * Nat.choose (2 * n) n := by
    have h1 : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
    rw [h1, ← Nat.sum_range_choose (2 * n)]
    have h2 : ∑ m ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) m ≤
        ∑ _m ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) n := by
      refine Finset.sum_le_sum fun m _ => ?_
      have hmid := Nat.choose_le_middle m (2 * n)
      have hdiv : 2 * n / 2 = n := by omega
      rwa [hdiv] at hmid
    simpa [Finset.sum_const, smul_eq_mul] using h2
  have hch_le : Nat.choose (2 * n) n ≤ (2 * n) ^ (Nat.count Nat.Prime (2 * n + 1)) := by
    have hfac := Nat.prod_factorization_pow_eq_self hch_pos.ne'
    rw [← hfac, Finsupp.prod]
    have hsub : (Nat.choose (2 * n) n).factorization.support ⊆
        (Finset.range (2 * n + 1)).filter Nat.Prime := by
      intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hp.1⟩
      have hpow := pow_factorization_choose_le hn hp.1
      have hpos : 1 ≤ (Nat.choose (2 * n) n).factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr hp))
      have hple : p ≤ p ^ ((Nat.choose (2 * n) n).factorization p) :=
        le_self_pow₀ hp.1.one_le (by omega)
      omega
    have hprod1 : ∏ p ∈ (Nat.choose (2 * n) n).factorization.support,
          p ^ ((Nat.choose (2 * n) n).factorization p) ≤
        ∏ _p ∈ (Nat.choose (2 * n) n).factorization.support, (2 * n) := by
      refine Finset.prod_le_prod' fun p hp => ?_
      have hp_prime : p.Prime := (Finset.mem_filter.mp (hsub hp)).2
      exact pow_factorization_choose_le hn hp_prime
    have hprod2 : ∏ _p ∈ (Nat.choose (2 * n) n).factorization.support, (2 * n) ≤
        ∏ _p ∈ (Finset.range (2 * n + 1)).filter Nat.Prime, (2 * n) :=
      Finset.prod_le_prod_of_subset_of_one_le' hsub fun _ _ _ => by omega
    have hcard : ((Finset.range (2 * n + 1)).filter Nat.Prime).card =
        Nat.count Nat.Prime (2 * n + 1) := by
      rw [Nat.count_eq_card_filter_range]
    have hprod3 : ∏ _p ∈ (Finset.range (2 * n + 1)).filter Nat.Prime, (2 * n) =
        (2 * n) ^ (Nat.count Nat.Prime (2 * n + 1)) := by
      rw [Finset.prod_const, hcard]
    exact le_trans hprod1 (le_trans hprod2 hprod3.le)
  exact le_trans hsum (Nat.mul_le_mul_left (2 * n + 1) hch_le)

/-- Elementary `log` upper bound: for `ε > 0` and `y > 0`, `log y ≤ ε * y + log (1 / ε)`. -/
private lemma log_le_linear {ε y : ℝ} (hε : 0 < ε) (hy : 0 < y) :
    Real.log y ≤ ε * y + Real.log (1 / ε) := by
  have h1 : Real.log (ε * y) ≤ ε * y := by
    have := Real.log_le_sub_one_of_pos (mul_pos hε hy)
    linarith
  rw [Real.log_mul hε.ne' hy.ne'] at h1
  rw [one_div, Real.log_inv]
  linarith

/-- Elementary upper bound on the `k`-th prime: `Nat.nth Nat.Prime k ≤ 64 * (k + 2) * (log (k + 2) + 2)`. -/
private lemma nth_prime_le (k : ℕ) :
    (Nat.nth Nat.Prime k : ℝ) ≤ 64 * ((k : ℝ) + 2) * (Real.log ((k : ℝ) + 2) + 2) := by
  set x : ℝ := 32 * ((k : ℝ) + 2) * (Real.log ((k : ℝ) + 2) + 2)
  set n : ℕ := ⌊x⌋₊
  have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log ((k : ℝ) + 2) := by
    have h1 : Real.exp (1 / 2) ≤ 2 := by
      have h := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 4) (by norm_num)
      simp [Finset.sum_range_succ, Nat.factorial] at h
      rw [abs_le] at h
      linarith
    have h2 : Real.exp (1 / 2) ≤ (k : ℝ) + 2 := le_trans h1 hk2
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h3
  have hx_ge : 160 ≤ x := by dsimp [x]; nlinarith
  have hn_ge : 159 ≤ (n : ℝ) := by
    have hlt := Nat.lt_floor_add_one x
    linarith
  have hn_nat : 1 ≤ n := by
    by_contra h
    have hn0 : n = 0 := by omega
    rw [hn0] at hn_ge
    norm_num at hn_ge
  have h2n_le : (2 * n : ℝ) ≤ 64 * ((k : ℝ) + 2) * (Real.log ((k : ℝ) + 2) + 2) := by
    have hle : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
    dsimp [x] at hle
    linarith
  -- Show k < Nat.count Nat.Prime (2 * n + 1), whence Nat.nth Nat.Prime k < 2 * n + 1
  have hcount_gt : k < Nat.count Nat.Prime (2 * n + 1) := by
    by_contra hle_k
    push Not at hle_k
    have hcheb : ((4 ^ n : ℕ) : ℝ) ≤ (((2 * n + 1) * (2 * n) ^ (Nat.count Nat.Prime (2 * n + 1)) : ℕ) : ℝ) := by
      exact_mod_cast four_pow_le_chebyshev hn_nat
    push_cast at hcheb
    have hlog_ineq := Real.log_le_log (by positivity) hcheb
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_ineq
    -- Bound log 4 ≥ 1.38? Even simpler: log 4 = 2 * log 2 ≥ 1 (since e^(1/2) ≤ 2)!
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      have h1 : Real.exp (1 / 2) ≤ 2 := by
        have h := Real.exp_bound (x := (1 / 2 : ℝ)) (by norm_num) (n := 4) (by norm_num)
        simp [Finset.sum_range_succ, Nat.factorial] at h
        rw [abs_le] at h
        linarith
      have h2 : Real.exp 1 ≤ 4 := by
        have hsq : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le h1 2
        rw [sq, ← Real.exp_add] at hsq
        norm_num at hsq
        exact hsq
      have h3 := Real.log_le_log (Real.exp_pos _) h2
      rwa [Real.log_exp] at h3
    -- Bound log (2*n + 1) ≤ (n : ℝ) / 2
    have hlog2n1 : Real.log (2 * (n : ℝ) + 1) ≤ (n : ℝ) / 2 := by
      have h := log_le_linear (ε := (1 / 8 : ℝ)) (y := 2 * (n : ℝ) + 1) (by norm_num) (by positivity)
      have hlog8 : Real.log (1 / (1 / 8 : ℝ)) ≤ 8 := by
        have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 / 8 : ℝ) by norm_num)
        linarith
      linarith
    -- Bound log (2*n) ≤ 8 * (log (k + 2) + 2)
    have hlog2n : Real.log (2 * (n : ℝ)) ≤ 8 * (Real.log ((k : ℝ) + 2) + 2) := by
      have hpos_2n : (0 : ℝ) < 2 * (n : ℝ) := by positivity
      have h1 : Real.log (2 * (n : ℝ)) ≤
          Real.log (64 * ((k : ℝ) + 2) * (Real.log ((k : ℝ) + 2) + 2)) :=
        Real.log_le_log hpos_2n h2n_le
      have hlog_rhs : Real.log (64 * ((k : ℝ) + 2) * (Real.log ((k : ℝ) + 2) + 2)) =
          Real.log 64 + Real.log ((k : ℝ) + 2) + Real.log (Real.log ((k : ℝ) + 2) + 2) := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity)]
      rw [hlog_rhs] at h1
      have hlog64 : Real.log 64 ≤ 5 := by
        have h2 : (64 : ℝ) ≤ Real.exp 5 := by
          have hs := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5 by norm_num) 5
          simp [Finset.sum_range_succ, Nat.factorial] at hs
          linarith
        have h3 := Real.log_le_log (by norm_num) h2
        rwa [Real.log_exp] at h3
      have hloglog : Real.log (Real.log ((k : ℝ) + 2) + 2) ≤ Real.log ((k : ℝ) + 2) + 2 := by
        have := Real.log_le_sub_one_of_pos (show 0 < Real.log ((k : ℝ) + 2) + 2 by linarith)
        linarith
      linarith
    have hcount_real : (Nat.count Nat.Prime (2 * n + 1) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle_k
    have hlog2n_nn : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
    have hrhs1 : (Nat.count Nat.Prime (2 * n + 1) : ℝ) * Real.log (2 * (n : ℝ)) ≤
        (k : ℝ) * (8 * (Real.log ((k : ℝ) + 2) + 2)) :=
      mul_le_mul hcount_real hlog2n hlog2n_nn (Nat.cast_nonneg k)
    have hhalf_n : (n : ℝ) / 2 ≤ (n : ℝ) * Real.log 4 - Real.log (2 * (n : ℝ) + 1) := by
      have : (n : ℝ) ≤ (n : ℝ) * Real.log 4 := by nlinarith
      linarith
    have hnx : 16 * ((k : ℝ) + 2) * (Real.log ((k : ℝ) + 2) + 2) - 1 ≤ (n : ℝ) / 2 := by
      have hlt := Nat.lt_floor_add_one x
      dsimp [x] at hlt
      linarith
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hlt : Nat.nth Nat.Prime k < 2 * n + 1 := Nat.nth_lt_of_lt_count hcount_gt
  have hle_nat : Nat.nth Nat.Prime k ≤ 2 * n := Nat.lt_succ_iff.mp hlt
  have hle_real : (Nat.nth Nat.Prime k : ℝ) ≤ (2 * n : ℝ) := by exact_mod_cast hle_nat
  exact le_trans hle_real h2n_le

/-- Stirling lower bound `s! ≥ (s / e)^s` from `s^s / s! ≤ exp s`. -/
private lemma exp_le_factorial (s : ℕ) (hs : 1 ≤ s) :
    Real.exp ((s : ℝ) * Real.log (s : ℝ) - (s : ℝ)) ≤ (Nat.factorial s : ℝ) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have h1 := Real.pow_div_factorial_le_exp (s : ℝ) hs_pos.le s
  have hfac_pos : (0 : ℝ) < (Nat.factorial s : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
  have h2 : (s : ℝ) ^ s ≤ (Nat.factorial s : ℝ) * Real.exp (s : ℝ) := by
    have h := (div_le_iff₀ hfac_pos).mp h1
    linarith
  have h3 : (s : ℝ) ^ s = Real.exp ((s : ℝ) * Real.log (s : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hs_pos, mul_comm]
  rw [h3] at h2
  rw [Real.exp_sub]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr h2

end OMA_mo_291908_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_291908_R1_H3_R1.H2 := by
  intro δ hδ w M₀ hw
  set Q : ℕ := ∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2
  have hQ_pos_nat : 0 < Q := Finset.prod_pos fun p hp => pow_pos (Finset.mem_filter.mp hp).2.pos 2
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos_nat
  set η : ℝ := min (δ / 4) (1 / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le_d : η ≤ δ / 4 := min_le_left _ _
  have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
  have h1mη_nn : 0 ≤ 1 - η := by linarith
  set pw := Nat.primeCounting w
  set A : ℝ := max (Real.log (Q : ℝ)) 0 + 2 * Real.log 200 + 2 * max (Real.log (8 / δ)) 0 +
    (3 * δ) / 4 + 3 + Real.log 2
  have hA_pos : 0 < A := by
    have : 0 ≤ max (Real.log (Q : ℝ)) 0 := le_max_right _ _
    have : 0 ≤ max (Real.log (8 / δ)) 0 := le_max_right _ _
    have : 0 ≤ Real.log 200 := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    dsimp [A]
    linarith
  set S₀ : ℕ := max (max (pw + 10) (M₀ + 10)) (⌈Real.exp (2 * A / δ)⌉₊ + 10)
  refine ⟨S₀, by omega, fun s hs => ?_⟩
  have hs_pw : pw + 10 ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hs
  have hs_M0 : M₀ + 10 ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hs
  have hs_exp : ⌈Real.exp (2 * A / δ)⌉₊ + 10 ≤ s := le_trans (le_max_right _ _) hs
  have hs_ge10 : 10 ≤ s := by omega
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hlogs_ge : 2 * A / δ ≤ Real.log (s : ℝ) := by
    have h1 : Real.exp (2 * A / δ) ≤ (s : ℝ) := by
      have h2 : Real.exp (2 * A / δ) ≤ (⌈Real.exp (2 * A / δ)⌉₊ : ℝ) := Nat.le_ceil _
      have h3 : (⌈Real.exp (2 * A / δ)⌉₊ : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp (2 * A / δ)⌉₊ ≤ s)
      linarith
    have h4 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h4
  have hlogs_ge1 : (1 : ℝ) ≤ Real.log (s : ℝ) := by
    have h1 : Real.exp 1 ≤ (s : ℝ) := by
      have he : Real.exp 1 ≤ 3 := by
        have h := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 4) (by norm_num)
        simp [Finset.sum_range_succ, Nat.factorial] at h
        rw [abs_le] at h
        linarith
      have hs10 : (10 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge10
      linarith
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  -- Bound each prime factor q_i ≤ 200 * s * (log s + 3)
  have hq_le : ∀ i ∈ Finset.range s,
      (Nat.nth Nat.Prime (pw + i) : ℝ) ≤ 200 * (s : ℝ) * (Real.log (s : ℝ) + 3) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have h1 := OMA_mo_291908_R1_H3_R1_H2.nth_prime_le (pw + i)
    have hidx : ((pw + i : ℕ) : ℝ) + 2 ≤ 2 * (s : ℝ) := by
      exact_mod_cast (by omega : pw + i + 2 ≤ 2 * s)
    have hlog_idx : Real.log (((pw + i : ℕ) : ℝ) + 2) ≤ Real.log (s : ℝ) + 1 := by
      have h2 := Real.log_le_log (by positivity) hidx
      rw [Real.log_mul (by norm_num) hs_pos.ne'] at h2
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      linarith
    have h2 : 64 * (((pw + i : ℕ) : ℝ) + 2) * (Real.log (((pw + i : ℕ) : ℝ) + 2) + 2) ≤
        64 * (2 * (s : ℝ)) * (Real.log (s : ℝ) + 3) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hidx (by norm_num)) (by linarith)
        (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ ((pw + i : ℕ) : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) (pw + i)])])
        (by positivity)
    nlinarith
  -- Upper bound on product of squares
  have hprod_le : (((∏ i ∈ Finset.range s, (Nat.nth Nat.Prime (pw + i)) ^ 2 : ℕ) : ℝ)) ≤
      (200 * (s : ℝ) * (Real.log (s : ℝ) + 3)) ^ (2 * s) := by
    push_cast
    have h1 : ∏ i ∈ Finset.range s, ((Nat.nth Nat.Prime (pw + i) : ℝ) ^ 2) ≤
        ∏ _i ∈ Finset.range s, (200 * (s : ℝ) * (Real.log (s : ℝ) + 3)) ^ 2 := by
      refine Finset.prod_le_prod (fun i _ => by positivity) fun i hi => ?_
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (hq_le i hi) 2
    rw [Finset.prod_const, Finset.card_range, ← pow_mul] at h1
    exact h1
  -- Lower bound on (s!)^(1 - η)
  have hfac_lb : Real.exp ((1 - η) * ((s : ℝ) * Real.log (s : ℝ) - (s : ℝ))) ≤
      (Nat.factorial s : ℝ) ^ (1 - η) := by
    have hst := OMA_mo_291908_R1_H3_R1_H2.exp_le_factorial s (by omega)
    have h := Real.rpow_le_rpow (Real.exp_pos _).le hst h1mη_nn
    rw [← Real.exp_mul, mul_comm] at h
    exact h
  -- Rewrite upper bound on numerator as exp(...)
  have hprod_exp : (200 * (s : ℝ) * (Real.log (s : ℝ) + 3)) ^ (2 * s) =
      Real.exp (2 * (s : ℝ) * (Real.log 200 + Real.log (s : ℝ) + Real.log (Real.log (s : ℝ) + 3))) := by
    have hbase_pos : 0 < 200 * (s : ℝ) * (Real.log (s : ℝ) + 3) := by positivity
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos]
    congr 1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hs_pos.ne']
    push_cast; ring
  -- Bound the fraction ≤ (1/2) * exp((1 + δ) * s * log s)
  have hfrac_le : ((Q * ∏ i ∈ Finset.range s, (Nat.nth Nat.Prime (pw + i)) ^ 2 : ℕ) : ℝ) /
      ((Nat.factorial s : ℝ) ^ (1 - η)) ≤
      (1 / 2) * Real.exp ((1 + δ) * (s : ℝ) * Real.log (s : ℝ)) := by
    have hnum_le : ((Q * ∏ i ∈ Finset.range s, (Nat.nth Nat.Prime (pw + i)) ^ 2 : ℕ) : ℝ) ≤
        Real.exp (Real.log (Q : ℝ) +
          2 * (s : ℝ) * (Real.log 200 + Real.log (s : ℝ) + Real.log (Real.log (s : ℝ) + 3))) := by
      rw [Nat.cast_mul, Real.exp_add, Real.exp_log hQ_pos, ← hprod_exp]
      exact mul_le_mul_of_nonneg_left hprod_le hQ_pos.le
    have hdiv_le := div_le_div₀ (Real.exp_pos _).le hnum_le (Real.exp_pos _) hfac_lb
    rw [← Real.exp_sub] at hdiv_le
    have hhalf : (1 / 2 : ℝ) * Real.exp ((1 + δ) * (s : ℝ) * Real.log (s : ℝ)) =
        Real.exp ((1 + δ) * (s : ℝ) * Real.log (s : ℝ) - Real.log 2) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [hhalf]
    refine le_trans hdiv_le (Real.exp_le_exp.mpr ?_)
    -- Show exponent ≤ (1 + δ) * s * log s - log 2
    have hloglog : Real.log (Real.log (s : ℝ) + 3) ≤
        (δ / 8) * (Real.log (s : ℝ) + 3) + Real.log (8 / δ) := by
      have h := OMA_mo_291908_R1_H3_R1_H2.log_le_linear (ε := δ / 8) (y := Real.log (s : ℝ) + 3)
        (by positivity) (by positivity)
      have heq : 1 / (δ / 8) = 8 / δ := by field_simp
      rwa [heq] at h
    have hAs : A * (s : ℝ) ≤ (δ / 2) * (s : ℝ) * Real.log (s : ℝ) := by
      have h1 : A ≤ (δ / 2) * Real.log (s : ℝ) := by
        have := mul_le_mul_of_nonneg_left hlogs_ge (show 0 ≤ δ / 2 by positivity)
        have heq : δ / 2 * (2 * A / δ) = A := by field_simp
        linarith
      nlinarith
    have hQle : Real.log (Q : ℝ) ≤ max (Real.log (Q : ℝ)) 0 * (s : ℝ) := by
      have h1 : Real.log (Q : ℝ) ≤ max (Real.log (Q : ℝ)) 0 := le_max_left _ _
      have h2 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
      nlinarith [le_max_right (Real.log (Q : ℝ)) 0]
    have hlog2le : Real.log 2 ≤ Real.log 2 * (s : ℝ) := by
      have h2 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : 1 ≤ s)
      nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
    have hlog8le : Real.log (8 / δ) ≤ max (Real.log (8 / δ)) 0 := le_max_left _ _
    have h1mη_le1 : (1 - η) * (s : ℝ) ≤ (s : ℝ) := by
      have : 1 - η ≤ 1 := by linarith
      nlinarith
    have hcoeff : 2 - (1 - η) + 2 * (δ / 8) ≤ 1 + δ / 2 := by linarith
    have hmul_s : (2 - (1 - η) + 2 * (δ / 8)) * ((s : ℝ) * Real.log (s : ℝ)) ≤
        (1 + δ / 2) * ((s : ℝ) * Real.log (s : ℝ)) :=
      mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hs_pos.le (by linarith))
    have h2s_loglog : 2 * (s : ℝ) * Real.log (Real.log (s : ℝ) + 3) ≤
        2 * (s : ℝ) * ((δ / 8) * (Real.log (s : ℝ) + 3) + max (Real.log (8 / δ)) 0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hA_def : max (Real.log (Q : ℝ)) 0 * (s : ℝ) +
        (2 * Real.log 200 + 2 * max (Real.log (8 / δ)) 0 + (3 * δ) / 4 + 3) * (s : ℝ) +
        Real.log 2 * (s : ℝ) = A * (s : ℝ) := by
      dsimp [A]; ring
    have hexpand : Real.log (Q : ℝ) +
        2 * (s : ℝ) * (Real.log 200 + Real.log (s : ℝ) + Real.log (Real.log (s : ℝ) + 3)) -
        (1 - η) * ((s : ℝ) * Real.log (s : ℝ) - (s : ℝ)) ≤
        (2 - (1 - η) + 2 * (δ / 8)) * ((s : ℝ) * Real.log (s : ℝ)) +
        max (Real.log (Q : ℝ)) 0 * (s : ℝ) +
        (2 * Real.log 200 + 2 * max (Real.log (8 / δ)) 0 + (3 * δ) / 4 + 3) * (s : ℝ) := by
      linarith
    linarith
  -- Bound M₀ ≤ (1/2) * exp((1 + δ) * s * log s)
  have hM0_le : (M₀ : ℝ) ≤ (1 / 2) * Real.exp ((1 + δ) * (s : ℝ) * Real.log (s : ℝ)) := by
    have h1 : (M₀ : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : M₀ ≤ s)
    set u : ℝ := (1 + δ) * (s : ℝ) * Real.log (s : ℝ)
    have hu_ge_s : (s : ℝ) ≤ u := by
      have hge1 : 1 ≤ (1 + δ) * Real.log (s : ℝ) := by nlinarith
      dsimp [u]
      have := mul_le_mul_of_nonneg_left hge1 hs_pos.le
      linarith
    have hu_nn : 0 ≤ u := le_trans hs_pos.le hu_ge_s
    have hsq := Real.sum_le_exp_of_nonneg hu_nn 3
    simp [Finset.sum_range_succ, Nat.factorial] at hsq
    have hs10 : (10 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge10
    have hu2 : 2 * (s : ℝ) ≤ u ^ 2 / 2 := by
      have h10 : 10 ≤ u := le_trans hs10 hu_ge_s
      have hmul : 10 * u ≤ u ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h10 hu_nn
      linarith
    have h2 : 2 * (s : ℝ) ≤ Real.exp u := by linarith
    linarith
  linarith
