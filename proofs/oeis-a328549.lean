import OMAStatements.S_oeis_a328549

open OMA.S_oeis_a328549
open scoped BigOperators


namespace OMA.A328549

open ArithmeticFunction

def N : ℕ := 321253732800

def ex (p : ℕ) : ℕ :=
  if p = 2 then 6 else if p = 3 then 3 else if p = 5 then 2 else
    if p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 then 1 else 0

def primes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23}

lemma primes_prime {p : ℕ} (h : p ∈ primes) : p.Prime := by
  simp [primes] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

noncomputable def tau (n : ℕ) : ℝ := (sigma 0 n : ℕ)
noncomputable def abund (n : ℕ) : ℝ := (sigma 1 n : ℕ) / (n : ℝ)

noncomputable def wt (t n : ℕ) : ℝ :=
  if t = 0 then tau n else if t = 1 then abund n else tau n / abund n

noncomputable def sc (t a b n : ℕ) : ℝ := (wt t n)^b / (n : ℝ)^a

lemma tau_pos {n : ℕ} (hn : n ≠ 0) : 0 < tau n := by
  have h : 0 < n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩⟩
  simpa [tau, sigma_zero_apply] using (show (0 : ℝ) < (n.divisors.card : ℝ) by exact_mod_cast h)

lemma abund_pos {n : ℕ} (hn : n ≠ 0) : 0 < abund n := by
  have h : 1 ≤ ∑ d ∈ n.divisors, d :=
    Finset.single_le_sum (f := id) (fun d _ => Nat.zero_le d)
      (Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩)
  have h' : (0 : ℝ) < (sigma 1 n : ℕ) := by
    rw [sigma_one_apply]
    exact_mod_cast (show 0 < ∑ d ∈ n.divisors, d by omega)
  exact div_pos h' (by exact_mod_cast Nat.pos_of_ne_zero hn)

lemma wt_pos (t : ℕ) {n : ℕ} (hn : n ≠ 0) : 0 < wt t n := by
  unfold wt
  split_ifs with h0 h1
  · exact tau_pos hn
  · exact abund_pos hn
  · exact div_pos (tau_pos hn) (abund_pos hn)

lemma sc_pos (t a b : ℕ) {n : ℕ} (hn : n ≠ 0) : 0 < sc t a b n :=
  div_pos (pow_pos (wt_pos t hn) _) (pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) _)

lemma sc_one (t a b : ℕ) : sc t a b 1 = 1 := by
  simp [sc, wt, tau, abund, isMultiplicative_sigma.map_one]

lemma sc_mul (t a b : ℕ) {m n : ℕ} (h : m.Coprime n) :
    sc t a b (m*n) = sc t a b m * sc t a b n := by
  have H (k : ℕ) : (sigma k (m*n) : ℝ) = (sigma k m : ℝ) * (sigma k n : ℝ) := by
    exact_mod_cast (isMultiplicative_sigma (k := k)).map_mul_of_coprime h
  simp only [sc, wt, tau, abund, H, Nat.cast_mul]
  split_ifs <;> simp only [mul_pow, mul_div_mul_comm]

lemma sc_product (t a b : ℕ) (s : Finset ℕ) (f : ℕ → ℕ)
    (hp : ∀ p ∈ s, p.Prime) :
    sc t a b (∏ p ∈ s, p ^ f p) = ∏ p ∈ s, sc t a b (p ^ f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sc_one]
  | @insert p s hn ih =>
    rw [Finset.prod_insert hn, Finset.prod_insert hn, sc_mul, ih]
    · intro q hq
      exact hp q (Finset.mem_insert_of_mem hq)
    · apply Nat.Coprime.prod_right
      intro q hq
      exact Nat.coprime_pow_primes _ _ (hp p (Finset.mem_insert_self _ _))
        (hp q (Finset.mem_insert_of_mem hq)) (by rintro rfl; contradiction)

lemma global_bound (t a b : ℕ)
    (h : ∀ p : ℕ, p.Prime → ∀ j : ℕ, sc t a b (p^j) ≤ sc t a b (p^ex p))
    {m : ℕ} (hm : m ≠ 0) : sc t a b m ≤ sc t a b N := by
  classical
  let s := m.primeFactors ∪ primes
  have hp : ∀ p ∈ s, Nat.Prime p := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim Nat.prime_of_mem_primeFactors primes_prime
  have hm' : (∏ p ∈ s, p ^ m.factorization p) = m := by
    rw [← Finsupp.prod_of_support_subset _ (s := s) _ (fun p j => p^j)]
    · exact Nat.prod_factorization_pow_eq_self hm
    · simp
    · rw [Nat.support_factorization]
      exact Finset.subset_union_left
  have hn' : (∏ p ∈ s, p ^ ex p) = N := by
    rw [← Finset.prod_subset (s₁ := primes) (Finset.subset_union_right : primes ⊆ s)]
    · norm_num [primes, ex, N, Finset.prod_insert]
    · intro p _ hnp
      simp only [primes, Finset.mem_insert, Finset.mem_singleton, not_or] at hnp
      rcases hnp with ⟨h2, h3, h5, h7, h11, h13, h17, h19, h23⟩
      simp [ex, h2, h3, h5, h7, h11, h13, h17, h19, h23]
  rw [← hm', ← hn', sc_product t a b s _ hp, sc_product t a b s _ hp]
  exact Finset.prod_le_prod (fun p hp' => (sc_pos t a b (pow_ne_zero _ (hp p hp').ne_zero)).le)
    (fun p hp' => h p (hp p hp') _)

def geo (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => p * geo p j + 1

lemma geo_sum (p j : ℕ) : (∑ i ∈ Finset.range (j+1), p ^ i) = geo p j := by
  induction j with
  | zero => simp [geo]
  | succ j ih =>
    rw [Finset.sum_range_succ', geo, ← ih, Finset.mul_sum]
    simp [pow_succ', Nat.add_comm]

lemma geo_pos (p j : ℕ) : 0 < geo p j := by
  cases j <;> simp [geo]

lemma tau_power {p : ℕ} (hp : p.Prime) (j : ℕ) : tau (p^j) = (j : ℝ) + 1 := by
  simp [tau, sigma_zero_apply, Nat.divisors_prime_pow hp]

lemma abund_power {p : ℕ} (hp : p.Prime) (j : ℕ) :
    abund (p^j) = (geo p j : ℝ) / (p : ℝ)^j := by
  simp [abund, sigma_one_apply, Nat.divisors_prime_pow hp, geo_sum]

noncomputable def T (j : ℕ) : ℝ := 1 + 1 / ((j : ℝ) + 1)
noncomputable def B (p j : ℕ) : ℝ := 1 + 1 / ((p : ℝ) * (geo p j : ℝ))

noncomputable def step (t p j : ℕ) : ℝ :=
  if t = 0 then T j else if t = 1 then B p j else T j / B p j

lemma T_pos (j : ℕ) : 0 < T j := by unfold T; positivity
lemma B_pos (p j : ℕ) : 0 < B p j := by
  unfold B
  have : 0 ≤ (1 : ℝ) / ((p : ℝ) * (geo p j : ℝ)) := by positivity
  linarith

lemma step_pos (t p j : ℕ) : 0 < step t p j := by
  unfold step
  split_ifs <;> first | exact T_pos _ | exact B_pos p j | exact div_pos (T_pos j) (B_pos p j)

lemma wt_step (t : ℕ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    wt t (p^(j+1)) = wt t (p^j) * step t p j := by
  have Ht : tau (p^(j+1)) = tau (p^j) * T j := by
    simp only [tau_power hp, T, Nat.cast_add, Nat.cast_one]
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have Hb : abund (p^(j+1)) = abund (p^j) * B p j := by
    have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hg : (geo p j : ℝ) ≠ 0 := by exact_mod_cast (geo_pos p j).ne'
    rw [abund_power hp (j+1), abund_power hp j]
    simp only [B, geo, Nat.cast_add, Nat.cast_mul, Nat.cast_one, pow_succ]
    field_simp
  simp only [wt, step, Ht, Hb]
  split_ifs <;> simp only [mul_div_mul_comm]

lemma sc_step (t a b : ℕ) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    sc t a b (p^(j+1)) = sc t a b (p^j) * (step t p j ^ b / (p : ℝ)^a) := by
  unfold sc
  rw [wt_step t hp]
  simp only [Nat.cast_pow, pow_succ (p : ℝ), mul_pow, mul_div_mul_comm]

lemma local_bound (t a b : ℕ) {p : ℕ} (hp : p.Prime)
    (hl : ∀ j < ex p, (p : ℝ)^a ≤ step t p j ^ b)
    (hu : ∀ j, ex p ≤ j → step t p j ^ b ≤ (p : ℝ)^a)
    (j : ℕ) : sc t a b (p^j) ≤ sc t a b (p^ex p) := by
  have hpos : 0 < (p : ℝ)^a := pow_pos (by exact_mod_cast hp.pos) _
  have hs (i : ℕ) : 0 ≤ sc t a b (p^i) := (sc_pos t a b (pow_ne_zero i hp.ne_zero)).le
  have hinc (i : ℕ) (hi : i < ex p) :
      sc t a b (p^i) ≤ sc t a b (p^(i+1)) := by
    rw [sc_step t a b hp]
    have hh : 1 ≤ step t p i ^ b / (p : ℝ)^a := (le_div_iff₀ hpos).2 (by simpa using hl i hi)
    simpa using mul_le_mul_of_nonneg_left hh (hs i)
  have hdec (i : ℕ) (hi : ex p ≤ i) :
      sc t a b (p^(i+1)) ≤ sc t a b (p^i) := by
    rw [sc_step t a b hp]
    have hh : step t p i ^ b / (p : ℝ)^a ≤ 1 := (div_le_iff₀ hpos).2 (by simpa using hu i hi)
    simpa using mul_le_mul_of_nonneg_left hh (hs i)
  rcases le_total j (ex p) with hj | hj
  · have aux : ∀ k, j ≤ k → k ≤ ex p → sc t a b (p^j) ≤ sc t a b (p^k) := by
      intro k
      induction k with
      | zero =>
        intro h _
        have he : j = 0 := by omega
        simp [he]
      | succ k ih =>
        intro h hk
        by_cases he : j = k+1
        · simp [he]
        · exact (ih (by omega) (by omega)).trans (hinc k (by omega))
    exact aux _ hj le_rfl
  · induction j with
    | zero =>
      have he : ex p = 0 := by omega
      simp [he]
    | succ j ih =>
      by_cases he : ex p = j+1
      · simp [he]
      · exact (hdec j (by omega)).trans (ih (by omega))

lemma T_anti : Antitone T := by
  intro i j hij
  unfold T
  apply add_le_add_right
  apply one_div_le_one_div_of_le (by positivity)
  have hc : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
  linarith

lemma B_anti {p : ℕ} (hp : p.Prime) : Antitone (B p) := by
  apply antitone_nat_of_succ_le
  intro j
  unfold B
  apply add_le_add_right
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hg : (0 : ℝ) < geo p j := by exact_mod_cast geo_pos p j
  apply one_div_le_one_div_of_le (mul_pos hp' hg)
  apply mul_le_mul_of_nonneg_left _ hp'.le
  have hh : geo p j ≤ geo p (j+1) := by
    rw [geo]
    exact (by simpa using Nat.mul_le_mul_right (geo p j) hp.pos : geo p j ≤ p * geo p j).trans (Nat.le_succ _)
  exact_mod_cast hh

lemma B_ge_one (p j : ℕ) : 1 ≤ B p j := by
  unfold B
  have : 0 ≤ (1 : ℝ) / ((p : ℝ) * (geo p j : ℝ)) := by positivity
  linarith

lemma step_two_le (p j : ℕ) : step 2 p j ≤ T j := by
  simp only [step, OfNat.ofNat_ne_zero, if_false, show (2 : ℕ) ≠ 1 by decide]
  exact div_le_self (T_pos j).le (B_ge_one p j)

lemma small_prime {p : ℕ} (hp : p.Prime) (h : p < 32) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 := by
  have h2 := hp.two_le
  interval_cases p <;> first | (exfalso; exact (by decide : ¬ Nat.Prime _) hp) | decide

lemma ex_large {p : ℕ} (h : 32 ≤ p) : ex p = 0 := by
  have h2 : p ≠ 2 := by omega
  have h3 : p ≠ 3 := by omega
  have h5 : p ≠ 5 := by omega
  have h7 : p ≠ 7 := by omega
  have h11 : p ≠ 11 := by omega
  have h13 : p ≠ 13 := by omega
  have h17 : p ≠ 17 := by omega
  have h19 : p ≠ 19 := by omega
  have h23 : p ≠ 23 := by omega
  simp [ex, h2, h3, h5, h7, h11, h13, h17, h19, h23]

set_option maxHeartbeats 1500000 in
lemma bounds_0 {p : ℕ} (hp : p.Prime) :
    (∀ j < ex p, (p : ℝ)^3 ≤ step 0 p j ^ 14) ∧
    (∀ j, ex p ≤ j → step 0 p j ^ 14 ≤ (p : ℝ)^3) := by
  constructor
  · intro j hj
    by_cases h : p < 32
    · rcases small_prime hp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [ex] at hj
      all_goals first
        | (subst j; norm_num [step, T, B, geo])
        | (interval_cases j <;> norm_num [step, T, B, geo])
    · rw [ex_large (by omega)] at hj
      omega
  · intro j hj
    by_cases h : p < 32
    · rcases small_prime hp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        calc
          step 0 _ j ^ 14 ≤ (T (ex _)) ^ 14 :=
            pow_le_pow_left₀ (step_pos 0 _ j).le (T_anti hj) _
          _ ≤ _ := by norm_num [ex, T]
    · have hp32 : (32 : ℝ) ≤ p := by exact_mod_cast (show 32 ≤ p by omega)
      calc
        step 0 p j ^ 14 ≤ T 0 ^ 14 :=
          pow_le_pow_left₀ (step_pos 0 p j).le (T_anti (Nat.zero_le j)) _
        _ ≤ (32 : ℝ)^3 := by norm_num [T]
        _ ≤ (p : ℝ)^3 := pow_le_pow_left₀ (by norm_num) hp32 _

set_option maxHeartbeats 1500000 in
lemma bounds_1 {p : ℕ} (hp : p.Prime) :
    (∀ j < ex p, (p : ℝ)^1 ≤ step 1 p j ^ 92) ∧
    (∀ j, ex p ≤ j → step 1 p j ^ 92 ≤ (p : ℝ)^1) := by
  constructor
  · intro j hj
    by_cases h : p < 32
    · rcases small_prime hp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [ex] at hj
      all_goals first
        | (subst j; norm_num [step, T, B, geo])
        | (interval_cases j <;> norm_num [step, T, B, geo])
    · rw [ex_large (by omega)] at hj
      omega
  · intro j hj
    by_cases h : p < 32
    · rcases small_prime hp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        calc
          step 1 _ j ^ 92 ≤ (B _ (ex _)) ^ 92 :=
            pow_le_pow_left₀ (step_pos 1 _ j).le (B_anti hp hj) _
          _ ≤ _ := by norm_num [ex, B, geo]
    · have hp32 : (32 : ℝ) ≤ p := by exact_mod_cast (show 32 ≤ p by omega)
      calc
        step 1 p j ^ 92 ≤ (1 + 1 / (32 : ℝ)) ^ 92 := by
          apply pow_le_pow_left₀ (step_pos 1 p j).le
          change B p j ≤ _
          unfold B
          apply add_le_add_right
          apply one_div_le_one_div_of_le (by norm_num)
          have hg : (1 : ℝ) ≤ (geo p j : ℝ) := by exact_mod_cast geo_pos p j
          calc
            (32 : ℝ) ≤ p := hp32
            _ = (p : ℝ) * 1 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hg (by positivity)
        _ ≤ (32 : ℝ)^1 := by norm_num
        _ ≤ (p : ℝ)^1 := pow_le_pow_left₀ (by norm_num) hp32 _

set_option maxHeartbeats 1500000 in
lemma bounds_2 {p : ℕ} (hp : p.Prime) :
    (∀ j < ex p, (p : ℝ)^1 ≤ step 2 p j ^ 5) ∧
    (∀ j, ex p ≤ j → step 2 p j ^ 5 ≤ (p : ℝ)^1) := by
  constructor
  · intro j hj
    by_cases h : p < 32
    · rcases small_prime hp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [ex] at hj
      all_goals first
        | (subst j; norm_num [step, T, B, geo])
        | (interval_cases j <;> norm_num [step, T, B, geo])
    · rw [ex_large (by omega)] at hj
      omega
  · intro j hj
    by_cases h : p < 32
    · rcases small_prime hp h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · calc
          step 2 2 j ^ 5 ≤ T (ex 2) ^ 5 :=
            pow_le_pow_left₀ (step_pos 2 2 j).le ((step_two_le 2 j).trans (T_anti hj)) _
          _ ≤ _ := by norm_num [ex, T]
      · have hb : 3 ≤ j := by simpa [ex] using hj
        by_cases he : j = 3
        · subst j
          norm_num [step, T, B, geo]
        · calc
            step 2 3 j ^ 5 ≤ T 4 ^ 5 :=
              pow_le_pow_left₀ (step_pos 2 3 j).le ((step_two_le 3 j).trans (T_anti (by omega))) _
            _ ≤ _ := by norm_num [T]
      · calc
          step 2 5 j ^ 5 ≤ T (ex 5) ^ 5 :=
            pow_le_pow_left₀ (step_pos 2 5 j).le ((step_two_le 5 j).trans (T_anti hj)) _
          _ ≤ _ := by norm_num [ex, T]
      · have hb : 1 ≤ j := by simpa [ex] using hj
        by_cases he : j = 1
        · subst j
          norm_num [step, T, B, geo]
        · calc
            step 2 7 j ^ 5 ≤ T 2 ^ 5 :=
              pow_le_pow_left₀ (step_pos 2 7 j).le ((step_two_le 7 j).trans (T_anti (by omega))) _
            _ ≤ _ := by norm_num [T]
      · calc
          step 2 11 j ^ 5 ≤ T (ex 11) ^ 5 :=
            pow_le_pow_left₀ (step_pos 2 11 j).le ((step_two_le 11 j).trans (T_anti hj)) _
          _ ≤ _ := by norm_num [ex, T]
      · calc
          step 2 13 j ^ 5 ≤ T (ex 13) ^ 5 :=
            pow_le_pow_left₀ (step_pos 2 13 j).le ((step_two_le 13 j).trans (T_anti hj)) _
          _ ≤ _ := by norm_num [ex, T]
      · calc
          step 2 17 j ^ 5 ≤ T (ex 17) ^ 5 :=
            pow_le_pow_left₀ (step_pos 2 17 j).le ((step_two_le 17 j).trans (T_anti hj)) _
          _ ≤ _ := by norm_num [ex, T]
      · calc
          step 2 19 j ^ 5 ≤ T (ex 19) ^ 5 :=
            pow_le_pow_left₀ (step_pos 2 19 j).le ((step_two_le 19 j).trans (T_anti hj)) _
          _ ≤ _ := by norm_num [ex, T]
      · calc
          step 2 23 j ^ 5 ≤ T (ex 23) ^ 5 :=
            pow_le_pow_left₀ (step_pos 2 23 j).le ((step_two_le 23 j).trans (T_anti hj)) _
          _ ≤ _ := by norm_num [ex, T]
      · have hb : 0 ≤ j := by simpa [ex] using hj
        by_cases he : j = 0
        · subst j
          norm_num [step, T, B, geo]
        · calc
            step 2 29 j ^ 5 ≤ T 1 ^ 5 :=
              pow_le_pow_left₀ (step_pos 2 29 j).le ((step_two_le 29 j).trans (T_anti (by omega))) _
            _ ≤ _ := by norm_num [T]
      · have hb : 0 ≤ j := by simpa [ex] using hj
        by_cases he : j = 0
        · subst j
          norm_num [step, T, B, geo]
        · calc
            step 2 31 j ^ 5 ≤ T 1 ^ 5 :=
              pow_le_pow_left₀ (step_pos 2 31 j).le ((step_two_le 31 j).trans (T_anti (by omega))) _
            _ ≤ _ := by norm_num [T]
    · have hp32 : (32 : ℝ) ≤ p := by exact_mod_cast (show 32 ≤ p by omega)
      calc
        step 2 p j ^ 5 ≤ T 0 ^ 5 :=
          pow_le_pow_left₀ (step_pos 2 p j).le ((step_two_le p j).trans (T_anti (Nat.zero_le j))) _
        _ ≤ (32 : ℝ)^1 := by norm_num [T]
        _ ≤ (p : ℝ)^1 := pow_le_pow_left₀ (by norm_num) hp32 _

def smallLcm (d : ℕ) : ℕ := ((Finset.range d).filter (· ∣ N)).lcm id

lemma prefix_full : smallLcm 65 = N := by decide

set_option maxHeartbeats 1500000 in
lemma prefix_check (d : ℕ) (hd : 0 < d) (hd' : d < 65) :
    d ∣ N ∨ N ≤ (smallLcm d).lcm d := by
  interval_cases d <;> decide

lemma first_diff {m : ℕ} (hm : 0 < m) (hm' : m < N) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 64 ∧ d ∣ N ∧ ¬ d ∣ m ∧
      ∀ i < d, i ∣ m ↔ i ∣ N := by
  have hex : ∃ i < 65, i ∣ N ∧ ¬ i ∣ m := by
    by_contra h
    have hh : smallLcm 65 ∣ m := by
      apply Finset.lcm_dvd
      intro i hi
      obtain ⟨hir, hin⟩ := Finset.mem_filter.mp hi
      by_contra him
      exact h ⟨i, Finset.mem_range.mp hir, hin, him⟩
    rw [prefix_full] at hh
    exact (not_le_of_gt hm') (Nat.le_of_dvd hm hh)
  let P (i : ℕ) := (i ∣ m ∧ ¬ i ∣ N) ∨ (i ∣ N ∧ ¬ i ∣ m)
  have he : ∃ i, P i := by
    obtain ⟨i, _, hi⟩ := hex
    exact ⟨i, Or.inr hi⟩
  let d := Nat.find he
  have hd : P d := Nat.find_spec he
  have hbound : d < 65 := by
    obtain ⟨i, hi, hi'⟩ := hex
    exact (Nat.find_min' he (show P i from Or.inr hi')).trans_lt hi
  have hpos : 0 < d := by
    by_contra hh
    have hz : d = 0 := by omega
    have hN : N ≠ 0 := by decide
    simp [hz, P, hm.ne', hN] at hd
  have hagree (i : ℕ) (hi : i < d) : i ∣ m ↔ i ∣ N := by
    have h := Nat.find_min he hi
    change ¬ ((i ∣ m ∧ ¬ i ∣ N) ∨ (i ∣ N ∧ ¬ i ∣ m)) at h
    tauto
  rcases hd with ⟨hdm, hdn⟩ | ⟨hdn, hdm⟩
  · have hh : smallLcm d ∣ m := by
      apply Finset.lcm_dvd
      intro i hi
      obtain ⟨hir, hin⟩ := Finset.mem_filter.mp hi
      exact (hagree i (Finset.mem_range.mp hir)).2 hin
    have hl := Nat.lcm_dvd hh hdm
    have hb := (prefix_check d hpos hbound).resolve_left hdn
    exact False.elim ((not_le_of_gt hm') (hb.trans (Nat.le_of_dvd hm hl)))
  · exact ⟨d, hpos, by omega, hdn, hdm, hagree⟩

lemma deep_N : Deep N := by
  classical
  have hn : 0 < N := by decide
  have hnR : 0 < (N : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hlog : 0 < Real.log (65 / 64 : ℝ) := Real.log_pos (by norm_num)
  let K := Real.log (1 / (N : ℝ)) / Real.log (65 / 64 : ℝ)
  have hK : K ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos (by positivity) ((div_le_iff₀ hnR).2 (by simpa using hn1))) hlog.le
  refine ⟨hn, K, hK, ?_⟩
  intro k hk m hm hmn
  obtain ⟨d, hd, hd64, hdn, hdm, hagree⟩ := first_diff hm hmn
  have hk0 := hk.le.trans hK
  have hpow : (65 / 64 : ℝ) ^ k < 1 / (N : ℝ) := by
    have hi : k * Real.log (65 / 64 : ℝ) < Real.log (1 / (N : ℝ)) :=
      (lt_div_iff₀ hlog).1 hk
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_log (show 0 < (1 : ℝ) / N by positivity)]
    exact Real.exp_lt_exp.mpr (by simpa [mul_comm] using hi)
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdR64 : (d : ℝ) ≤ 64 := by exact_mod_cast hd64
  have hrat : (65 / 64 : ℝ) ≤ ((d : ℝ) + 1) / (d : ℝ) := by
    apply (le_div_iff₀ hdR).2
    linarith
  have hb : (N : ℝ) * ((d : ℝ) + 1) ^ k < (d : ℝ) ^ k := by
    have hh := (Real.rpow_le_rpow_of_nonpos (by norm_num) hrat hk0).trans_lt hpow
    rw [Real.div_rpow (by positivity) hdR.le] at hh
    have hh' := (div_lt_iff₀ (Real.rpow_pos_of_pos hdR k)).1 hh
    rw [one_div_mul_eq_div] at hh'
    simpa [mul_comm] using (lt_div_iff₀ hnR).1 hh'
  let s := m.divisors ∩ N.divisors
  let f (i : ℕ) : ℝ := (i : ℝ) ^ k
  have hsm : s ⊆ m.divisors := Finset.inter_subset_left
  have hsn : s ⊆ N.divisors := Finset.inter_subset_right
  have hcard : (m.divisors \ s).card ≤ N := by
    have hsub : m.divisors \ s ⊆ Finset.range (m+1) := by
      intro i hi
      have hid := (Nat.mem_divisors.mp ((Finset.mem_sdiff.mp hi).1)).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hm hid))
    have hh := Finset.card_le_card hsub
    rw [Finset.card_range] at hh
    omega
  have hsum : ∑ i ∈ m.divisors \ s, f i < f d := by
    have hh : ∑ i ∈ m.divisors \ s, f i ≤ (m.divisors \ s).card • ((d : ℝ) + 1) ^ k := by
      apply Finset.sum_le_card_nsmul
      intro i hi
      obtain ⟨him, his⟩ := Finset.mem_sdiff.mp hi
      have him' := (Nat.mem_divisors.mp him).1
      have hin : ¬ i ∣ N := by
        intro hin
        exact his (Finset.mem_inter.mpr ⟨him, Nat.mem_divisors.mpr ⟨hin, hn.ne'⟩⟩)
      have hdi : d < i := by
        rcases lt_trichotomy i d with h | rfl | h
        · exact False.elim (hin ((hagree i h).1 him'))
        · exact False.elim (hin hdn)
        · exact h
      have hiR : (d : ℝ) + 1 ≤ i := by exact_mod_cast hdi
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hiR hk0
    rw [nsmul_eq_mul] at hh
    exact hh.trans_lt ((mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (Real.rpow_nonneg (by positivity) k)).trans_lt hb)
  have hdn' : d ∈ N.divisors \ s := by
    refine Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨hdn, hn.ne'⟩, ?_⟩
    intro hh
    exact hdm (Nat.mem_divisors.mp (hsm hh)).1
  have hsum' : f d ≤ ∑ i ∈ N.divisors \ s, f i :=
    Finset.single_le_sum (fun i _ => Real.rpow_nonneg (by positivity) k) hdn'
  have hmSum := Finset.sum_sdiff (f := f) hsm
  have hnSum := Finset.sum_sdiff (f := f) hsn
  change ∑ i ∈ m.divisors, f i < ∑ i ∈ N.divisors, f i
  rw [← hmSum, ← hnSum]
  exact add_lt_add_left (hsum.trans_le hsum') _

lemma dp_zero (n : ℕ) : divisorPowerSum n 0 = tau n := by
  simp [divisorPowerSum, tau, sigma_zero_apply]

lemma dp_one (n : ℕ) : divisorPowerSum n 1 = (sigma 1 n : ℕ) := by
  simp [divisorPowerSum, sigma_one_apply]

lemma sc_as_pow (t a b : ℕ) (hb : b ≠ 0) {n : ℕ} :
    sc t a b n = (wt t n / (n : ℝ) ^ ((a : ℝ) / b)) ^ b := by
  rw [sc, div_pow]
  congr 1
  rw [← Real.rpow_natCast ((n : ℝ) ^ ((a : ℝ) / b)) b, ← Real.rpow_mul (by positivity)]
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  rw [div_mul_cancel₀ _ hb', Real.rpow_natCast]

lemma wt_bound (t a b : ℕ) (hb : b ≠ 0)
    (h : ∀ p : ℕ, p.Prime → ∀ j : ℕ, sc t a b (p^j) ≤ sc t a b (p^ex p))
    {m : ℕ} (hm : 0 < m) :
    wt t m / (m : ℝ) ^ ((a : ℝ) / b) ≤ wt t N / (N : ℝ) ^ ((a : ℝ) / b) := by
  have hp (n : ℕ) (hn : 0 < n) :
      0 < wt t n / (n : ℝ) ^ ((a : ℝ) / b) :=
    div_pos (wt_pos t hn.ne') (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  have hh := global_bound t a b h hm.ne'
  rw [sc_as_pow t a b hb, sc_as_pow t a b hb] at hh
  exact (pow_le_pow_iff_left₀ (hp m hm).le (hp N (by decide)).le hb).1 hh

lemma superior_N : Superior N := by
  refine ⟨by decide, (3 : ℝ) / 14, by norm_num, ?_⟩
  intro m hm
  have h := wt_bound 0 3 14 (by decide)
    (fun p hp => local_bound 0 3 14 hp (bounds_0 hp).1 (bounds_0 hp).2)
    (m := m) (by omega)
  simpa [wt, dp_zero] using h

lemma colossal_N : Colossal N := by
  refine ⟨by decide, (1 : ℝ) / 92, by norm_num, ?_⟩
  intro m hm
  have H (q : ℕ) (hq : 0 < q) :
      divisorPowerSum q 1 / (q : ℝ) ^ (1 + (1 : ℝ) / 92) =
        wt 1 q / (q : ℝ) ^ ((1 : ℝ) / 92) := by
    rw [dp_one, Real.rpow_add (by exact_mod_cast hq), Real.rpow_one]
    simp [wt, abund, div_div]
  change divisorPowerSum m 1 / (m : ℝ) ^ (1 + (1 : ℝ) / 92) ≤
    divisorPowerSum N 1 / (N : ℝ) ^ (1 + (1 : ℝ) / 92)
  rw [H m (by omega), H N (by decide)]
  simpa using wt_bound 1 1 92 (by decide)
    (fun p hp => local_bound 1 1 92 hp (bounds_1 hp).1 (bounds_1 hp).2)
    (m := m) (show 0 < m by omega)

lemma miserable_N : Miserable N := by
  refine ⟨by decide, (1 : ℝ) / 5, by norm_num, ?_⟩
  intro m hm
  have h := wt_bound 2 1 5 (by decide)
    (fun p hp => local_bound 2 1 5 hp (bounds_2 hp).1 (bounds_2 hp).2) hm
  have hpos (q : ℕ) (hq : 0 < q) : 0 < (q : ℝ) ^ ((1 : ℝ) / 5) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hq) _
  have H (q : ℕ) (hq : 0 < q) :
      divisorPowerSum q 1 / ((q : ℝ) ^ (1 - (1 : ℝ) / 5) * divisorPowerSum q 0) =
        (wt 2 q / (q : ℝ) ^ ((1 : ℝ) / 5))⁻¹ := by
    rw [dp_one, dp_zero, Real.rpow_sub (by exact_mod_cast hq), Real.rpow_one]
    simp only [wt, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, if_false, abund]
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have ht := (tau_pos hq.ne').ne'
    have hr := (hpos q hq).ne'
    field_simp
  change divisorPowerSum N 1 / ((N : ℝ) ^ (1 - (1 : ℝ) / 5) * divisorPowerSum N 0) ≤
    divisorPowerSum m 1 / ((m : ℝ) ^ (1 - (1 : ℝ) / 5) * divisorPowerSum m 0)
  rw [H N (by decide), H m hm]
  apply (inv_le_inv₀ (div_pos (wt_pos 2 (show N ≠ 0 by decide)) (hpos N (by decide)))
    (div_pos (wt_pos 2 hm.ne') (hpos m hm))).2
  simpa using h

end OMA.A328549

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a328549.main) := by
  intro h
  have hm := (h OMA.A328549.N).mp
    (Or.inr ⟨OMA.A328549.superior_N, OMA.A328549.colossal_N, OMA.A328549.deep_N,
      OMA.A328549.miserable_N⟩)
  norm_num [OMA.A328549.N] at hm
