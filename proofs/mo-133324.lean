import OMAStatements.S_mo_133324

/-!
Existence of consecutive primes with small relative gap via divergence of the
prime reciprocal series, and exact counting of CRT half-residue blocks.
-/

private lemma exists_close_primes (K : ℕ) (hK : 1 ≤ K) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ K * (q - p) ≤ p := by
  let P : ℕ → ℕ := Nat.nth Nat.Prime
  have hP_prime : ∀ n, (P n).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime
  have hP_strict : StrictMono P :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hP0 : P 0 = 2 := Nat.nth_prime_zero_eq_two
  by_contra hnone
  push Not at hnone
  have hstep_nat : ∀ n, (K + 1) * P n < K * P (n + 1) := by
    intro n
    have hlt : P n < P (n + 1) := hP_strict (Nat.lt_succ_self n)
    have hgap : P n < K * (P (n + 1) - P n) := hnone (P n) (P (n + 1)) (hP_prime n) (hP_prime (n + 1)) hlt
    zify [hlt.le] at hgap ⊢
    linarith
  let r : ℝ := ((K : ℝ) + 1) / (K : ℝ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hr_gt_one : 1 < r := by
    rw [one_lt_div hK_pos]
    linarith
  have hgeom : ∀ n, (2 : ℝ) * r ^ n ≤ (P n : ℝ) := by
    intro n
    induction n with
    | zero =>
      simp [hP0]
    | succ n ih =>
      have hstep_real : ((K : ℝ) + 1) * (P n : ℝ) ≤ (K : ℝ) * (P (n + 1) : ℝ) := by
        exact_mod_cast (hstep_nat n).le
      have hr_mul : r * (P n : ℝ) ≤ (P (n + 1) : ℝ) := by
        dsimp [r]
        rw [div_mul_eq_mul_div, div_le_iff₀ hK_pos]
        linarith
      calc
        (2 : ℝ) * r ^ (n + 1) = r * ((2 : ℝ) * r ^ n) := by ring
        _ ≤ r * (P n : ℝ) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ (P (n + 1) : ℝ) := hr_mul
  have hr_inv_nonneg : 0 ≤ r⁻¹ := inv_nonneg.mpr (by linarith)
  have hr_inv_lt_one : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt_one
  have hsum_geom : Summable (fun n : ℕ => (r⁻¹) ^ n) :=
    summable_geometric_of_lt_one hr_inv_nonneg hr_inv_lt_one
  have hsum_P : Summable (fun n : ℕ => (1 : ℝ) / (P n : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum_geom
    have hrn_pos : (0 : ℝ) < r ^ n := pow_pos (by linarith) n
    have hP_ge : r ^ n ≤ (P n : ℝ) := by linarith [hgeom n]
    rw [one_div, inv_pow]
    exact inv_anti₀ hrn_pos hP_ge
  let f : Nat.Primes → ℕ := fun p => Nat.count Nat.Prime p.1
  have hf_inj : Function.Injective f := by
    intro p q hpq
    apply Subtype.ext
    have hp := Nat.nth_count p.2
    have hq := Nat.nth_count q.2
    dsimp [f] at hpq
    rw [← hp, ← hq, hpq]
  have hsum_primes : Summable (fun p : Nat.Primes => (1 : ℝ) / (p : ℝ)) := by
    have hcomp := hsum_P.comp_injective hf_inj
    refine hcomp.congr fun p => ?_
    dsimp [Function.comp_def, P, f]
    rw [Nat.nth_count p.2]
  exact Nat.Primes.not_summable_one_div hsum_primes

private lemma card_halfResidues_pq_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    (OMA.S_mo_133324.halfResidues p q (p * q)).card ≤ (p / 2) * (q / 2) := by
  have hsub : (OMA.S_mo_133324.halfResidues p q (p * q)).card ≤
      ((Finset.range (p / 2)) ×ˢ (Finset.range (q / 2))).card := by
    refine Finset.card_le_card_of_injOn (fun x => (x % p, x % q)) ?_ ?_
    · intro x hx
      simp only [OMA.S_mo_133324.halfResidues, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range] at hx ⊢
      exact hx.2
    · intro x hx y hy hxy
      simp only [OMA.S_mo_133324.halfResidues, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_range] at hx hy
      have hmodp : x % p = y % p := (Prod.ext_iff.mp hxy).1
      have hmodq : x % q = y % q := (Prod.ext_iff.mp hxy).2
      have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq.ne
      rcases le_total x y with hle | hle
      · have hdp : p ∣ y - x := (Nat.modEq_iff_dvd' hle).mp hmodp
        have hdq : q ∣ y - x := (Nat.modEq_iff_dvd' hle).mp hmodq
        have hdpq : p * q ∣ y - x := hcop.mul_dvd_of_dvd_of_dvd hdp hdq
        have hlt : y - x < p * q := lt_of_le_of_lt (Nat.sub_le y x) hy.1
        have hzero : y - x = 0 := Nat.eq_zero_of_dvd_of_lt hdpq hlt
        omega
      · have hdp : p ∣ x - y := (Nat.modEq_iff_dvd' hle).mp hmodp.symm
        have hdq : q ∣ x - y := (Nat.modEq_iff_dvd' hle).mp hmodq.symm
        have hdpq : p * q ∣ x - y := hcop.mul_dvd_of_dvd_of_dvd hdp hdq
        have hlt : x - y < p * q := lt_of_le_of_lt (Nat.sub_le x y) hx.1
        have hzero : x - y = 0 := Nat.eq_zero_of_dvd_of_lt hdpq hlt
        omega
  simpa [Finset.card_product, Finset.card_range] using hsub

private lemma card_halfResidues_Mq_ge {p q M : ℕ} (hpq : p < q) (hbound : M * (q - p) ≤ p / 2) :
    M * (p / 2 - M * (q - p)) ≤ (OMA.S_mo_133324.halfResidues p q (M * q)).card := by
  let d := q - p
  have hq : q = p + d := (Nat.add_sub_of_le hpq.le).symm
  have hq_pos : 0 < q := lt_of_le_of_lt (Nat.zero_le p) hpq
  let S := (Finset.range M) ×ˢ (Finset.range (p / 2 - M * d))
  have hcard : S.card ≤ (OMA.S_mo_133324.halfResidues p q (M * q)).card := by
    refine Finset.card_le_card_of_injOn (fun jr : ℕ × ℕ => jr.1 * q + jr.2) ?_ ?_
    · intro jr hjr
      simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hjr
      rcases hjr with ⟨hj, hr⟩
      have hr_lt_p2 : jr.2 < p / 2 := lt_of_lt_of_le hr (Nat.sub_le _ _)
      have hp2_le_q2 : p / 2 ≤ q / 2 := Nat.div_le_div_right hpq.le
      have hr_lt_q2 : jr.2 < q / 2 := lt_of_lt_of_le hr_lt_p2 hp2_le_q2
      have hq2_lt_q : q / 2 < q := Nat.div_lt_self hq_pos (by decide)
      have hr_lt_q : jr.2 < q := lt_trans hr_lt_q2 hq2_lt_q
      have hlt_Mq : jr.1 * q + jr.2 < M * q := by
        calc
          jr.1 * q + jr.2 < jr.1 * q + q := Nat.add_lt_add_left hr_lt_q _
          _ = (jr.1 + 1) * q := by ring
          _ ≤ M * q := Nat.mul_le_mul_right q hj
      have hmod_q : (jr.1 * q + jr.2) % q = jr.2 := by
        rw [Nat.add_comm (jr.1 * q) jr.2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt_q]
      have hjd : jr.1 * d + jr.2 < p / 2 := by
        have hjMd : jr.1 * d ≤ M * d := Nat.mul_le_mul_right d hj.le
        omega
      have hp2_lt_p : p / 2 < p := Nat.div_lt_self (by omega) (by decide)
      have hjd_lt_p : jr.1 * d + jr.2 < p := lt_trans hjd hp2_lt_p
      have hmod_p : (jr.1 * q + jr.2) % p = jr.1 * d + jr.2 := by
        have hdecomp : jr.1 * q + jr.2 = (jr.1 * d + jr.2) + jr.1 * p := by
          rw [hq]
          ring
        rw [hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hjd_lt_p]
      simp only [OMA.S_mo_133324.halfResidues, Finset.mem_coe, Finset.mem_filter,
        Finset.mem_range]
      refine ⟨hlt_Mq, ?_, ?_⟩
      · rw [hmod_p]
        exact hjd
      · rw [hmod_q]
        exact hr_lt_q2
    · intro jr₁ hjr₁ jr₂ hjr₂ heq
      simp only [S, Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hjr₁ hjr₂
      have hr₁ : jr₁.2 < q := by omega
      have hr₂ : jr₂.2 < q := by omega
      have hmod := congrArg (· % q) heq
      dsimp only at heq hmod
      rw [Nat.add_comm (jr₁.1 * q) jr₁.2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₁,
        Nat.add_comm (jr₂.1 * q) jr₂.2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₂] at hmod
      have hj_mul : jr₁.1 * q = jr₂.1 * q := by omega
      have hj_eq : jr₁.1 = jr₂.1 := Nat.eq_of_mul_eq_mul_right hq_pos hj_mul
      exact Prod.ext hj_eq hmod
  simpa [S, d, Finset.card_product, Finset.card_range] using hcard

theorem OMA.solution : type_of% @OMA.S_mo_133324.main := by
  intro C
  let M := max C 1
  have hM_pos : 1 ≤ M := le_max_right C 1
  have hC_le_M : C ≤ M := le_max_left C 1
  obtain ⟨p, q, hp, hq, hpq, hgap⟩ := exists_close_primes (16 * M) (by omega)
  let d := q - p
  have hd_pos : 1 ≤ d := Nat.sub_pos_of_lt hpq
  have hq_eq : q = p + d := (Nat.add_sub_of_le hpq.le).symm
  have hgap' : 16 * M * d ≤ p := by simpa [d, Nat.mul_assoc] using hgap
  have h2Md : 2 * (M * d) ≤ 16 * M * d := by nlinarith
  have hbound : M * d ≤ p / 2 := by omega
  have hM_le_p : M ≤ p := by
    have : M ≤ 16 * M * d := by nlinarith
    exact le_trans this hgap'
  let N := M * q
  have hN_pos : 0 < N := Nat.mul_pos hM_pos (by omega)
  have hCN : C * q ≤ N := Nat.mul_le_mul_right q hC_le_M
  have hN_le_pq : N ≤ p * q := Nat.mul_le_mul_right q hM_le_p
  have hpq_le : 4 * (OMA.S_mo_133324.halfResidues p q (p * q)).card ≤ p * q := by
    have hcard := card_halfResidues_pq_le hp hq hpq
    have hp2 : 2 * (p / 2) ≤ p := Nat.mul_div_le p 2
    have hq2 : 2 * (q / 2) ≤ q := Nat.mul_div_le q 2
    have hmul : 4 * ((p / 2) * (q / 2)) = (2 * (p / 2)) * (2 * (q / 2)) := by ring
    nlinarith
  have hstep_N : 3 * q ≤ 8 * (p / 2 - M * d) := by
    have hp2 : p ≤ 2 * (p / 2) + 1 := by omega
    have h8Md : 8 * (M * d) + 3 * d + 4 ≤ 16 * M * d := by nlinarith
    omega
  have hN_ge : 3 * N ≤ 8 * (OMA.S_mo_133324.halfResidues p q N).card := by
    have hcard := card_halfResidues_Mq_ge hpq hbound
    calc
      3 * N = M * (3 * q) := by dsimp [N]; ring
      _ ≤ M * (8 * (p / 2 - M * d)) := Nat.mul_le_mul_left M hstep_N
      _ = 8 * (M * (p / 2 - M * d)) := by ring
      _ ≤ 8 * (OMA.S_mo_133324.halfResidues p q N).card := Nat.mul_le_mul_left 8 hcard
  refine ⟨p, q, N, hp, hq, hpq, hN_pos, hCN, hN_le_pq, ?_⟩
  have hp_pos_q : (0 : ℚ) < (p : ℚ) * (q : ℚ) := by
    have : 0 < p * q := Nat.mul_pos hp.pos hq.pos
    exact_mod_cast this
  have hN_pos_q : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN_pos
  have h1 : ((OMA.S_mo_133324.halfResidues p q (p * q)).card : ℚ) / ((p : ℚ) * q) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hp_pos_q (by norm_num)]
    have : 4 * ((OMA.S_mo_133324.halfResidues p q (p * q)).card : ℚ) ≤ (p : ℚ) * (q : ℚ) := by
      exact_mod_cast hpq_le
    linarith
  have h2 : (3 : ℚ) / 8 ≤ ((OMA.S_mo_133324.halfResidues p q N).card : ℚ) / (N : ℚ) := by
    rw [div_le_div_iff₀ (by norm_num) hN_pos_q]
    have : 3 * (N : ℚ) ≤ 8 * ((OMA.S_mo_133324.halfResidues p q N).card : ℚ) := by
      exact_mod_cast hN_ge
    linarith
  linarith
