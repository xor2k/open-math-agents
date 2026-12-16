import OMAStatements.S_mo_283096

namespace OMA.S_mo_283096_Proof

open OMA.S_mo_283096

private lemma three_le_tailPrime (n : ℕ) : (3 : ℝ) ≤ tailPrime n := by
  unfold tailPrime
  have hp0 : Nat.Prime (Nat.nth Nat.Prime 0) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOf_prime 0
  have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (n + 1) :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.succ_pos n)
  have h3 : 3 ≤ Nat.nth Nat.Prime (n + 1) := by
    have := hp0.two_le
    omega
  exact_mod_cast h3

private lemma tailPrime_lt_succ (n : ℕ) : tailPrime n < tailPrime (n + 1) := by
  unfold tailPrime
  have hlt : Nat.nth Nat.Prime (n + 1) < Nat.nth Nat.Prime (n + 2) :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.lt_succ_self (n + 1))
  exact_mod_cast hlt

private lemma one_lt_log_tailPrime (n : ℕ) : 1 < Real.log (tailPrime n) := by
  have h3 : (3 : ℝ) ≤ tailPrime n := three_le_tailPrime n
  have hpos : 0 < tailPrime n := by linarith
  rw [Real.lt_log_iff_exp_lt hpos]
  have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  linarith

private lemma geom_sum_inv_le {q : ℝ} (hq : 1 < q) (K : ℕ) :
    ∑ k ∈ Finset.range K, (q⁻¹) ^ k ≤ q / (q - 1) := by
  have hq_pos : 0 < q := by linarith
  have hqi_ne : q⁻¹ ≠ 1 := by
    intro h
    have : q = 1 := by
      have := congrArg (fun x => q * x) h
      simp [hq_pos.ne'] at this
      linarith
    linarith
  rw [geom_sum_eq hqi_ne]
  have hsub_neg : q⁻¹ - 1 < 0 := by
    have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
    linarith
  have hsub_pos : 0 < 1 - q⁻¹ := by linarith
  have hpow_nonneg : 0 ≤ (q⁻¹) ^ K := by positivity
  have heq : ((q⁻¹) ^ K - 1) / (q⁻¹ - 1) = (1 - (q⁻¹) ^ K) / (1 - q⁻¹) := by
    rw [← neg_div_neg_eq]
    ring_nf
  rw [heq]
  have hle1 : (1 - (q⁻¹) ^ K) / (1 - q⁻¹) ≤ 1 / (1 - q⁻¹) := by
    apply div_le_div_of_nonneg_right _ hsub_pos.le
    linarith
  have hEq2 : 1 / (1 - q⁻¹) = q / (q - 1) := by
    have hq_sub : q - 1 ≠ 0 := by linarith
    field_simp
  linarith

private lemma gapIntegers_finite_and_card_le {q a b : ℝ} (hq : 1 < q) (h1a : 1 < a) (hab : a < b) :
    (gapIntegers q a b).Finite ∧
    ((gapIntegers q a b).ncard : ℝ) ≤
      (b - a) * (q / (q - 1)) + (Real.log b / Real.log q + 1) := by
  have hq_pos : 0 < q := by linarith
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have h1b : 1 < b := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq
  have hlogb_pos : 0 < Real.log b := Real.log_pos h1b
  set K : ℕ := Nat.floor (Real.log b / Real.log q) + 1
  set S : Finset (ℕ × ℕ) :=
    (Finset.range K).biUnion fun k =>
      (Finset.Ico (Nat.floor (a / q ^ k) + 1) (Nat.floor (b / q ^ k) + 1)).image (fun m => (k, m))
  have hsub : gapIntegers q a b ⊆ (S : Set (ℕ × ℕ)) := by
    intro p hp
    rcases p with ⟨k, m⟩
    rcases hp with ⟨hm_odd, ha_lt, hb_lt⟩
    have hm_ne : m ≠ 0 := by
      intro h0
      subst h0
      exact Nat.not_odd_zero hm_odd
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm_ne
    have hqk_pos : 0 < q ^ k := pow_pos hq_pos k
    have hqk_lt_b : q ^ k < b := by
      calc q ^ k = q ^ k * 1 := (mul_one _).symm
        _ ≤ q ^ k * (m : ℝ) := by nlinarith
        _ < b := hb_lt
    have hk_log : (k : ℝ) * Real.log q < Real.log b := by
      rw [← Real.log_pow]
      exact Real.log_lt_log hqk_pos hqk_lt_b
    have hk_lt_div : (k : ℝ) < Real.log b / Real.log q :=
      (lt_div_iff₀ hlogq_pos).mpr hk_log
    have hk_le_floor : k ≤ Nat.floor (Real.log b / Real.log q) :=
      Nat.le_floor hk_lt_div.le
    have hk_mem : k ∈ Finset.range K := by
      rw [Finset.mem_range]
      omega
    have ha_div : a / q ^ k < (m : ℝ) := (div_lt_iff₀ hqk_pos).mpr (by linarith)
    have hb_div : (m : ℝ) < b / q ^ k := (lt_div_iff₀ hqk_pos).mpr (by linarith)
    have hm_lo : Nat.floor (a / q ^ k) + 1 ≤ m := by
      have hfl : Nat.floor (a / q ^ k) < m :=
        (Nat.floor_lt (div_nonneg ha_pos.le hqk_pos.le)).mpr ha_div
      omega
    have hm_hi : m < Nat.floor (b / q ^ k) + 1 := by
      have hfl : m ≤ Nat.floor (b / q ^ k) := Nat.le_floor hb_div.le
      omega
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨k, hk_mem, ?_⟩
    rw [Finset.mem_image]
    exact ⟨m, Finset.mem_Ico.mpr ⟨hm_lo, hm_hi⟩, rfl⟩
  refine ⟨S.finite_toSet.subset hsub, ?_⟩
  have hncard_le : (gapIntegers q a b).ncard ≤ S.card := by
    calc (gapIntegers q a b).ncard
        ≤ (S : Set (ℕ × ℕ)).ncard := Set.ncard_le_ncard hsub S.finite_toSet
      _ = S.card := Set.ncard_coe_finset S
  have hcard_S :
      S.card ≤ ∑ k ∈ Finset.range K, (Nat.floor (b / q ^ k) - Nat.floor (a / q ^ k)) := by
    calc S.card
        ≤ ∑ k ∈ Finset.range K,
            ((Finset.Ico (Nat.floor (a / q ^ k) + 1)
              (Nat.floor (b / q ^ k) + 1)).image (fun m => (k, m))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.range K,
            (Finset.Ico (Nat.floor (a / q ^ k) + 1) (Nat.floor (b / q ^ k) + 1)).card := by
          apply Finset.sum_le_sum
          intro k _
          exact Finset.card_image_le
      _ = ∑ k ∈ Finset.range K, (Nat.floor (b / q ^ k) - Nat.floor (a / q ^ k)) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [Nat.card_Ico]
          omega
  have hreal_card :
      ((gapIntegers q a b).ncard : ℝ) ≤
        ∑ k ∈ Finset.range K, ((Nat.floor (b / q ^ k) - Nat.floor (a / q ^ k) : ℕ) : ℝ) := by
    exact_mod_cast le_trans hncard_le hcard_S
  have hsum_bound :
      ∑ k ∈ Finset.range K, ((Nat.floor (b / q ^ k) - Nat.floor (a / q ^ k) : ℕ) : ℝ) ≤
        ∑ k ∈ Finset.range K, ((b - a) * (q⁻¹) ^ k + 1) := by
    apply Finset.sum_le_sum
    intro k _
    have hqk_pos : 0 < q ^ k := pow_pos hq_pos k
    have hdiv_le : a / q ^ k ≤ b / q ^ k := div_le_div_of_nonneg_right hab.le hqk_pos.le
    have hfl_le : Nat.floor (a / q ^ k) ≤ Nat.floor (b / q ^ k) := Nat.floor_mono hdiv_le
    rw [Nat.cast_sub hfl_le]
    have hfl_b : (Nat.floor (b / q ^ k) : ℝ) ≤ b / q ^ k :=
      Nat.floor_le (div_nonneg hb_pos.le hqk_pos.le)
    have hfl_a : a / q ^ k < (Nat.floor (a / q ^ k) : ℝ) + 1 :=
      Nat.lt_floor_add_one (a / q ^ k)
    have hinv : (b - a) * (q⁻¹) ^ k = b / q ^ k - a / q ^ k := by
      rw [inv_pow, ← div_eq_mul_inv, sub_div]
    linarith
  have hsum_eval :
      ∑ k ∈ Finset.range K, ((b - a) * (q⁻¹) ^ k + 1) =
        (b - a) * (∑ k ∈ Finset.range K, (q⁻¹) ^ k) + (K : ℝ) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
  have hK_le : (K : ℝ) ≤ Real.log b / Real.log q + 1 := by
    have hfl : (Nat.floor (Real.log b / Real.log q) : ℝ) ≤ Real.log b / Real.log q :=
      Nat.floor_le (div_nonneg hlogb_pos.le hlogq_pos.le)
    simp only [K, Nat.cast_add, Nat.cast_one]
    linarith
  have hgeom : ∑ k ∈ Finset.range K, (q⁻¹) ^ k ≤ q / (q - 1) := geom_sum_inv_le hq K
  have hba_nonneg : 0 ≤ b - a := by linarith
  have hmul_le :
      (b - a) * (∑ k ∈ Finset.range K, (q⁻¹) ^ k) ≤ (b - a) * (q / (q - 1)) :=
    mul_le_mul_of_nonneg_left hgeom hba_nonneg
  linarith

end OMA.S_mo_283096_Proof

theorem OMA.solution : type_of% @OMA.S_mo_283096.main := by
  intro q hq1 _hq3 hCram
  rcases hCram with ⟨C, hC, N, hN⟩
  have hlogq_pos : 0 < Real.log q := Real.log_pos hq1
  have hlog1C_pos : 0 < Real.log (1 + C) := Real.log_pos (by linarith)
  set D : ℝ := q * C / (q - 1) + (Real.log (1 + C) + 2) / Real.log q + 1
  refine ⟨D, ?_, N, ?_⟩
  · have hq_sub : 0 < q - 1 := by linarith
    have hq_pos : 0 < q := by linarith
    positivity
  · intro n hn
    set a : ℝ := OMA.S_mo_283096.tailPrime n
    set b : ℝ := OMA.S_mo_283096.tailPrime (n + 1)
    have h3a : (3 : ℝ) ≤ a := OMA.S_mo_283096_Proof.three_le_tailPrime n
    have hab : a < b := OMA.S_mo_283096_Proof.tailPrime_lt_succ n
    have h1a : 1 < a := by linarith
    have ha_pos : 0 < a := by linarith
    have hb_pos : 0 < b := by linarith
    have hlog_gt1 : 1 < Real.log a := OMA.S_mo_283096_Proof.one_lt_log_tailPrime n
    have hlog_pos : 0 < Real.log a := by linarith
    have h1_le_sq : 1 ≤ Real.log a ^ 2 := by nlinarith
    have hlog_le_sq : Real.log a ≤ Real.log a ^ 2 := by nlinarith
    have hgap : b - a ≤ C * Real.log a ^ 2 := hN n hn
    obtain ⟨hfin, hcard⟩ := OMA.S_mo_283096_Proof.gapIntegers_finite_and_card_le hq1 h1a hab
    refine ⟨hfin, ?_⟩
    have hloga_le_a : Real.log a ≤ a := by
      have := Real.log_le_sub_one_of_pos ha_pos
      linarith
    have hlogsq_le_asq : Real.log a ^ 2 ≤ a ^ 2 := by nlinarith
    have ha_le_asq : a ≤ a ^ 2 := by nlinarith
    have hb_le : b ≤ (1 + C) * a ^ 2 := by nlinarith
    have hlogb_le : Real.log b ≤ Real.log (1 + C) + 2 * Real.log a := by
      have h1 : Real.log b ≤ Real.log ((1 + C) * a ^ 2) :=
        Real.log_le_log hb_pos hb_le
      have h2 : Real.log ((1 + C) * a ^ 2) = Real.log (1 + C) + 2 * Real.log a := by
        rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
        ring
      linarith
    have hlogb_sq : Real.log b ≤ (Real.log (1 + C) + 2) * Real.log a ^ 2 := by
      nlinarith
    have hterm1 : (b - a) * (q / (q - 1)) ≤ (q * C / (q - 1)) * Real.log a ^ 2 := by
      have hqfrac_pos : 0 < q / (q - 1) := div_pos (by linarith) (by linarith)
      have h1 : (b - a) * (q / (q - 1)) ≤ (C * Real.log a ^ 2) * (q / (q - 1)) :=
        mul_le_mul_of_nonneg_right hgap hqfrac_pos.le
      have h2 : (C * Real.log a ^ 2) * (q / (q - 1)) = (q * C / (q - 1)) * Real.log a ^ 2 := by
        ring
      linarith
    have hterm2 :
        Real.log b / Real.log q + 1 ≤
          ((Real.log (1 + C) + 2) / Real.log q + 1) * Real.log a ^ 2 := by
      have h1 : Real.log b / Real.log q ≤
          ((Real.log (1 + C) + 2) * Real.log a ^ 2) / Real.log q :=
        div_le_div_of_nonneg_right hlogb_sq hlogq_pos.le
      have h2 : ((Real.log (1 + C) + 2) * Real.log a ^ 2) / Real.log q =
          ((Real.log (1 + C) + 2) / Real.log q) * Real.log a ^ 2 := by
        ring
      linarith
    have hD_eq :
        D * Real.log a ^ 2 =
          (q * C / (q - 1)) * Real.log a ^ 2 +
            ((Real.log (1 + C) + 2) / Real.log q + 1) * Real.log a ^ 2 := by
      simp only [D]
      ring
    linarith
