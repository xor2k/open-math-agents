import OMAStatements.S_mo_362045
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_362045.main := by
  constructor
  · intro r₁ r₂ s₁ s₂ μ₁ μ₂ d₁ e₁ d₂ e₂
    constructor
    · simp [Fintype.sum_sum_type]
    · simp [Fintype.sum_sum_type]
  · intro p μ lam ν n₀ e hp he
    have hp_real : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    have hdiff : ∀ n : ℕ, n₀ ≤ n → e (n + 1) - e n = μ * (p - 1) * p ^ n + lam := by
      intro n hn
      have h1 := he n hn
      have h2 := he (n + 1) (by omega)
      rw [h1, h2, pow_succ]
      have hmul : μ * (p ^ n * p) = μ * p ^ n + μ * (p - 1) * p ^ n := by
        have hp1 : p = 1 + (p - 1) := by omega
        calc μ * (p ^ n * p) = μ * (p ^ n * (1 + (p - 1))) := by rw [← hp1]
          _ = μ * p ^ n + μ * (p - 1) * p ^ n := by ring
      rw [hmul, mul_add, mul_one]; omega
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (e n : ℝ) / (p : ℝ) ^ n) Filter.atTop (nhds (μ : ℝ)) := by
      have hrem : Filter.Tendsto (fun n : ℕ ↦ ((lam : ℝ) * n + ν) / (p : ℝ) ^ n)
          Filter.atTop (nhds 0) := by
        have hlin : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / (p : ℝ) ^ n) Filter.atTop (nhds 0) := by
          have hppos : (0 : ℝ) < p - 1 := by linarith
          refine squeeze_zero' (g := fun n : ℕ ↦ (4 / ((p - 1 : ℝ) ^ 2)) / (n : ℝ)) ?_ ?_ ?_
          · exact Filter.Eventually.of_forall fun n ↦ by positivity
          · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
            have hm_exists : ∃ s : ℕ, n = s + 2 := ⟨n - 2, by omega⟩
            obtain ⟨s, rfl⟩ := hm_exists
            have haux : ∀ k : ℕ, 1 + (k : ℝ) * ((p : ℝ) - 1) +
                (k : ℝ) * ((k : ℝ) - 1) / 2 * ((p : ℝ) - 1) ^ 2 ≤ (1 + ((p : ℝ) - 1)) ^ k := by
              intro k; induction k with
              | zero => simp
              | succ r ih =>
                rw [pow_succ]
                have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
                have hbase : 0 ≤ 1 + ((p : ℝ) - 1) := by linarith
                have hterm : 0 ≤ (r : ℝ) * ((r : ℝ) - 1) * ((p : ℝ) - 1) ^ 3 := by
                  cases r with
                  | zero => simp
                  | succ t => rw [show ((t + 1 : ℕ) : ℝ) - 1 = (t : ℝ) by push_cast; ring]; positivity
                calc 1 + ((r + 1 : ℕ) : ℝ) * ((p : ℝ) - 1) +
                        ((r + 1 : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) - 1) / 2 * ((p : ℝ) - 1) ^ 2
                    ≤ (1 + (r : ℝ) * ((p : ℝ) - 1) +
                        (r : ℝ) * ((r : ℝ) - 1) / 2 * ((p : ℝ) - 1) ^ 2) *
                        (1 + ((p : ℝ) - 1)) := by
                      push_cast
                      nlinarith [hterm, sq_nonneg ((p : ℝ) - 1)]
                  _ ≤ (1 + ((p : ℝ) - 1)) ^ r * (1 + ((p : ℝ) - 1)) :=
                      mul_le_mul_of_nonneg_right ih hbase
            have hbinom := haux (s + 2)
            rw [show (1 : ℝ) + ((p : ℝ) - 1) = (p : ℝ) by ring] at hbinom
            have hquad : ((s + 2 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) / 2 * ((p : ℝ) - 1) ^ 2 ≤ (p : ℝ) ^ (s + 2) := by
              push_cast at hbinom ⊢
              linarith [show (0 : ℝ) ≤ ((s : ℝ) + 2) * ((p : ℝ) - 1) by positivity]
            have hs1 : (0 : ℝ) < (s + 2 : ℕ) := by positivity
            have hs2 : (1 : ℝ) ≤ (s + 1 : ℕ) := by exact_mod_cast (show 1 ≤ s + 1 by omega)
            have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (s + 2) := by positivity
            rw [div_le_div_iff₀ hpow_pos hs1]
            calc ((s + 2 : ℕ) : ℝ) * ((s + 2 : ℕ) : ℝ)
                ≤ 4 * (((s + 2 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) / 2) := by push_cast at hs2 ⊢; nlinarith
              _ = (4 / ((p : ℝ) - 1) ^ 2) *
                  (((s + 2 : ℕ) : ℝ) * ((s + 1 : ℕ) : ℝ) / 2 * ((p : ℝ) - 1) ^ 2) := by
                field_simp [hppos.ne']
              _ ≤ (4 / ((p : ℝ) - 1) ^ 2) * (p : ℝ) ^ (s + 2) :=
                mul_le_mul_of_nonneg_left hquad (by positivity)
          · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hconst : Filter.Tendsto (fun n : ℕ ↦ (ν : ℝ) / (p : ℝ) ^ n) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hp_real)
        have hsum : Filter.Tendsto (fun n : ℕ ↦ (lam : ℝ) * ((n : ℝ) / (p : ℝ) ^ n) + (ν : ℝ) / (p : ℝ) ^ n)
            Filter.atTop (nhds 0) := by
          simpa using (hlin.const_mul (lam : ℝ)).add hconst
        refine hsum.congr fun n ↦ by ring
      have hev : (fun n : ℕ ↦ (e n : ℝ) / (p : ℝ) ^ n) =ᶠ[Filter.atTop]
          (fun n : ℕ ↦ (μ : ℝ) + ((lam : ℝ) * n + ν) / (p : ℝ) ^ n) := by
        filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
        have hpn : (p : ℝ) ^ n ≠ 0 := by positivity
        rw [he n hn]; push_cast; field_simp [hpn]; ring
      exact (by simpa using hrem.const_add (μ : ℝ) :
        Filter.Tendsto (fun n : ℕ ↦ (μ : ℝ) + ((lam : ℝ) * n + ν) / (p : ℝ) ^ n)
          Filter.atTop (nhds (μ : ℝ))).congr' hev.symm
    refine ⟨hdiff, hlim, ?_, ?_⟩
    · rintro ⟨rfl, rfl⟩ n hn; rw [he n hn]; simp
    · intro h
      have h0 := h n₀ le_rfl
      have h1 := h (n₀ + 1) (by omega)
      have hd := hdiff n₀ le_rfl
      rw [h0, h1, tsub_self] at hd
      have hμp : μ * (p - 1) * p ^ n₀ = 0 := by omega
      have hlam : lam = 0 := by omega
      have hμ : μ = 0 := by
        rcases mul_eq_zero.mp hμp with h' | hp0
        · rcases mul_eq_zero.mp h' with hμ0 | hp1
          · exact hμ0
          · omega
        · exact absurd hp0 (pow_ne_zero n₀ (by omega))
      exact ⟨hμ, hlam⟩
