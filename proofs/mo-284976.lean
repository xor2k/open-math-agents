import OMAStatements.S_mo_284976

open Filter
open scoped BigOperators Topology

-- The factors telescope by the difference-of-squares identity.
private lemma radical_product_mul (t : ℝ) (ht : 0 ≤ t) (n : ℕ) :
    (∏ k ∈ Finset.range n, (Real.sqrt (1 + t ^ (2 ^ k : ℕ)))⁻¹) *
      Real.sqrt (1 - t ^ (2 ^ n : ℕ)) = Real.sqrt (1 - t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : Real.sqrt (1 - (t ^ (2 ^ n : ℕ)) ^ 2) =
        Real.sqrt (1 + t ^ (2 ^ n : ℕ)) * Real.sqrt (1 - t ^ (2 ^ n : ℕ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    have hc : (Real.sqrt (1 + t ^ (2 ^ n : ℕ)))⁻¹ *
        Real.sqrt (1 - (t ^ (2 ^ n : ℕ)) ^ 2) = Real.sqrt (1 - t ^ (2 ^ n : ℕ)) := by
      rw [hs, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    rw [Finset.prod_range_succ, pow_succ (2 : ℕ), pow_mul t (2 ^ n) 2, mul_assoc, hc, ih]

private lemma tendsto_radical_product (t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    Tendsto (fun n : ℕ => ∏ k ∈ Finset.range n, (Real.sqrt (1 + t ^ (2 ^ k : ℕ)))⁻¹)
      atTop (𝓝 (Real.sqrt (1 - t))) := by
  rcases ht₁.lt_or_eq with hlt | rfl
  · have hpow : Tendsto (fun n : ℕ => t ^ (2 ^ n : ℕ)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one ht hlt).comp
        (tendsto_atTop_mono (fun n : ℕ => n.lt_two_pow_self.le) tendsto_id)
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (1 - t ^ (2 ^ n : ℕ))) atTop (𝓝 1) := by
      have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      simpa using (hone.sub hpow).sqrt
    have hdiv : Tendsto (fun n : ℕ => Real.sqrt (1 - t) / Real.sqrt (1 - t ^ (2 ^ n : ℕ)))
        atTop (𝓝 (Real.sqrt (1 - t))) := by
      simpa only [div_eq_mul_inv, inv_one, mul_one] using
        (hsqrt.inv₀ one_ne_zero).const_mul (Real.sqrt (1 - t))
    refine hdiv.congr fun n => ?_
    have hpos : 0 < Real.sqrt (1 - t ^ (2 ^ n : ℕ)) :=
      Real.sqrt_pos.2 (sub_pos.2 (pow_lt_one₀ ht hlt (by positivity)))
    exact (eq_div_iff hpos.ne').2 (radical_product_mul t ht n) |>.symm
  · have hbase : (Real.sqrt (1 + 1 : ℝ))⁻¹ < 1 := by
      apply inv_lt_one_iff₀.mpr
      right
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simp only [one_pow, Finset.prod_const, Finset.card_range, sub_self, Real.sqrt_zero]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase

-- adapted from `k61` in Erdos88.erdos_88.variants.kwan_sah_sauermann_sawhney.R1.H1.lean.
private lemma cos_eq_floor_sign_mul_abs (x : ℝ) :
    Real.cos x = (-1 : ℝ) ^ ⌊(x + Real.pi / 2) / Real.pi⌋ * |Real.cos x| := by
  let m := ⌊(x + Real.pi / 2) / Real.pi⌋
  change Real.cos x = (-1 : ℝ) ^ m * |Real.cos x|
  have hlo : (m : ℝ) * Real.pi ≤ x + Real.pi / 2 :=
    (le_div_iff₀ Real.pi_pos).1 (Int.floor_le _)
  have hhi : x + Real.pi / 2 < ((m : ℝ) + 1) * Real.pi :=
    (div_lt_iff₀ Real.pi_pos).1 (Int.lt_floor_add_one _)
  have hnonneg : 0 ≤ Real.cos (x - (m : ℝ) * Real.pi) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hshift : Real.cos x = (-1 : ℝ) ^ m * Real.cos (x - (m : ℝ) * Real.pi) := by
    simpa only [sub_add_cancel] using Real.cos_add_int_mul_pi (x - (m : ℝ) * Real.pi) m
  have habs : |Real.cos x| = Real.cos (x - (m : ℝ) * Real.pi) := by
    rw [hshift, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, abs_of_nonneg hnonneg]
  rw [habs]
  exact hshift

theorem OMA.solution : type_of% @OMA.S_mo_284976.main := by
  intro x
  have ht : Real.sin x ^ 2 ≤ 1 := by
    nlinarith only [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]
  have hp := tendsto_radical_product (Real.sin x ^ 2) (sq_nonneg _) ht
  rw [← Real.abs_cos_eq_sqrt_one_sub_sin_sq] at hp
  exact (cos_eq_floor_sign_mul_abs x).symm ▸ hp.const_mul _
