import OMAStatements.S_mo_70444

open Filter Topology

-- The normalized logarithm of a positive convergent sequence tends to zero.
-- adapted from `PowerRate.of_tendsto` in proofs/Green92.green_92.variants.chase_lower.lean
private lemma tendsto_log_div_log_nat {f : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hf : Tendsto f atTop (𝓝 r)) :
    Tendsto (fun k : ℕ => Real.log (f k) / Real.log (k : ℝ)) atTop (𝓝 0) :=
  (hf.log hr.ne').div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma tendsto_exponential_log_ratio {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : ℕ => Real.log (r / (r + k)) / Real.log (k : ℝ)) atTop (𝓝 (-1)) := by
  have hscaled : Tendsto (fun k : ℕ => r / (r + k) * k) atTop (𝓝 r) := by
    simpa [add_comm, div_mul_eq_mul_div, mul_div_assoc] using
      (tendsto_natCast_div_add_atTop (𝕜 := ℝ) r).const_mul r
  have hnorm := (tendsto_log_div_log_nat hr hscaled).sub_const 1
  simp only [zero_sub] at hnorm
  refine hnorm.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℕ)] with k hk
  have hk' : (1 : ℝ) < k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := zero_lt_one.trans hk'
  rw [Real.log_mul (div_pos hr (add_pos hr hk₀)).ne' hk₀.ne', add_div,
    div_self (Real.log_pos hk').ne', add_sub_cancel_right]

theorem OMA.solution : type_of% @OMA.S_mo_70444.main := by
  intro lam α hlam _ hnoninteger n c hc heq
  apply hnoninteger
  refine ⟨n, ?_⟩
  -- The gamma transform has logarithmic decay exponent α, and each factor contributes one.
  have hGamma : Tendsto
      (fun k : ℕ => α * (Real.log (lam / (lam + k)) / Real.log (k : ℝ))) atTop (𝓝 (-α)) := by
    simpa using (tendsto_exponential_log_ratio hlam).const_mul α
  have hProduct : Tendsto
      (fun k : ℕ => ∑ i : Fin n, Real.log (c i / (c i + k)) / Real.log (k : ℝ))
      atTop (𝓝 (-(n : ℝ))) := by
    simpa using tendsto_finsetSum (s := (Finset.univ : Finset (Fin n)))
      (fun i _ => tendsto_exponential_log_ratio (hc i))
  have hlog :
      (fun k : ℕ => α * (Real.log (lam / (lam + k)) / Real.log (k : ℝ))) =ᶠ[atTop]
      (fun k : ℕ => ∑ i : Fin n, Real.log (c i / (c i + k)) / Real.log (k : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h := congrArg Real.log (heq (k : ℝ) hk')
    rw [Real.log_rpow (div_pos hlam (add_pos hlam hk')),
      Real.log_prod (fun i _ => (div_pos (hc i) (add_pos (hc i) hk')).ne')] at h
    rw [← mul_div_assoc, ← Finset.sum_div, h]
  exact neg_injective (tendsto_nhds_unique (hGamma.congr' hlog) hProduct)
