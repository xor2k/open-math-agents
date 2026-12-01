import OMAStatements.S_mo_143126

open Filter MeasureTheory Set
open scoped Topology
open OMA.S_mo_143126

private lemma continuous_numerator (α β σ L : ℝ) : Continuous (numerator α β σ L) := by
  have hbase (x : ℝ) : 0 < 1 + x ^ 2 * σ ^ 2 := by positivity
  have hbase_ne (x : ℝ) : ((1 + x ^ 2 * σ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hbase x).ne'
  have hpow_ne (x : ℝ) : ((Real.rpow (1 + x ^ 2 * σ ^ 2) L : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (hbase x) L).ne'
  have hpow : Continuous (fun x : ℝ => Real.rpow (1 + x ^ 2 * σ ^ 2) L) :=
    (show Continuous (fun x : ℝ => 1 + x ^ 2 * σ ^ 2) by fun_prop).rpow_const
      (fun x => Or.inl (hbase x).ne')
  unfold numerator
  fun_prop (disch := assumption)

/-- A continuous positive coefficient at the origin gives a divergent logarithmic lower bound. -/
private lemma tendsto_integral_div_atTop {f : ℝ → ℝ} (hf : Continuous f) (hzero : 0 < f 0) :
    ∃ δ : ℝ, 0 < δ ∧
      Tendsto (fun ε : ℝ => ∫ x in ε..δ, f x / x) (𝓝[>] 0) atTop := by
  let c := f 0 / 2
  have hc : 0 < c := half_pos hzero
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), c < f x :=
    continuousAt_const.eventually_lt hf.continuousAt (half_lt_self hzero)
  obtain ⟨δ, hδ, hlocal⟩ := (nhdsGT_basis_Ioc (0 : ℝ)).eventually_iff.mp
    (eventually_nhdsWithin_of_eventually_nhds hnear)
  refine ⟨δ, hδ, ?_⟩
  have hlog : Tendsto (fun ε : ℝ => Real.log (δ / ε)) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, div_eq_mul_inv] using
      Real.tendsto_log_atTop.comp ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hδ)
  refine tendsto_atTop_mono' _ ?_ (hlog.const_mul_atTop hc)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  -- adapted from `small` in proofs/Erdos297.erdos_297.variants.general.R1.H3.lean
  have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume ε δ := by
    refine intervalIntegrable_inv_iff.mpr (Or.inr ?_)
    rw [uIcc_of_le hε.2.le]
    exact fun h => hε.1.not_ge h.1
  have hquot : IntervalIntegrable (fun x : ℝ => f x / x) volume ε δ :=
    (hf.continuousOn.div continuous_id.continuousOn
      (fun x (hx : x ∈ Icc ε δ) => (hε.1.trans_le hx.1).ne')).intervalIntegrable_of_Icc hε.2.le
  calc
    c * Real.log (δ / ε) = ∫ x in ε..δ, c * x⁻¹ := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hε.1 hδ]
    _ ≤ ∫ x in ε..δ, f x / x := by
      refine intervalIntegral.integral_mono_on hε.2.le (hinv.const_mul c) hquot fun x hx => ?_
      rw [← div_eq_mul_inv]
      have hxpos := hε.1.trans_le hx.1
      exact div_le_div_of_nonneg_right (hlocal ⟨hxpos, hx.2⟩).le hxpos.le

theorem OMA.solution : type_of% @OMA.S_mo_143126.main := by
  intro α β σ L _
  have hzero : (numerator α β σ L 0).re = Real.exp α := by
    simp [numerator, ← Complex.ofReal_exp]
  simpa only [Function.comp_apply, integrand, Complex.div_ofReal_re] using
    tendsto_integral_div_atTop (Complex.continuous_re.comp (continuous_numerator α β σ L))
      (by simpa only [Function.comp_apply, hzero] using Real.exp_pos α)
