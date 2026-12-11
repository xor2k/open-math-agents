import OMAStatements.S_mo_143126

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_143126.main := by
  intro α β σ L hσ
  set g : ℝ → ℝ := fun x => (OMA.S_mo_143126.numerator α β σ L x).re with hg
  have hpos : ∀ x : ℝ, 0 < 1 + x ^ 2 * σ ^ 2 := fun x => by positivity
  have hcont : Continuous g := by
    have h1 : Continuous fun x : ℝ => Real.rpow (1 + x ^ 2 * σ ^ 2) L := by
      have : Continuous fun x : ℝ => (1 + x ^ 2 * σ ^ 2) ^ L :=
        Continuous.rpow_const (by fun_prop) (fun x => Or.inl (hpos x).ne')
      exact this
    have h2 : Continuous fun x : ℝ => OMA.S_mo_143126.numerator α β σ L x := by
      unfold OMA.S_mo_143126.numerator
      apply Continuous.div
      · apply Continuous.cexp
        apply Continuous.div (by fun_prop) (by fun_prop)
        intro x; exact_mod_cast (hpos x).ne'
      · exact Complex.continuous_ofReal.comp h1
      · intro x
        have : 0 < Real.rpow (1 + x ^ 2 * σ ^ 2) L := Real.rpow_pos_of_pos (hpos x) L
        exact_mod_cast this.ne'
    exact Complex.continuous_re.comp h2
  have hg0 : g 0 = Real.exp α := by
    have : Real.rpow (1 + (0:ℝ) ^ 2 * σ ^ 2) L = 1 := by
      show (1 + (0:ℝ) ^ 2 * σ ^ 2) ^ L = 1
      simp
    simp only [hg, OMA.S_mo_143126.numerator, this]
    simp [Complex.exp_ofReal_re]
  have hev : ∀ᶠ x in 𝓝 (0:ℝ), Real.exp α / 2 < g x := by
    apply hcont.continuousAt.eventually (lt_mem_nhds _)
    rw [hg0]; linarith [Real.exp_pos α]
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set c := Real.exp α / 2 with hc
  have hcpos : 0 < c := by positivity
  refine ⟨r / 2, by positivity, ?_⟩
  have hf : (fun x => (OMA.S_mo_143126.integrand α β σ L x).re) = fun x => g x / x := by
    funext x; simp [OMA.S_mo_143126.integrand, hg]
  simp only [hf]
  have hlow : ∀ᶠ ε in 𝓝[>] (0:ℝ), c * (Real.log (r/2) - Real.log ε) ≤ ∫ x in ε..r/2, g x / x := by
    have : Set.Ioo (0:ℝ) (r/2) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by positivity)
    filter_upwards [this] with ε hε
    obtain ⟨he0, her⟩ := hε
    have hint : ∫ x in ε..r/2, c * x⁻¹ = c * (Real.log (r/2) - Real.log ε) := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos he0 (by positivity),
        Real.log_div (by positivity) he0.ne']
    rw [← hint]
    apply intervalIntegral.integral_mono_on her.le
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ continuousOn_id
      intro x hx
      rw [Set.uIcc_of_le her.le] at hx
      exact (lt_of_lt_of_le he0 hx.1).ne'
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.div hcont.continuousOn continuousOn_id
      intro x hx
      rw [Set.uIcc_of_le her.le] at hx
      exact (lt_of_lt_of_le he0 hx.1).ne'
    · intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le he0 hx.1
      have hgx : c < g x := hball (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hx0]; linarith [hx.2])
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hgx.le (inv_nonneg.mpr hx0.le)
  refine tendsto_atTop_mono' _ hlow ?_
  apply Tendsto.const_mul_atTop hcpos
  apply tendsto_atTop_add_const_left
  exact tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
