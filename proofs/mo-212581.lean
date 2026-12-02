import OMAStatements.S_mo_212581

open Set MeasureTheory OMA.S_mo_212581

private def coeff : Fin 2 → ℝ → ℝ := ![fun _ => 0, id]

private noncomputable def step : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun _ => 1)

private lemma transpose_apply (φ : ℝ → ℝ) (x : ℝ) :
    (∑ k : Fin 2, (-1 : ℝ) ^ (k : ℕ) * iteratedDeriv k (fun t => coeff k t * φ t) x) =
      -deriv (fun t => t * φ t) x := by
  simp [Fin.sum_univ_two, coeff, iteratedDeriv_one]

private lemma in_kernel_iff (u : ℝ → ℝ) :
    InDistKer (-1) 1 coeff u ↔ MemLp u 2 (volume.restrict (Icc (-1 : ℝ) 1)) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo (-1 : ℝ) 1 →
        (∫ x in (-1 : ℝ)..1, u x * deriv (fun t => t * φ t) x) = 0 := by
  unfold InDistKer
  simp only [Nat.reduceAdd, transpose_apply, mul_neg, intervalIntegral.integral_neg, neg_eq_zero]

private lemma test_zero {φ : ℝ → ℝ} (hφ : tsupport φ ⊆ Ioo (-1 : ℝ) 1)
    {x : ℝ} (hx : x ∉ Ioo (-1 : ℝ) 1) : φ x = 0 := by
  by_contra hn
  exact hx (hφ (subset_tsupport φ hn))

private lemma step_in_kernel : InDistKer (-1) 1 coeff step := by
  rw [in_kernel_iff]
  refine ⟨memLp_indicator_const 2 measurableSet_Ioi 1 (Or.inr (measure_ne_top _ _)), ?_⟩
  intro φ hφ _ hs
  let g : ℝ → ℝ := fun t => t * φ t
  change (∫ x in (-1 : ℝ)..1, step x * deriv g x) = 0
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_id.mul hφ
  have hstep : ∀ x, step x * deriv g x = (Ioi (0 : ℝ)).indicator (deriv g) x := by
    intro x
    by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [step, hx]
  simp_rw [hstep]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    setIntegral_indicator measurableSet_Ioi]
  have hinter : Ioc (-1 : ℝ) 1 ∩ Ioi 0 = Ioc 0 1 := by
    ext x
    constructor
    · exact fun ⟨hx, hx₀⟩ => ⟨hx₀, hx.2⟩
    · exact fun hx => ⟨⟨by linarith [hx.1], hx.2⟩, hx.1⟩
  rw [hinter, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_deriv_eq_sub' g rfl
      (fun x _ => hg.differentiable (by simp) x)
      (hg.continuous_deriv (by simp)).continuousOn]
  have hpos : φ 1 = 0 := test_zero hs (by simp)
  simp [g, hpos]

private lemma smooth_kernel_constant {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ (⊤ : ℕ∞) v (Icc (-1 : ℝ) 1))
    (hker : InDistKer (-1) 1 coeff v) :
    EqOn v (fun _ => v (-1)) (Icc (-1 : ℝ) 1) := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hd := hv.differentiableOn (by simp)
  have hu : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc hab
  let d := derivWithin v (Icc (-1 : ℝ) 1)
  have hcd : ContinuousOn d (Icc (-1 : ℝ) 1) :=
    hv.continuousOn_derivWithin hu (by simp)
  have hprod : ContinuousOn (fun x => x * d x) (Icc (-1 : ℝ) 1) :=
    continuous_id.continuousOn.mul hcd
  have hweak : ∀ᵐ x ∂(volume : Measure ℝ), x ∈ Ioo (-1 : ℝ) 1 → x * d x = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hprod.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
    intro φ hφ hc hs
    have hz := ((in_kernel_iff v).mp hker).2 φ hφ hc hs
    let g : ℝ → ℝ := fun t => t * φ t
    have hg : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_id.mul hφ
    have hvd : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivWithinAt v (d x) (uIcc (-1 : ℝ) 1) x := by
      simpa only [uIcc_of_le hab.le] using fun x hx => (hd x hx).hasDerivWithinAt
    have hcd' : ContinuousOn d (uIcc (-1 : ℝ) 1) := by
      rwa [uIcc_of_le hab.le]
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
      hvd (fun x _ => (hg.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt)
      hcd'.intervalIntegrable ((hg.continuous_deriv (by simp)).intervalIntegrable (-1) 1)
    change (∫ x in (-1 : ℝ)..1, v x * deriv g x) = 0 at hz
    rw [hz] at hibp
    have hpos : φ 1 = 0 := test_zero hs (by simp)
    have hneg : φ (-1) = 0 := test_zero hs (by simp)
    have hi : (∫ x in (-1 : ℝ)..1, d x * g x) = 0 := by
      simpa [g, hpos, hneg] using hibp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-1 : ℝ) 1)]
    · rw [← intervalIntegral.integral_of_le hab.le, ← hi]
      apply intervalIntegral.integral_congr
      intro x _
      simp only [smul_eq_mul, g]
      ring
    · intro x hx
      simp [test_zero hs (fun h => hx (Ioo_subset_Ioc_self h))]
  have hae : d =ᵐ[volume.restrict (Icc (-1 : ℝ) 1)] (fun _ => 0) := by
    change ∀ᵐ x ∂volume.restrict (Icc (-1 : ℝ) 1), d x = 0
    rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hweak, (volume : Measure ℝ).ae_ne (0 : ℝ)] with x hx hne hmem
    exact (mul_eq_zero.mp (hx hmem)).resolve_left hne
  have hzero := Measure.eqOn_Icc_of_ae_eq volume hab.ne hae hcd continuousOn_const
  exact constant_of_derivWithin_zero hd (fun x hx => hzero (Ico_subset_Icc_self hx))

private lemma step_distance (c : ℝ) :
    (∫ x in (-1 : ℝ)..1, (step x - c) ^ 2) = c ^ 2 + (1 - c) ^ 2 := by
  have hleft : EqOn (fun _ => c ^ 2) (fun x => (step x - c) ^ 2) (uIoo (-1 : ℝ) 0) := by
    rw [uIoo_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    intro x hx
    simp [step, not_lt_of_ge hx.2.le]
  have hright : EqOn (fun _ => (1 - c) ^ 2) (fun x => (step x - c) ^ 2) (uIoo (0 : ℝ) 1) := by
    rw [uIoo_of_le zero_le_one]
    intro x hx
    simp [step, hx.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_const.congr_uIoo hleft) (intervalIntegrable_const.congr_uIoo hright),
    ← intervalIntegral.integral_congr_uIoo hleft, ← intervalIntegral.integral_congr_uIoo hright]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_212581.main := by
  intro h
  have hc : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (coeff k) := by
    intro k
    fin_cases k <;> simp [coeff, contDiff_const, contDiff_id]
  obtain ⟨v, hv, hker, hdist⟩ :=
    h (-1) 1 (by norm_num) 1 coeff hc step step_in_kernel (1 / 2) (by norm_num)
  have heq := smooth_kernel_constant hv hker
  have hd :
      (∫ x in (-1 : ℝ)..1, (step x - v x) ^ 2) =
        (∫ x in (-1 : ℝ)..1, (step x - v (-1)) ^ 2) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    intro x hx
    change (step x - v x) ^ 2 = (step x - v (-1)) ^ 2
    rw [heq hx]
  rw [hd, step_distance] at hdist
  nlinarith [sq_nonneg (v (-1) - 1 / 2)]
