import OMAStatements.S_mo_444307

namespace OMA.S_mo_444307_aux

open OMA.S_mo_444307 Set MeasureTheory
open scoped ContDiff ENNReal

private lemma perturbed_eq_on_const {α β γ c : ℝ} {u : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hu : ∀ z ∈ U, u z = 1) {z : ℝ × ℝ} (hz : z ∈ U) :
    perturbed α β γ c u z =
      γ * (γ + 1) / z.1 ^ 2 - α * c ^ (-1 / β) * γ / z.1 := by
  have hnhds : ∀ w ∈ U, u =ᶠ[nhds w] fun _ => (1 : ℝ) := fun w hw =>
    Filter.eventually_of_mem (hU.mem_nhds hw) hu
  have hdx : ∀ w ∈ U, dx u w = 0 := fun w hw => by
    simp [dx, (hnhds w hw).fderiv_eq, fderiv_const]
  have hdy : ∀ w ∈ U, dy u w = 0 := fun w hw => by
    simp [dy, (hnhds w hw).fderiv_eq, fderiv_const]
  have hdx_nhds : dx u =ᶠ[nhds z] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) hdx
  have hdy_nhds : dy u =ᶠ[nhds z] fun _ => (0 : ℝ) :=
    Filter.eventually_of_mem (hU.mem_nhds hz) hdy
  have hdxx : dx (dx u) z = 0 := by
    simp [dx, hdx_nhds.fderiv_eq, fderiv_const]
  have hdyy : dy (dy u) z = 0 := by
    simp [dy, hdy_nhds.fderiv_eq, fderiv_const]
  have hdxy : dx (dy u) z = 0 := by
    simp [dx, hdy_nhds.fderiv_eq, fderiv_const]
  simp only [perturbed, hu z hz, hdx z hz, hdy z hz, hdxx, hdyy, hdxy]
  ring

private lemma volume_prod_Ioo (a₁ b₁ a₂ b₂ : ℝ) :
    volume (Ioo a₁ b₁ ×ˢ Ioo a₂ b₂) = ENNReal.ofReal (b₁ - a₁) * ENNReal.ofReal (b₂ - a₂) := by
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]

end OMA.S_mo_444307_aux

open OMA.S_mo_444307 Set MeasureTheory
open scoped ContDiff ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_444307.main := by
  intro α β γ c a hα _hβ hγ0 hγ1 hc ha p hp
  have hx₀ : (1 / (α - 1)) * a ^ (1 - α) < 0 := by
    apply mul_neg_of_neg_of_pos
    · exact div_neg_of_pos_of_neg one_pos (sub_neg.mpr hα)
    · exact Real.rpow_pos_of_pos ha _
  have h_open : IsOpen (modelDomain α a) := isOpen_Ioi.prod isOpen_Ioo
  have h_mem : ((0 : ℝ), (1 / 2 : ℝ)) ∈ modelDomain α a := by
    refine ⟨hx₀, ?_⟩
    constructor <;> norm_num
  rcases Metric.isOpen_iff.mp h_open _ h_mem with ⟨r0, hr0, hball⟩
  let f : ContDiffBump ((0 : ℝ), (1 / 2 : ℝ)) := ⟨r0 / 4, r0 / 2, by positivity, by linarith⟩
  let u : ℝ × ℝ → ℝ := f
  have htsupp : tsupport u ⊆ modelDomain α a := by
    intro z hz
    have hz' : z ∈ Metric.closedBall ((0 : ℝ), (1 / 2 : ℝ)) (r0 / 2) := by
      have := f.tsupport_eq
      simp only [u] at hz
      rw [this] at hz
      exact hz
    apply hball
    rw [Metric.mem_closedBall] at hz'
    rw [Metric.mem_ball]
    linarith
  refine ⟨u, f.contDiff, f.hasCompactSupport, htsupp, ?_⟩
  intro hLp
  set r : ℝ := r0 / 4 with hr_def
  have hr_pos : 0 < r := by positivity
  have hr_sub : Metric.ball ((0 : ℝ), (1 / 2 : ℝ)) r ⊆ {z | u z = 1} ∩ modelDomain α a := by
    intro z hz
    rw [Metric.mem_ball] at hz
    refine ⟨?_, ?_⟩
    · show f z = 1
      apply f.one_of_mem_closedBall
      rw [Metric.mem_closedBall]
      exact hz.le
    · apply hball
      rw [Metric.mem_ball]
      linarith
  let U : Set (ℝ × ℝ) := Ioo (-r) r ×ˢ Ioo (1 / 2 - r) (1 / 2 + r)
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hU_sub : U ⊆ {z | u z = 1} ∩ modelDomain α a := by
    intro z hz
    apply hr_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have h1 := hz.1
    have h2 := hz.2
    simp only [mem_Ioo] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h1.1, h1.2]
    · rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h2.1, h2.2]
  have hu_U : ∀ z ∈ U, u z = 1 := fun z hz => (hU_sub hz).1
  have hU_dom : U ⊆ modelDomain α a := fun z hz => (hU_sub hz).2
  set A : ℝ := γ * (γ + 1)
  set B : ℝ := α * c ^ (-1 / β) * γ
  have hA_ne : A ≠ 0 := mul_ne_zero hγ0 (fun h => hγ1 (by linarith))
  have hA_pos : 0 < |A| := abs_pos.mpr hA_ne
  set δ : ℝ := min r (|A| / (2 * (|B| + 1)))
  have hδ_pos : 0 < δ := lt_min hr_pos (by positivity)
  have hδ_le_r : δ ≤ r := min_le_left _ _
  have hδ_le_B : δ ≤ |A| / (2 * (|B| + 1)) := min_le_right _ _
  let S : Set (ℝ × ℝ) := Ioo 0 δ ×ˢ Ioo (1 / 2 - r) (1 / 2 + r)
  have hS_sub_U : S ⊆ U := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], lt_of_lt_of_le hz.1.2 hδ_le_r⟩, hz.2⟩
  have hS_sub_dom : S ⊆ modelDomain α a := hS_sub_U.trans hU_dom
  have hLpS : MemLp (perturbed α β γ c u) p (volume.restrict S) :=
    hLp.mono_measure (Measure.restrict_mono hS_sub_dom le_rfl)
  have hS_vol : volume S ≠ ⊤ := by
    rw [OMA.S_mo_444307_aux.volume_prod_Ioo]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hS_vol
  have hLp1 : MemLp (perturbed α β γ c u) 1 (volume.restrict S) :=
    hLpS.mono_exponent hp
  have hM_lt : ∫⁻ z in S, ‖perturbed α β γ c u z‖ₑ ∂volume < ⊤ := by
    rw [← eLpNorm_one_eq_lintegral_enorm]
    exact hLp1.eLpNorm_lt_top
  set M : ℝ≥0∞ := ∫⁻ z in S, ‖perturbed α β γ c u z‖ₑ ∂volume
  set K : ℝ := M.toReal + 1
  have hK_pos : 0 < K := by positivity
  have hM_lt_K : M < ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_toReal hM_lt.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hK_pos).mpr (lt_add_one _)
  set c₀ : ℝ := |A| / 8
  have hc₀_pos : 0 < c₀ := by positivity
  set ε : ℝ := min (δ / 2) (r * c₀ / K)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have h2ε_le : 2 * ε ≤ δ := by linarith [min_le_left (δ / 2) (r * c₀ / K)]
  have hε_le_K : ε ≤ r * c₀ / K := min_le_right _ _
  let R : Set (ℝ × ℝ) := Ioo ε (2 * ε) ×ˢ Ioo (1 / 2 - r) (1 / 2 + r)
  have hR_meas : MeasurableSet R := measurableSet_Ioo.prod measurableSet_Ioo
  have hR_sub_S : R ⊆ S := by
    intro z hz
    exact ⟨⟨lt_trans hε_pos hz.1.1, lt_of_lt_of_le hz.1.2 h2ε_le⟩, hz.2⟩
  have h_lower : ∀ z ∈ R, ENNReal.ofReal (c₀ / ε ^ 2) ≤ ‖perturbed α β γ c u z‖ₑ := by
    intro z hz
    have hzS : z ∈ S := hR_sub_S hz
    have hzU : z ∈ U := hS_sub_U hzS
    rw [OMA.S_mo_444307_aux.perturbed_eq_on_const hU_open hu_U hzU]
    rw [Real.enorm_eq_ofReal_abs]
    apply ENNReal.ofReal_le_ofReal
    have hx_pos : 0 < z.1 := hzS.1.1
    have hx_lt_δ : z.1 < δ := hzS.1.2
    have hx_lt_2ε : z.1 < 2 * ε := hz.1.2
    have hBx : |B| * z.1 ≤ |A| / 2 := by
      have h1 : |B| * z.1 ≤ |B| * δ := mul_le_mul_of_nonneg_left hx_lt_δ.le (abs_nonneg B)
      have h2 : |B| * δ ≤ |B| * (|A| / (2 * (|B| + 1))) :=
        mul_le_mul_of_nonneg_left hδ_le_B (abs_nonneg B)
      have h3 : |B| * (|A| / (2 * (|B| + 1))) ≤ |A| / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
        nlinarith [abs_nonneg B, hA_pos]
      linarith
    have hnum : |A| / 2 ≤ |A - B * z.1| := by
      have htri : |A| ≤ |A - B * z.1| + |B * z.1| := by
        calc |A| = |(A - B * z.1) + B * z.1| := by ring_nf
          _ ≤ |A - B * z.1| + |B * z.1| := abs_add_le _ _
      have hBz : |B * z.1| = |B| * z.1 := by rw [abs_mul, abs_of_pos hx_pos]
      linarith
    have hfrac : A / z.1 ^ 2 - B / z.1 = (A - B * z.1) / z.1 ^ 2 := by
      field_simp
    rw [hfrac, abs_div, abs_sq]
    have hx2_pos : 0 < z.1 ^ 2 := by positivity
    have hx2_lt : z.1 ^ 2 ≤ 4 * ε ^ 2 := by nlinarith
    calc c₀ / ε ^ 2 = (|A| / 2) / (4 * ε ^ 2) := by simp only [c₀]; field_simp; ring
      _ ≤ |A - B * z.1| / (4 * ε ^ 2) := by gcongr
      _ ≤ |A - B * z.1| / z.1 ^ 2 := by gcongr
  have h_int_R : ENNReal.ofReal (c₀ / ε ^ 2) * volume R ≤ M := by
    calc ENNReal.ofReal (c₀ / ε ^ 2) * volume R
        = ∫⁻ _ in R, ENNReal.ofReal (c₀ / ε ^ 2) ∂volume := (setLIntegral_const R _).symm
      _ ≤ ∫⁻ z in R, ‖perturbed α β γ c u z‖ₑ ∂volume :=
          lintegral_mono_ae ((ae_restrict_mem hR_meas).mono h_lower)
      _ ≤ M := lintegral_mono_set hR_sub_S
  have h_vol_R : volume R = ENNReal.ofReal ε * ENNReal.ofReal (2 * r) := by
    rw [OMA.S_mo_444307_aux.volume_prod_Ioo]
    congr 2 <;> ring
  have h_K_le : K ≤ (c₀ / ε ^ 2) * (ε * (2 * r)) := by
    have h1 : K * ε ≤ r * c₀ := by
      have := (le_div_iff₀ hK_pos).mp hε_le_K
      linarith
    have h2 : (c₀ / ε ^ 2) * (ε * (2 * r)) = 2 * (r * c₀ / ε) := by
      field_simp
    rw [h2]
    have h3 : K ≤ r * c₀ / ε := (le_div_iff₀ hε_pos).mpr h1
    linarith
  have h_contra : ENNReal.ofReal K ≤ M := by
    calc ENNReal.ofReal K
        ≤ ENNReal.ofReal ((c₀ / ε ^ 2) * (ε * (2 * r))) := ENNReal.ofReal_le_ofReal h_K_le
      _ = ENNReal.ofReal (c₀ / ε ^ 2) * (ENNReal.ofReal ε * ENNReal.ofReal (2 * r)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (c₀ / ε ^ 2) * volume R := by rw [← h_vol_R]
      _ ≤ M := h_int_R
  exact absurd (h_contra.trans_lt hM_lt_K) (lt_irrefl _)
