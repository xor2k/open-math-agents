import OMAStatements.S_mo_476598

open Filter Topology

namespace OMAHelper476598
open OMA.S_mo_476598

lemma notCI {f : ℂ → ℂ} {a L : ℂ} (ha : ‖a‖ = 1) (hL : L ≠ 0)
    (h : Tendsto (fun w => (w - a) * f w) (𝓝[≠] a) (𝓝 L)) : ¬ CircleIntegrable f 0 1 := by
  intro hf
  have ha' : a ∈ Metric.sphere (0:ℂ) |(1:ℝ)| := by simpa using ha
  rw [← image_circleMap_Ioc] at ha'
  obtain ⟨θ0, hθ0, rfl⟩ := ha'
  set a := circleMap 0 1 θ0 with ha_def
  have hs : Tendsto (slope (circleMap 0 1) θ0) (𝓝[≠] θ0) (𝓝 (a * Complex.I)) :=
    hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_circleMap 0 1 θ0)
  have ha0 : a ≠ 0 := by intro h0; simp [h0] at ha
  have hsne : ∀ᶠ θ in 𝓝[≠] θ0, slope (circleMap 0 1) θ0 θ ≠ 0 :=
    hs.eventually_ne (mul_ne_zero ha0 Complex.I_ne_zero)
  have hne : ∀ᶠ θ in 𝓝[≠] θ0, θ ≠ θ0 := self_mem_nhdsWithin
  have hwne : ∀ᶠ θ in 𝓝[≠] θ0, circleMap 0 1 θ ≠ a := by
    filter_upwards [hsne] with θ h1 h2
    apply h1
    simp [slope, h2, ha_def]
  have hc : Tendsto (circleMap 0 1) (𝓝[≠] θ0) (𝓝[≠] a) := by
    apply tendsto_nhdsWithin_iff.2 ⟨?_, hwne⟩
    exact ((continuous_circleMap 0 1).tendsto θ0).mono_left nhdsWithin_le_nhds
  have hG := (h.comp hc).div hs (mul_ne_zero ha0 Complex.I_ne_zero)
  set M := L / (a * Complex.I)
  have hM : M ≠ 0 := div_ne_zero hL (mul_ne_zero ha0 Complex.I_ne_zero)
  have hH : Tendsto (fun θ : ℝ => ((θ - θ0 : ℝ) : ℂ) * f (circleMap 0 1 θ)) (𝓝[≠] θ0) (𝓝 M) := by
    refine hG.congr' ?_
    filter_upwards [hne, hwne] with θ h1 h2
    simp only [Pi.div_apply, Function.comp_apply, slope, Complex.real_smul, vsub_eq_sub]
    rw [← ha_def]
    have h3 : (θ:ℂ) - θ0 ≠ 0 := by exact_mod_cast sub_ne_zero.2 h1
    have h4 : circleMap 0 1 θ - a ≠ 0 := sub_ne_zero.2 h2
    push_cast
    field_simp
  have hev : ∀ᶠ θ in 𝓝[≠] θ0, ‖M‖/2 ≤ ‖((θ - θ0 : ℝ) : ℂ) * f (circleMap 0 1 θ)‖ :=
    hH.norm.eventually (Ici_mem_nhds (by linarith [norm_pos_iff.2 hM]))
  have hO : (fun θ : ℝ => (θ - θ0)⁻¹) =O[𝓝[≠] θ0] (fun θ => f (circleMap 0 1 θ)) := by
    refine Asymptotics.IsBigO.of_bound (2 / ‖M‖) ?_
    filter_upwards [hev, hne] with θ h1 h2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    have hm : 0 < ‖M‖ := norm_pos_iff.2 hM
    have ht : 0 < |θ - θ0| := abs_pos.2 (sub_ne_zero.2 h2)
    rw [norm_inv, Real.norm_eq_abs, ← one_div, div_le_iff₀ ht, div_mul_eq_mul_div,
      div_mul_eq_mul_div, le_div_iff₀ hm]
    linarith
  have hmem : θ0 ∈ Set.uIcc 0 (2 * Real.pi) := by
    rw [Set.uIcc_of_le (by positivity)]
    exact Set.Ioc_subset_Icc_self hθ0
  exact not_intervalIntegrable_of_sub_inv_isBigO_punctured hO
    (by positivity : (0:ℝ) ≠ 2 * Real.pi) hmem hf

lemma K0 (w : ℂ) : collatzKernel w 0 = w + 1 := by simp [collatzKernel]

lemma key (z : ℂ) (hz : ‖z‖ = 1) (h8 : z^8 ≠ 1) :
    ¬ CircleIntegrable (fun w => w⁻¹ * collatzKernel z w⁻¹ * collatzKernel w 0) 0 1 := by
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have h2 : z^2 - 1 ≠ 0 := fun h => h8 (by linear_combination (z^6+z^4+z^2+1)*h)
  have h2' : z^2 + 1 ≠ 0 := fun h => h8 (by linear_combination (z^6 - z^4+z^2-1)*h)
  have h8' : z^8 - 1 ≠ 0 := sub_ne_zero.2 h8
  have ha0 : z^2 ≠ 0 := pow_ne_zero _ hz0
  have hd1 : 1 - z^4 * (z^2)⁻¹^3 ≠ 0 := by
    have : 1 - z^4 * (z^2)⁻¹^3 = (z^2 - 1) / z^2 := by field_simp
    rw [this]; exact div_ne_zero h2 ha0
  have hd2 : 1 - z^4 * (z^2)⁻¹^6 ≠ 0 := by
    have : 1 - z^4 * (z^2)⁻¹^6 = (z^8 - 1) / z^8 := by field_simp
    rw [this]; exact div_ne_zero h8' (pow_ne_zero _ hz0)
  set R : ℂ → ℂ := fun w => 1 / (1 - z ^ 4 * w⁻¹ ^ 3) + z ^ 2 * w⁻¹ ^ 4 / (1 - z ^ 4 * w⁻¹ ^ 6)
    with hRdef
  have hR : ContinuousAt R (z^2) := by
    simp only [hRdef]
    fun_prop (disch := assumption)
  apply notCI (a := z^2) (L := z * (z^2 + 1))
  · simp [hz]
  · exact mul_ne_zero hz0 h2'
  · have hg : ContinuousAt (fun w => z * (w + 1) + (w - z^2) * (w⁻¹ * R w * (w + 1))) (z^2) := by
      have : ContinuousAt (fun w : ℂ => w⁻¹) (z^2) := continuousAt_inv₀ ha0
      fun_prop
    have hlim := hg.tendsto.mono_left (nhdsWithin_le_nhds (s := {z^2}ᶜ))
    simp only [sub_self, zero_mul, add_zero] at hlim
    refine hlim.congr' ?_
    have hw0 : ∀ᶠ w in 𝓝[≠] (z^2), w ≠ 0 :=
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds ha0)
    filter_upwards [hw0, self_mem_nhdsWithin] with w hw hwa
    have hwa' : w - z^2 ≠ 0 := sub_ne_zero.2 hwa
    have e : collatzKernel z w⁻¹ = z / (1 - z^2*w⁻¹) + R w := by
      simp only [collatzKernel, hRdef]; ring
    have e2 : z / (1 - z^2*w⁻¹) = z * w / (w - z^2) := by
      field_simp
    rw [K0, e, e2]
    generalize R w = r
    field_simp

lemma count8 : {z : ℂ | z^8 = 1}.Countable :=
  ((Polynomial.nthRoots 8 (1:ℂ)).toFinset.finite_toSet.subset (fun z hz => by
    simp only [Finset.mem_coe, Multiset.mem_toFinset]
    exact (Polynomial.mem_nthRoots (by norm_num)).2 hz)).countable

lemma intZero (h g : ℂ → ℂ) (hg : ∀ z : ℂ, ‖z‖ = 1 → z^8 ≠ 1 → g z = 0) :
    (∮ z in C(0, 1), h z * g z) = 0 := by
  unfold circleIntegral
  apply intervalIntegral.integral_zero_ae
  have hc : (circleMap 0 1 ⁻¹' {z : ℂ | z^8 = 1}).Countable :=
    count8.preimage_circleMap 0 one_ne_zero
  filter_upwards [hc.ae_notMem MeasureTheory.volume] with θ hθ _
  rw [hg _ (by simp) hθ]
  simp

end OMAHelper476598

open OMA.S_mo_476598 OMAHelper476598 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476598.main) := by
  intro hmain
  have hstep : ∀ n x y, iteratedKernel (n+1) x y = step (iteratedKernel n) x y := by
    intro n x y; simp only [iteratedKernel, Function.iterate_succ_apply']
  have h1 : ∀ z : ℂ, ‖z‖ = 1 → z^8 ≠ 1 → iteratedKernel 1 z 0 = 0 := by
    intro z hz h8
    rw [hstep]
    simp only [iteratedKernel, Function.iterate_zero, id, step]
    rw [circleIntegral.integral_undef (key z hz h8), mul_zero]
  have h2 : ∀ n x, iteratedKernel (n+2) x 0 = 0 := by
    intro n
    induction n with
    | zero =>
      intro x
      rw [hstep]
      have := intZero (fun z => z⁻¹ * collatzKernel x z⁻¹) (fun z => iteratedKernel 1 z 0) h1
      simp only [step, this, mul_zero]
    | succ n ih =>
      intro x
      show iteratedKernel ((n+2)+1) x 0 = 0
      rw [hstep]
      simp [step, ih, circleIntegral]
  have hT := (tendsto_add_atTop_iff_nat 2).2 (hmain 0 0 (by simp) (by simp))
  simp only [h2, sub_zero, inv_one] at hT
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hT)
