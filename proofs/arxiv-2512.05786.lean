import OMAStatements.S_arxiv_2512_05786
import Mathlib
open OMA.S_arxiv_2512_05786

namespace RadialCounterexample

open Complex Set Filter
open scoped Topology

def domain : Set ℂ := {z | z.im ≠ 1 / 2 ∧ z.im ≠ -(1 / 2)}

noncomputable def field (z : ℂ) : ℂ :=
  if 1 / 2 < z.im then z - I
  else if z.im < -(1 / 2) then -(z + I)
  else I * z

lemma high_open : IsOpen {z : ℂ | 1 / 2 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im

lemma low_open : IsOpen {z : ℂ | z.im < -(1 / 2)} :=
  isOpen_lt Complex.continuous_im continuous_const

lemma mid_open : IsOpen {z : ℂ | -(1 / 2) < z.im ∧ z.im < 1 / 2} :=
  (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im continuous_const)

lemma domain_open : IsOpen domain := by
  change IsOpen ((Complex.im ⁻¹' {r : ℝ | r ≠ 1 / 2}) ∩
    (Complex.im ⁻¹' {r : ℝ | r ≠ -(1 / 2)}))
  exact (isOpen_ne.preimage Complex.continuous_im).inter
    (isOpen_ne.preimage Complex.continuous_im)

lemma high_mem {z : ℂ} (hz : 1 / 2 < z.im) : z ∈ domain := by
  change z.im ≠ 1 / 2 ∧ z.im ≠ -(1 / 2)
  constructor <;> intro he <;> linarith

lemma mid_eq {z : ℂ} (hz : -(1 / 2) < z.im ∧ z.im < 1 / 2) :
    field =ᶠ[𝓝 z] fun w => I * w := by
  filter_upwards [mid_open.mem_nhds hz] with w hw
  change -(1 / 2) < w.im ∧ w.im < 1 / 2 at hw
  simp only [field, if_neg (not_lt.mpr hw.2.le), if_neg (not_lt.mpr hw.1.le)]

lemma field_analytic : AnalyticOnNhd ℝ field domain := by
  intro z hz
  change z.im ≠ 1 / 2 ∧ z.im ≠ -(1 / 2) at hz
  by_cases hh : 1 / 2 < z.im
  · have ha : AnalyticAt ℝ (fun w : ℂ => w - I) z :=
      analyticAt_id.sub analyticAt_const
    apply ha.congr
    filter_upwards [high_open.mem_nhds hh] with w hw
    exact (if_pos hw).symm
  by_cases hl : z.im < -(1 / 2)
  · have ha : AnalyticAt ℝ (fun w : ℂ => -(w + I)) z :=
      (analyticAt_id.add analyticAt_const).neg
    apply ha.congr
    filter_upwards [low_open.mem_nhds hl] with w hw
    change w.im < -(1 / 2) at hw
    have hn : ¬ 1 / 2 < w.im := by linarith
    simp only [field, if_neg hn, if_pos hw]
  · have ha : AnalyticAt ℝ (fun w : ℂ => I * w) z :=
      analyticAt_const.mul analyticAt_id
    exact ha.congr (mid_eq ⟨lt_of_le_of_ne (le_of_not_gt hl) hz.2.symm,
      lt_of_le_of_ne (le_of_not_gt hh) hz.1⟩).symm

lemma star_mem {z : ℂ} (hz : z ∈ domain) : star z ∈ domain := by
  change z.im ≠ 1 / 2 ∧ z.im ≠ -(1 / 2) at hz
  change (star z).im ≠ 1 / 2 ∧ (star z).im ≠ -(1 / 2)
  simp only [Complex.star_def, Complex.conj_im]
  constructor <;> intro h
  · exact hz.2 (by linarith)
  · exact hz.1 (by linarith)

lemma field_star (z : ℂ) : field (star z) = -star (field z) := by
  simp only [field, Complex.star_def, Complex.conj_im]
  by_cases hh : 1 / 2 < z.im
  · have h₁ : ¬ 1 / 2 < -z.im := by linarith
    have h₂ : -z.im < -(1 / 2) := by linarith
    simp only [if_pos hh, if_neg h₁, if_pos h₂]
    simp
  by_cases hl : z.im < -(1 / 2)
  · have h₁ : 1 / 2 < -z.im := by linarith
    simp only [if_neg hh, if_pos hl, if_pos h₁]
    simp [sub_eq_add_neg]
  · have h₁ : ¬ 1 / 2 < -z.im := by linarith
    have h₂ : ¬ -z.im < -(1 / 2) := by linarith
    simp only [if_neg hh, if_neg hl, if_neg h₁, if_neg h₂]
    simp

lemma field_zero : field 0 = 0 := by
  norm_num [field]

lemma field_deriv_zero : Function.Bijective (fderiv ℝ field 0) := by
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ I
  have he : field =ᶠ[𝓝 (0 : ℂ)] (L : ℂ → ℂ) :=
    mid_eq (by norm_num)
  rw [(L.hasFDerivAt.congr_of_eventuallyEq he).fderiv]
  change Function.Bijective (fun z : ℂ => I * z)
  exact (Equiv.mulLeft₀ I Complex.I_ne_zero).bijective

lemma radial_obstruction (h : ℂ → ℂ) (H : ℂ → ℝ)
    (hh : ∀ z, 1 / 2 < z.im → DifferentiableAt ℝ h z)
    (hH : ∀ z, 1 / 2 < z.im → DifferentiableAt ℝ H (h z))
    (hs : ∀ z, 1 / 2 < z.im → Function.Bijective (fderiv ℝ h z))
    (he : ∀ z, 1 / 2 < z.im →
      ((fderiv ℝ h z) (z - I)).re = (fderiv ℝ H (h z)) I ∧
      ((fderiv ℝ h z) (z - I)).im = -(fderiv ℝ H (h z)) 1) : False := by
  let F : ℂ → ℝ := H ∘ h
  let D (z : ℂ) : ℂ →L[ℝ] ℝ := (fderiv ℝ H (h z)).comp (fderiv ℝ h z)
  have hD (z : ℂ) (hz : 1 / 2 < z.im) : HasFDerivAt F (D z) z :=
    (hH z hz).hasFDerivAt.comp z (hh z hz).hasFDerivAt
  have hrad (z : ℂ) (hz : 1 / 2 < z.im) : D z (z - I) = 0 := by
    let v := (fderiv ℝ h z) (z - I)
    have hv : v = v.re • (1 : ℂ) + v.im • I := by
      apply Complex.ext <;> simp
    change (fderiv ℝ H (h z)) v = 0
    conv_lhs => rw [hv]
    simp only [map_add, map_smul, smul_eq_mul]
    obtain ⟨hre, him⟩ := he z hz
    change v.re = _ at hre
    change v.im = _ at him
    rw [hre, him]
    ring
  have hconst (z : ℂ) (hz : 1 / 2 < z.im) : F z = F I := by
    let p (t : ℝ) : ℂ := I + t • (z - I)
    have hp (t : ℝ) : HasDerivAt p (z - I) t := by
      simpa [p] using ((hasDerivAt_id t).smul_const (z - I)).const_add I
    have hpt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 / 2 < (p t).im := by
      rw [show (p t).im = 1 + t * (z.im - 1) by simp [p]]
      have hw : 0 ≤ (1 - t) * (1 - (1 / 2 : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr ht.2) (by norm_num)
      rcases eq_or_lt_of_le ht.1 with h | h
      · simp [← h]
        norm_num
      · have hv := mul_pos h (sub_pos.mpr hz)
        linarith
    have hline (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (F ∘ p) (D (p t) (z - I)) t :=
      (hD (p t) (hpt t ht)).comp_hasDerivAt t (hp t)
    obtain ⟨t, ht, hmean⟩ := exists_deriv_eq_slope (F ∘ p) (by norm_num : (0 : ℝ) < 1)
      (fun t ht => (hline t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hline t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
    have hrt := hrad (p t) (hpt t ⟨ht.1.le, ht.2.le⟩)
    rw [show p t - I = t • (z - I) by simp [p], map_smul, smul_eq_mul] at hrt
    have hzero := (mul_eq_zero.mp hrt).resolve_left ht.1.ne'
    rw [(hline t ⟨ht.1.le, ht.2.le⟩).deriv, hzero] at hmean
    simp [p] at hmean
    linarith
  let z : ℂ := 1 + I
  have hz : 1 / 2 < z.im := by norm_num [z]
  have hloc : F =ᶠ[𝓝 z] fun _ => F I := by
    filter_upwards [high_open.mem_nhds hz] with w hw
    exact hconst w hw
  have hdz : D z = 0 :=
    (hD z hz).unique ((hasFDerivAt_const (F I) z).congr_of_eventuallyEq hloc)
  have hHZ (v : ℂ) : (fderiv ℝ H (h z)) v = 0 := by
    obtain ⟨u, rfl⟩ := (hs z hz).surjective v
    exact DFunLike.congr_fun hdz u
  obtain ⟨hr, hi⟩ := he z hz
  rw [hHZ] at hr
  rw [hHZ, neg_zero] at hi
  have hzv : (fderiv ℝ h z) (z - I) = 0 := Complex.ext hr hi
  have : z - I = 0 := by
    apply (hs z hz).injective
    simpa only [map_zero] using hzv
  simp [z] at this

end RadialCounterexample

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2512_05786.main) := by
  open RadialCounterexample in
  intro hm
  have h0 : (0 : ℂ) ∈ domain := by norm_num [domain]
  obtain ⟨V, h, H, hV, hmap, hh, hd, hH, he⟩ :=
    hm domain field domain_open h0 (fun _ hz => star_mem hz)
      field_analytic field_zero field_deriv_zero (fun z _ => field_star z)
  have hmem (z : ℂ) (hz : 1 / 2 < z.im) : h z ∈ V := by
    exact hmap.mapsTo (high_mem hz)
  apply radial_obstruction h H
    (fun z hz => (hh z (high_mem hz)).differentiableAt)
    (fun z hz => (hH (h z) (hmem z hz)).differentiableAt)
    (fun z hz => hd z (high_mem hz))
  intro z hz
  simpa only [field, if_pos hz] using he z (high_mem hz)
