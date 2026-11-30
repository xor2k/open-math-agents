import OMAStatements.S_mo_245482
import Mathlib.Analysis.MeanInequalities

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ProbabilityTheory NNReal

namespace OMA.S_mo_245482

private lemma empirical_likelihood {H : Type*} [MeasurableSpace H] [MeasurableSingletonClass H]
    [DecidableEq H] (n : ℕ) (hn : 0 < n) (x : Fin n → H) :
    (∑ h ∈ univ.image x, empiricalMass x h = 1) ∧
      ∀ (Q : Measure H) [IsProbabilityMeasure Q],
        (∏ i, Q.real {x i}) ≤ ∏ i, empiricalMass x (x i) := by
  let s := univ.image x
  let w := empiricalMass x
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hw : ∀ h ∈ s, 0 < w h := by
    intro h hh
    obtain ⟨i, _, rfl⟩ := mem_image.mp hh
    have hc : 0 < (univ.filter (fun j => x j = x i)).card :=
      card_pos.mpr ⟨i, by simp⟩
    exact div_pos (by exact_mod_cast hc) hnR
  have hsum : ∑ h ∈ s, w h = 1 := by
    have hc := (card_eq_sum_card_image x univ).symm
    rw [card_univ, Fintype.card_fin] at hc
    simp only [w, empiricalMass, ← sum_div, ← Nat.cast_sum, s, hc, div_self hnR.ne']
  refine ⟨hsum, ?_⟩
  intro Q _
  let r : H → ℝ := fun h => Q.real {h} / w h
  have hr : ∀ h ∈ s, 0 ≤ r h :=
    fun h hh => div_nonneg measureReal_nonneg (hw h hh).le
  have hmass : ∑ h ∈ s, w h * r h ≤ 1 := by
    calc
      _ = ∑ h ∈ s, Q.real {h} := by
        apply sum_congr rfl
        intro h hh
        exact mul_div_cancel₀ _ (hw h hh).ne'
      _ = Q.real (⋃ h ∈ s, ({h} : Set H)) := by
        symm
        apply measureReal_biUnion_finset
        · intro a _ b _ hab
          exact Set.disjoint_singleton.mpr hab
        · exact fun h _ => measurableSet_singleton h
        · exact fun h _ => measure_ne_top Q {h}
      _ ≤ Q.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp
  -- The empirical frequencies weight the ratios of the competing masses to the fitted masses.
  have hgm := (Real.geom_mean_le_arith_mean_weighted s w r
    (fun h hh => (hw h hh).le) hsum hr).trans hmass
  have hpow := Real.rpow_le_rpow
    (Finset.prod_nonneg fun h hh => Real.rpow_nonneg (hr h hh) _) hgm hnR.le
  rw [Real.one_rpow, ← Real.finsetProd_rpow _ _ (fun h hh => Real.rpow_nonneg (hr h hh) _) _]
    at hpow
  have hratio : (∏ i, r (x i)) ≤ 1 := by
    apply le_of_eq_of_le _ hpow
    rw [← prod_fiberwise_of_maps_to' (t := s) (fun i _ => mem_image_of_mem x (mem_univ i))]
    apply prod_congr rfl
    intro h hh
    rw [prod_const, ← Real.rpow_mul (hr h hh)]
    have he : w h * (n : ℝ) = ((univ.filter (fun i => x i = h)).card : ℝ) :=
      div_mul_cancel₀ _ hnR.ne'
    rw [he, Real.rpow_natCast]
  rw [show (∏ i, r (x i)) = (∏ i, Q.real {x i}) / ∏ i, w (x i) from prod_div_distrib _ _] at hratio
  exact (div_le_one (prod_pos fun i _ => hw _ (mem_image_of_mem x (mem_univ i)))).mp hratio

private lemma constant_bool_kernel :
    (Measure.dirac false : Measure Bool) ≠ Measure.dirac true ∧
      ∀ n : ℕ, let K₀ := Kernel.const Bool (Measure.pi (fun _ : Fin n => Measure.dirac false))
        (⇑K₀ ∘ₘ Measure.dirac false) = (⇑K₀ ∘ₘ Measure.dirac true) := by
  constructor
  · intro h
    have hh := congrArg (fun (μ : Measure Bool) => μ {false}) h
    simp [Measure.dirac_apply' _ (measurableSet_singleton false)] at hh
  · intro n
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.bind_apply hs (Kernel.aemeasurable _)]
    simp

private lemma conditional_mean_tendsto
    {H : Type*} [MetricSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {Y : ℕ → Type*} [∀ n, MeasurableSpace (Y n)]
    (μ : ∀ n, Measure (Y n)) [∀ n, IsProbabilityMeasure (μ n)]
    (T : ∀ n, Y n → H) (hT : ∀ n, Measurable (T n)) (h : H)
    (hc : ∀ d : ℝ, 0 < d → Tendsto (fun n => (μ n).real {y | d ≤ dist (T n y) h})
      atTop (𝓝 0))
    (f : H → ℝ) (hf : Continuous f) (hb : ∀ h, f h ∈ Set.Icc 0 1) :
    Tendsto (fun n => ∫ y, f (T n y) ∂(μ n)) atTop (𝓝 (f h)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨d, hd, hclose⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (by positivity)
  have he := Metric.tendsto_nhds.mp (hc d hd) (ε / 2) (by positivity)
  filter_upwards [he] with n hn
  let s : Set (Y n) := {y | d ≤ dist (T n y) h}
  have hs : MeasurableSet s := measurableSet_le measurable_const ((hT n).dist measurable_const)
  let F : Y n → ℝ := fun y => f (T n y)
  have hFi : Integrable F (μ n) :=
    Integrable.of_mem_Icc 0 1 (hf.measurable.comp (hT n)).aemeasurable
      (ae_of_all _ fun y => hb (T n y))
  have hdiff : Integrable (fun y => F y - f h) (μ n) := hFi.sub (integrable_const _)
  let I : Y n → ℝ := s.indicator (fun _ => 1)
  have hI : Integrable I (μ n) := (integrable_const _).indicator hs
  have hbound : ∀ y, |F y - f h| ≤ ε / 2 + I y := by
    intro y
    by_cases hy : y ∈ s
    · rw [show I y = 1 from Set.indicator_of_mem hy _]
      have hFy := hb (T n y)
      have hh := hb h
      rw [abs_le]
      constructor <;> linarith [hFy.1, hFy.2, hh.1, hh.2]
    · rw [show I y = 0 from Set.indicator_of_notMem hy _, add_zero, ← Real.dist_eq]
      exact (hclose (lt_of_not_ge hy)).le
  change dist (∫ y, F y ∂(μ n)) (f h) < ε
  rw [Real.dist_eq]
  calc
    _ = |∫ y, F y - f h ∂(μ n)| := by
      rw [integral_sub hFi (integrable_const _)]
      simp
    _ ≤ ∫ y, |F y - f h| ∂(μ n) := abs_integral_le_integral_abs
    _ ≤ ∫ y, ε / 2 + I y ∂(μ n) :=
      integral_mono hdiff.abs ((integrable_const _).add hI) hbound
    _ = ε / 2 + (μ n).real s := by
      rw [integral_add (integrable_const _) hI]
      rw [show (∫ y, I y ∂(μ n)) = (μ n).real s from integral_indicator_one hs]
      simp
    _ < ε := by
      change dist ((μ n).real s) 0 < ε / 2 at hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hn
      linarith

private lemma row_mean_concentration {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) [IsProbabilityMeasure μ] {Y : Z → ℝ}
    (hY : Measurable Y) (hb : ∀ z, Y z ∈ Set.Icc 0 1)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi (fun _ : Fin n => μ)).real
      {z | t ≤ |(∑ i, Y (z i)) / n - ∫ u, Y u ∂μ|} ≤ 2 * Real.exp (-2 * n * t ^ 2) := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  let m := ∫ u, Y u ∂μ
  let W : Z → ℝ := fun u => Y u - m
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hW : Measurable W := hY.sub_const _
  have hindep : iIndepFun (fun (i : Fin n) z => W (z i)) ν :=
    iIndepFun_pi (fun _ => hW.aemeasurable)
  have hindep_neg : iIndepFun (fun (i : Fin n) z => -W (z i)) ν :=
    iIndepFun_pi (fun _ => hW.neg.aemeasurable)
  have hmgf (i : Fin n) : HasSubgaussianMGF (fun z => W (z i)) (1 / 4) ν := by
    have hm : (∫ z, Y (z i) ∂ν) = m := by
      have hp := measurePreserving_eval (fun _ : Fin n => μ) i
      change (∫ z, Y (z i) ∂ν) = ∫ u, Y u ∂μ
      rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hY.aestronglyMeasurable]
    have h := hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := fun z => Y (z i))
      (hY.comp (measurable_pi_apply i)).aemeasurable (ae_of_all _ fun z => hb (z i))
    rw [hm] at h
    convert h using 1
    norm_num
  have hmgf_neg (i : Fin n) : HasSubgaussianMGF (fun z => -W (z i)) (1 / 4) ν :=
    (hmgf i).neg
  let A : Set (Fin n → Z) := {z | (n : ℝ) * t ≤ ∑ i, W (z i)}
  let B : Set (Fin n → Z) := {z | (n : ℝ) * t ≤ ∑ i, -W (z i)}
  have h_exp :
      -((n : ℝ) * t) ^ 2 / (2 * ↑(∑ _ : Fin n, (1 / 4 : ℝ≥0))) = -2 * n * t ^ 2 := by
    norm_num [NNReal.coe_sum, nsmul_eq_mul]
    field_simp [hnR.ne']
    ring
  have hA : ν.real A ≤ Real.exp (-2 * n * t ^ 2) := by
    rw [← h_exp]
    exact HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep
      (fun i (_ : i ∈ univ) => hmgf i) (mul_nonneg hnR.le ht)
  have hB : ν.real B ≤ Real.exp (-2 * n * t ^ 2) := by
    rw [← h_exp]
    exact HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep_neg
      (fun i (_ : i ∈ univ) => hmgf_neg i) (mul_nonneg hnR.le ht)
  have hsub : {z | t ≤ |(∑ i, Y (z i)) / n - m|} ⊆ A ∪ B := by
    intro z hz
    change t ≤ |(∑ i, Y (z i)) / n - m| at hz
    have hsum : ∑ i, W (z i) = (∑ i, Y (z i)) - (n : ℝ) * m := by
      simp [W, sum_sub_distrib]
    by_contra h
    have hnotA : z ∉ A := fun ha => h (Or.inl ha)
    have hnotB : z ∉ B := fun hb => h (Or.inr hb)
    have hltA : (∑ i, W (z i)) < (n : ℝ) * t := lt_of_not_ge hnotA
    have hltB : (∑ i, -W (z i)) < (n : ℝ) * t := lt_of_not_ge hnotB
    rw [sum_neg_distrib, hsum] at hltB
    rw [hsum] at hltA
    apply (not_lt_of_ge hz)
    rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add, lt_div_iff₀ hnR, div_lt_iff₀ hnR]
    constructor <;> nlinarith
  calc
    _ ≤ ν.real (A ∪ B) := measureReal_mono hsub
    _ ≤ ν.real A + ν.real B := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * n * t ^ 2) := by linarith

end OMA.S_mo_245482

open OMA.S_mo_245482

theorem OMA.solution : type_of% @OMA.S_mo_245482.main := by
  intro H X _ _ _ _ _ _ P _ g _ K _ hK T hT hc
  refine ⟨?_, empirical_likelihood, constant_bool_kernel⟩
  intro f hf hb e he
  let U (n : ℕ) (u : H × (Fin n → X)) := f (T n u.2)
  let m (n : ℕ) := ∫ u, U n u ∂(P ⊗ₘ K n)
  have hU (n : ℕ) : Measurable (U n) :=
    hf.measurable.comp ((hT n).comp measurable_snd)
  have hUi (n : ℕ) : Integrable (U n) (P ⊗ₘ K n) :=
    Integrable.of_mem_Icc 0 1 (hU n).aemeasurable (ae_of_all _ fun u => hb (T n u.2))
  have hm : Tendsto m atTop (𝓝 (∫ h, f h ∂P)) := by
    have hm_eq (n : ℕ) : m n = ∫ h, ∫ y, f (T n y) ∂(K n h) ∂P :=
      Measure.integral_compProd (hUi n)
    simp only [show m = (fun n => ∫ h, ∫ y, f (T n y) ∂(K n h) ∂P) from funext hm_eq]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
    · intro n
      exact ((hf.measurable.comp (hT n)).stronglyMeasurable.integral_kernel).aestronglyMeasurable
    · intro n
      apply ae_of_all
      intro h
      have hi : Integrable (fun y => f (T n y)) (K n h) :=
        Integrable.of_mem_Icc 0 1 (hf.measurable.comp (hT n)).aemeasurable
          (ae_of_all _ fun y => hb (T n y))
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y => (hb (T n y)).1)]
      simpa using integral_mono hi (integrable_const (1 : ℝ)) (fun y => (hb (T n y)).2)
    · filter_upwards [hc] with h hh
      refine conditional_mean_tendsto (fun n => K n h) T hT h ?_ f hf hb
      simpa only [hK] using hh
  filter_upwards [eventually_gt_atTop (0 : ℕ), Metric.tendsto_nhds.mp hm (e / 2) (by positivity)]
    with n hn hnear
  rw [Real.dist_eq] at hnear
  have hsub :
      {z | e ≤ |fittedMean (T n) f z - ∫ h, f h ∂P|} ⊆
        {z | e / 2 ≤ |fittedMean (T n) f z - m n|} := by
    intro z hz
    change e ≤ |fittedMean (T n) f z - ∫ h, f h ∂P| at hz
    change e / 2 ≤ |fittedMean (T n) f z - m n|
    have htri := abs_sub_le (fittedMean (T n) f z) (m n) (∫ h, f h ∂P)
    linarith
  simp only [panel]
  exact (measureReal_mono hsub).trans
    (row_mean_concentration (P ⊗ₘ K n) (hU n) (fun u => hb (T n u.2)) hn (by positivity))
