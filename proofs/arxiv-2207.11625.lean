import OMAStatements.S_arxiv_2207_11625

open scoped ENNReal Topology
open Filter MeasureTheory Metric

/-- The same cost comparison applies to strict and non-strict diameter cutoffs. -/
private theorem boundedBy_rpow_le {X : Type*} [PseudoEMetricSpace X]
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) {δ : ℝ≥0∞}
    (hδ : 0 < δ) (hδ' : δ < 1)
    (p : Set X → Prop) [DecidablePred p] (hp : ∀ U, p U → ediam U ≤ δ) (A : Set X) :
    OuterMeasure.boundedBy (fun U => if p U then ediam U ^ t else ∞) A ≤
      δ ^ (t - s) * OuterMeasure.boundedBy (fun U => if p U then ediam U ^ s else ∞) A := by
  have hdiff : 0 < t - s := sub_pos.mpr hst
  have hfin := ENNReal.rpow_ne_top_of_nonneg hdiff.le (ne_top_of_lt hδ')
  have hpos := ENNReal.rpow_pos_of_nonneg hδ hdiff.le
  rw [← smul_eq_mul, ← smul_apply, OuterMeasure.smul_boundedBy hfin]
  refine OuterMeasure.le_boundedBy.mpr (fun U => (OuterMeasure.boundedBy_le U).trans ?_) A
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hU : p U
  · rw [if_pos hU, if_pos hU]
    calc
      ediam U ^ t = ediam U ^ (t - s) * ediam U ^ s := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ hdiff.le hs, sub_add_cancel]
      _ ≤ _ := mul_le_mul_left (ENNReal.rpow_le_rpow (hp U hU) hdiff.le) _
  · simp [hU, ENNReal.mul_top, hpos.ne']

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11625.main := by
  classical
  intro n A s t hs hst
  constructor
  · intro δ hδ hδ'
    exact boundedBy_rpow_le hs hst hδ hδ' (fun U => ediam U < δ)
      (fun _ hU => hU.le) A
  · intro hfin
    let pre (d : ℝ) (δ : ℝ≥0∞) :=
      OuterMeasure.mkMetric'.pre (fun U : Set (EuclideanSpace ℝ (Fin n)) => ediam U ^ d) δ
    have hlim (d : ℝ) : Tendsto (fun δ => pre d δ A) (𝓝[>] 0)
        (𝓝 (Measure.hausdorffMeasure d A)) := by
      simpa only [pre, Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric,
        OuterMeasure.mkMetric] using
        OuterMeasure.mkMetric'.tendsto_pre (fun U => ediam U ^ d) A
    have hbound : Tendsto (fun δ : ℝ≥0∞ => δ ^ (t - s) * Measure.hausdorffMeasure s A)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_comm] using
        (ENNReal.tendsto_const_mul_rpow_nhds_zero_of_pos hfin (sub_pos.mpr hst)).mono_left
          nhdsWithin_le_nhds
    apply le_antisymm (le_of_tendsto_of_tendsto (hlim t) hbound ?_) bot_le
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ≥0∞) < 1)] with δ hδ
    have hpre_eq (d : ℝ) : pre d δ =
        OuterMeasure.boundedBy (fun U => if ediam U ≤ δ then ediam U ^ d else ∞) := by
      unfold pre OuterMeasure.mkMetric'.pre
      congr 1
      funext U
      simp only [MeasureTheory.extend, iInf_eq_if]
    have hcomp : pre t δ A ≤ δ ^ (t - s) * pre s δ A := by
      simpa only [hpre_eq] using
        boundedBy_rpow_le hs hst hδ.1 hδ.2 (fun U => ediam U ≤ δ) (fun _ hU => hU) A
    have hpre : pre s δ A ≤ Measure.hausdorffMeasure s A := by
      rw [Measure.hausdorffMeasure, ← OuterMeasure.coe_mkMetric]
      exact OuterMeasure.le_mkMetric _ (pre s δ) δ hδ.1
        (fun _ hU => OuterMeasure.mkMetric'.pre_le hU) A
    exact hcomp.trans (mul_le_mul_right hpre _)
