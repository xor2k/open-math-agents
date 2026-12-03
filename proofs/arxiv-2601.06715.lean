import OMAStatements.S_arxiv_2601_06715
import Mathlib

open OMA.S_arxiv_2601_06715
open MeasureTheory ProbabilityTheory

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2601_06715.main := by
  classical
  intro d n hn t ht μ hμ x
  let c := gaussianNormalizer d t
  let f (y : EuclideanSpace ℝ (Fin d)) := gaussianKernel d t (y - x)
  let p := ∫ y, f y ∂μ
  let P := Measure.pi (fun _ : Fin n => μ)
  let coord (i : Fin n) (ω : Fin n → EuclideanSpace ℝ (Fin d)) := ω i
  let X (i : Fin n) (ω : Fin n → EuclideanSpace ℝ (Fin d)) := f (coord i ω)
  let S (ω : Fin n → EuclideanSpace ℝ (Fin d)) := ∑ i, X i ω
  let A (ω : Fin n → EuclideanSpace ℝ (Fin d)) := (n : ℝ)⁻¹ * S ω
  change (∫ ω, (A ω - p) ^ 2 ∂P) ≤ p / ((n : ℝ) * c)

  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
  have hc : 0 < c := by
    change 0 < (2 * Real.pi * t) ^ ((d : ℝ) / 2)
    exact Real.rpow_pos_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) ht) _
  have hf : Measurable f := by
    apply Continuous.measurable
    change Continuous (fun y : EuclideanSpace ℝ (Fin d) =>
      Real.exp (-‖y - x‖ ^ 2 / (2 * t)) / c)
    have harg : Continuous (fun y : EuclideanSpace ℝ (Fin d) =>
        -‖y - x‖ ^ 2 / (2 * t)) :=
      ((continuous_id.sub continuous_const).norm.pow 2).neg.div_const (2 * t)
    exact (Real.continuous_exp.comp harg).div_const c
  have hf0 (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ f y := by
    change 0 ≤ Real.exp (-‖y - x‖ ^ 2 / (2 * t)) / c
    exact div_nonneg (Real.exp_pos _).le hc.le
  have hf_le (y : EuclideanSpace ℝ (Fin d)) : f y ≤ c⁻¹ := by
    change Real.exp (-‖y - x‖ ^ 2 / (2 * t)) / c ≤ c⁻¹
    rw [← one_div c]
    refine div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr ?_) hc.le
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (mul_nonneg zero_le_two ht.le)
  have hfLp : MemLp f 2 μ := by
    refine MemLp.of_bound hf.aestronglyMeasurable c⁻¹ (Filter.Eventually.of_forall ?_)
    intro y
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 y)]
    exact hf_le y
  have hfi : Integrable f μ := hfLp.integrable one_le_two
  have hfvar : variance f μ ≤ c⁻¹ * p := by
    calc
      variance f μ ≤ ∫ y, f y ^ 2 ∂μ := by
        simpa only [Pi.pow_apply] using
          (variance_le_expectation_sq (μ := μ) hf.aestronglyMeasurable)
      _ ≤ ∫ y, c⁻¹ * f y ∂μ := by
        refine integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun y => sq_nonneg (f y))
          (hfi.const_mul c⁻¹) (Filter.Eventually.of_forall ?_)
        intro y
        change f y ^ 2 ≤ c⁻¹ * f y
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (hf_le y) (hf0 y)
      _ = c⁻¹ * p := integral_const_mul _ _

  have heval (i : Fin n) : MeasurePreserving (coord i) P μ :=
    measurePreserving_eval (fun _ : Fin n => μ) i
  have hXm (i : Fin n) : Measurable (X i) := hf.comp (heval i).measurable
  have hXmean (i : Fin n) : (∫ ω, X i ω ∂P) = p := by
    have h := integral_map_of_stronglyMeasurable (μ := P)
      (heval i).measurable hf.stronglyMeasurable
    rw [(heval i).map_eq] at h
    exact h.symm
  have hSmean : (∫ ω, S ω ∂P) = (n : ℝ) * p := by
    have hXi (i : Fin n) : Integrable (X i) P :=
      (heval i).integrable_comp_of_integrable hfi
    calc
      (∫ ω, S ω ∂P) = ∑ i : Fin n, (∫ ω, X i ω ∂P) := by
        change (∫ ω, ∑ i, X i ω ∂P) = _
        first
        | exact integral_finsetSum Finset.univ (fun i _ => hXi i)
        | exact integral_finset_sum Finset.univ (fun i _ => hXi i)
      _ = (n : ℝ) * p := by
        simp only [hXmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hAmean : (∫ ω, A ω ∂P) = p := by
    change (∫ ω, (n : ℝ)⁻¹ * S ω ∂P) = p
    rw [integral_const_mul, hSmean, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  have hAm : Measurable A := by
    have hSm : Measurable S := by
      change Measurable (fun ω => ∑ i, X i ω)
      exact Finset.measurable_sum Finset.univ (fun i _ => hXm i)
    exact measurable_const.mul hSm

  have hSvar : variance S P = (n : ℝ) * variance f μ := by
    have hSfun : S = ∑ i, X i := by
      funext ω
      simp only [S, Finset.sum_apply]
    have hsum : variance (∑ i, X i) P = ∑ _i : Fin n, variance f μ := by
      first
      | exact variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => f) (fun _ => hfLp)
      | have hXLp (i : Fin n) : MemLp (X i) 2 P := hfLp.comp_measurePreserving (heval i)
        have hind : iIndepFun X P := by
          first
          | exact iIndepFun_pi (μ := fun _ : Fin n => μ) (X := fun _ => f)
              (fun _ => hf.aemeasurable)
          | refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr ?_
            intro s sets hsets
            have hrect : (⋂ i ∈ s, X i ⁻¹' sets i) =
                (↑s : Set (Fin n)).pi (fun i => f ⁻¹' sets i) := by
              ext ω
              simp only [Set.mem_iInter, Set.mem_pi, Finset.mem_coe, Set.mem_preimage, X, coord]
            rw [hrect]
            calc
              P ((↑s : Set (Fin n)).pi (fun i => f ⁻¹' sets i)) =
                  ∏ i ∈ s, μ (f ⁻¹' sets i) :=
                Measure.pi_pi_finset (fun _ : Fin n => μ) _ s
              _ = ∏ i ∈ s, P (X i ⁻¹' sets i) := by
                refine Finset.prod_congr rfl ?_
                intro i hi
                have hm := Measure.map_apply (μ := P) (heval i).measurable (hf (hsets i hi))
                rw [(heval i).map_eq] at hm
                exact hm
        have hXvar (i : Fin n) : variance (X i) P = variance f μ :=
          (heval i).variance_fun_comp hf.aemeasurable
        rw [IndepFun.variance_sum (s := Finset.univ) (X := X) (fun i _ => hXLp i) (by
          intro i hi j hj hij
          exact hind.indepFun hij)]
        simp only [hXvar]
    rw [hSfun, hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

  calc
    (∫ ω, (A ω - p) ^ 2 ∂P) = variance A P := by
      rw [variance_eq_integral (μ := P) hAm.aemeasurable, hAmean]
    _ = ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * variance f μ) := by
      change variance (fun ω => (n : ℝ)⁻¹ * S ω) P = _
      rw [variance_const_mul, hSvar]
    _ = (n : ℝ)⁻¹ * variance f μ := by
      field_simp [hn0] <;> ring
    _ ≤ (n : ℝ)⁻¹ * (c⁻¹ * p) :=
      mul_le_mul_of_nonneg_left hfvar (inv_pos.mpr hnR).le
    _ = p / ((n : ℝ) * c) := by
      field_simp [hn0, hc.ne'] <;> ring
