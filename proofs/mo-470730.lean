import OMAStatements.S_mo_470730
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Hitting times under a Brownian drift shift

Scalar comparison bounds the one-sided hitting event by the effect of replacing the
driver by its downward linear shift. The shift leaves the Brownian bridge unchanged
and translates the independent terminal Gaussian. The two terminal densities cross
at their midpoint, and the integral of their positive difference gives the bound.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace OMA.Mo470730

open OMA.S_mo_470730

private lemma gaussian_measureReal (m : ℝ) (s : Set ℝ) :
    (gaussianReal m 1).real s = ∫ z in s, gaussianPDFReal m 1 z := by
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
  exact integral_nonneg (gaussianPDFReal_nonneg _ _)

private lemma gap_le (u : ℝ) (hu : 0 ≤ u) :
    normalShiftGap u ≤ u / Real.sqrt (2 * Real.pi) := by
  have hpdf (z : ℝ) : gaussianPDFReal 0 1 z ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_le_iff_le_one_right
      (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)))]
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z)) (by norm_num))
  unfold normalShiftGap
  calc
    (∫ z in Ico (-u / 2) (u / 2), gaussianPDFReal 0 1 z)
        ≤ ∫ _ in Ico (-u / 2) (u / 2), (Real.sqrt (2 * Real.pi))⁻¹ := by
      refine integral_mono (integrable_gaussianPDFReal _ _).restrict ?_ hpdf
      exact integrable_const _
    _ = _ := by
      rw [setIntegral_const, measureReal_def, Real.volume_Ico]
      simp [ENNReal.toReal_ofReal (show 0 ≤ u / 2 - -u / 2 by linarith), smul_eq_mul]
      ring

/-- The positive part of the density difference is supported to the left of the midpoint. -/
private lemma gaussian_shift_bound (u : ℝ) (hu : 0 ≤ u) (s : Set ℝ)
    (hs : MeasurableSet s) :
    (gaussianReal (-u) 1).real s - (gaussianReal 0 1).real s ≤ normalShiftGap u := by
  let k := -u / 2
  let f : ℝ → ℝ := fun z ↦ gaussianPDFReal (-u) 1 z - gaussianPDFReal 0 1 z
  have hf : Integrable f volume :=
    (integrable_gaussianPDFReal _ _).sub (integrable_gaussianPDFReal _ _)
  have cutoff (z : ℝ) :
      (z < k → 0 ≤ f z) ∧ (k ≤ z → f z ≤ 0) := by
    simp only [f, sub_nonneg, sub_nonpos, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    have hC : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    constructor <;> intro hz <;> apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    · have h := mul_nonpos_of_nonneg_of_nonpos hu (show 2 * z + u ≤ 0 by dsimp [k] at hz; linarith)
      nlinarith
    · have h := mul_nonneg hu (show 0 ≤ 2 * z + u by dsimp [k] at hz; linarith)
      nlinarith
  have hint (A : Set ℝ) : (gaussianReal (-u) 1).real A - (gaussianReal 0 1).real A =
      ∫ z in A, f z := by
    rw [gaussian_measureReal, gaussian_measureReal,
      ← integral_sub (integrable_gaussianPDFReal _ _).restrict
        (integrable_gaussianPDFReal _ _).restrict]
  have hopt : (∫ z in s, f z) ≤ ∫ z in Iio k, f z := by
    rw [← integral_indicator hs, ← integral_indicator measurableSet_Iio]
    apply integral_mono (hf.indicator hs) (hf.indicator measurableSet_Iio)
    intro z
    by_cases hz : z < k
    · rw [indicator_of_mem (show z ∈ Iio k from hz)]
      by_cases hzs : z ∈ s
      · rw [indicator_of_mem hzs]
      · rw [indicator_of_notMem hzs]
        exact (cutoff z).1 hz
    · rw [indicator_of_notMem (show z ∉ Iio k from hz)]
      by_cases hzs : z ∈ s
      · rw [indicator_of_mem hzs]
        exact (cutoff z).2 (le_of_not_gt hz)
      · rw [indicator_of_notMem hzs]
  have hshift : (gaussianReal (-u) 1).real (Iio k) = (gaussianReal 0 1).real (Iio (u / 2)) := by
    rw [show gaussianReal (-u) 1 = (gaussianReal 0 1).map (fun z ↦ z - u) by
        simp [gaussianReal_map_sub_const], measureReal_def, Measure.map_apply (by fun_prop)
        measurableSet_Iio, measureReal_def]
    congr 2
    ext z
    simp only [mem_preimage, mem_Iio]
    dsimp [k]
    constructor <;> intro h <;> linarith
  rw [hint]
  refine hopt.trans_eq ?_
  have hk : k ≤ u / 2 := by dsimp [k]; linarith
  rw [← hint, hshift, ← measureReal_sdiff (Iio_subset_Iio hk) measurableSet_Iio,
    Iio_sdiff_Iio, gaussian_measureReal]
  rfl

private lemma prod_real {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]
    (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (s : Set (E × ℝ)) (hs : MeasurableSet s) :
    (ν.prod ρ).real s = ∫ e, ρ.real (Prod.mk e ⁻¹' s) ∂ν := by
  rw [measureReal_def, Measure.prod_apply hs, ← integral_toReal
    (measurable_measure_prodMk_left hs).aemeasurable
    (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  rfl

private lemma gaussian_prod_shift_bound {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] (u : ℝ) (hu : 0 ≤ u)
    (s : Set (E × ℝ)) (hs : MeasurableSet s) :
    (ν.prod (gaussianReal (-u) 1)).real s - (ν.prod (gaussianReal 0 1)).real s ≤
      normalShiftGap u := by
  have hint (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      Integrable (fun e ↦ ρ.real (Prod.mk e ⁻¹' s)) ν := by
    refine Integrable.of_bound
      (measurable_measure_prodMk_left hs).ennreal_toReal.aestronglyMeasurable 1
      (ae_of_all _ fun e ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  rw [prod_real ν _ s hs, prod_real ν _ s hs, ← integral_sub (hint _) (hint _)]
  calc
    _ ≤ ∫ _ : E, normalShiftGap u ∂ν := by
      apply integral_mono ((hint _).sub (hint _)) (integrable_const _)
      intro e
      exact gaussian_shift_bound u hu _ (measurable_prodMk_left hs)
    _ = _ := by simp

private lemma drift_continuous {d : ℝ → ℝ → ℝ} (hd : Continuous fun p : ℝ × ℝ ↦ d p.1 p.2)
    {x : ℝ → ℝ} (hx : Continuous x) : Continuous fun s ↦ d s (x s) :=
  hd.comp (continuous_id.prodMk hx)

/-- The noise cancels in the difference equation, so a scalar exponential barrier applies. -/
private lemma compare_solutions {T L : ℝ} {a b : ℝ → ℝ → ℝ} {x y w : ℝ → ℝ} {x₀ : ℝ}
    (ha : Continuous fun p : ℝ × ℝ ↦ a p.1 p.2)
    (hb : Continuous fun p : ℝ × ℝ ↦ b p.1 p.2)
    (hx : Continuous x) (hy : Continuous y)
    (hLip : ∀ s ∈ Icc 0 T, ∀ u v, |b s v - b s u| ≤ L * |v - u|)
    (hab : ∀ s ∈ Icc 0 T, ∀ z, a s z ≤ b s z)
    (hex : ∀ s ∈ Icc 0 T, x s = x₀ + w s + ∫ z in 0..s, a z (x z))
    (hey : ∀ s ∈ Icc 0 T, y s = x₀ + w s + ∫ z in 0..s, b z (y z)) :
    ∀ s ∈ Icc 0 T, x s ≤ y s := by
  let f : ℝ → ℝ := fun z ↦ a z (x z) - b z (y z)
  let F : ℝ → ℝ := fun s ↦ ∫ z in 0..s, f z
  have hf : Continuous f := (drift_continuous ha hx).sub (drift_continuous hb hy)
  have hF (s : ℝ) : HasDerivAt F (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hdiff (s : ℝ) (hs : s ∈ Icc 0 T) : x s - y s = F s := by
    dsimp [F, f]
    rw [intervalIntegral.integral_sub ((drift_continuous ha hx).intervalIntegrable _ _)
      ((drift_continuous hb hy).intervalIntegrable _ _)]
    linarith [hex s hs, hey s hs]
  have hbar (δ : ℝ) (hδ : 0 < δ) : ∀ s ∈ Icc 0 T, F s ≤ δ * Real.exp ((L + 1) * s) := by
    refine fun s hs ↦ image_le_of_deriv_right_lt_deriv_boundary
      (fun z _ ↦ (hF z).continuousAt.continuousWithinAt)
      (fun z _ ↦ (hF z).hasDerivWithinAt)
      (B := fun z ↦ δ * Real.exp ((L + 1) * z))
      (show F 0 ≤ δ * Real.exp ((L + 1) * 0) by simpa [F] using hδ.le)
      (B' := fun z ↦ δ * (Real.exp ((L + 1) * z) * (L + 1))) ?_ ?_ hs
    · intro z
      simpa using (((hasDerivAt_id z).const_mul (L + 1)).exp.const_mul δ)
    · intro z hz hcross
      have hz' : z ∈ Icc 0 T := ⟨hz.1, hz.2.le⟩
      have hxzy : 0 ≤ x z - y z := by rw [hdiff z hz', hcross]; positivity
      have hf_le : f z ≤ L * (x z - y z) := by
        have h := (abs_le.mp (hLip z hz' (y z) (x z))).2
        rw [abs_of_nonneg hxzy] at h
        exact (sub_le_sub_right (hab z hz' (x z)) _).trans h
      rw [hdiff z hz', hcross] at hf_le
      have hpos : 0 < δ * Real.exp ((L + 1) * z) := by positivity
      linarith
  intro s hs
  rw [← sub_nonpos, hdiff s hs]
  by_contra! hpos
  specialize hbar (F s / (2 * Real.exp ((L + 1) * s))) (by positivity) s hs
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (Real.exp_pos _).ne'] at hbar
  linarith

private abbrev Path (T : ℝ) := C(Icc (0 : ℝ) T, ℝ)

private noncomputable def extendPath {T : ℝ} (hT : 0 ≤ T) (x : Path T) (s : ℝ) : ℝ :=
  x (projIcc 0 T hT s)

private lemma continuous_extendPath {T : ℝ} (hT : 0 ≤ T) (x : Path T) :
    Continuous (extendPath hT x) := x.continuous.comp continuous_projIcc

private lemma extendPath_apply {T : ℝ} (hT : 0 ≤ T) (x : Path T) {s : ℝ} (hs : s ∈ Icc 0 T) :
    extendPath hT x s = x ⟨s, hs⟩ := by
  simp [extendPath, projIcc_of_mem hT hs]

private noncomputable def expWeight (T k : ℝ) : Path T :=
  ⟨fun s ↦ Real.exp (k * s), by fun_prop⟩

private noncomputable def primitive {T : ℝ} (hT : 0 ≤ T) (d : ℝ → ℝ → ℝ)
    (hd : Continuous fun p : ℝ × ℝ ↦ d p.1 p.2) (x : Path T) : Path T :=
  ⟨fun s ↦ ∫ z in 0..(s : ℝ), d z (extendPath hT x z),
    (intervalIntegral.continuous_primitive
      (fun a b ↦ (drift_continuous hd (continuous_extendPath hT x)).intervalIntegrable a b) 0).comp
      continuous_subtype_val⟩

private noncomputable def picard {T : ℝ} (hT : 0 ≤ T) (d : ℝ → ℝ → ℝ)
    (hd : Continuous fun p : ℝ × ℝ ↦ d p.1 p.2) (k x₀ : ℝ) (w x : Path T) : Path T :=
  expWeight T (-k) * (ContinuousMap.const _ x₀ + w + primitive hT d hd (expWeight T k * x))

private lemma integral_exp_linear {k s : ℝ} (hk : k ≠ 0) :
    (∫ z in 0..s, Real.exp (k * z)) = (Real.exp (k * s) - 1) / k := by
  have h (z : ℝ) : HasDerivAt (fun r ↦ Real.exp (k * r) / k) (Real.exp (k * z)) z := by
    have H := ((hasDerivAt_id z).const_mul k).exp.div_const k
    simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ hk] using H
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ h z) ((by fun_prop :
    Continuous (fun z : ℝ ↦ Real.exp (k * z))).intervalIntegrable 0 s)]
  simp [sub_div]

/-- Exponential weighting makes the Picard operator contract on the full time interval. -/
private lemma contracting_picard {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) {d : ℝ → ℝ → ℝ}
    (hd : Continuous fun p : ℝ × ℝ ↦ d p.1 p.2)
    (hLip : ∀ s ∈ Icc 0 T, ∀ x y, |d s y - d s x| ≤ L * |y - x|)
    (x₀ : ℝ) (w : Path T) : ContractingWith (1 / 2) (picard hT d hd (2 * (L + 1)) x₀ w) := by
  let k := 2 * (L + 1)
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  apply (ContinuousMap.dist_le (by positivity)).2
  intro s
  let x' := extendPath hT (expWeight T k * x)
  let y' := extendPath hT (expWeight T k * y)
  let g : ℝ → ℝ := fun z ↦ d z (x' z) - d z (y' z)
  have hdX : Continuous fun z ↦ d z (x' z) := drift_continuous hd (continuous_extendPath ..)
  have hdY : Continuous fun z ↦ d z (y' z) := drift_continuous hd (continuous_extendPath ..)
  have hg : Continuous g := hdX.sub hdY
  have hpoint (z : ℝ) (hz : z ∈ Icc 0 (s : ℝ)) :
      |g z| ≤ (L * dist x y) * Real.exp (k * z) := by
    have hz' : z ∈ Icc 0 T := ⟨hz.1, hz.2.trans s.2.2⟩
    calc
      |g z| ≤ L * |x' z - y' z| := hLip z hz' _ _
      _ = L * (Real.exp (k * z) * |x ⟨z, hz'⟩ - y ⟨z, hz'⟩|) := by
        dsimp only [x', y']
        rw [extendPath_apply hT _ hz', extendPath_apply hT _ hz']
        simp only [ContinuousMap.mul_apply, expWeight, ContinuousMap.coe_mk,
          ← mul_sub, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
      _ ≤ (L * dist x y) * Real.exp (k * z) := by
        rw [mul_comm (Real.exp (k * z)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (ContinuousMap.dist_apply_le_dist (f := x) (g := y) ⟨z, hz'⟩) hL)
          (Real.exp_pos _).le
  have hcalc : dist (picard hT d hd k x₀ w x s) (picard hT d hd k x₀ w y s) =
      Real.exp (-(k * s)) * |∫ z in 0..(s : ℝ), g z| := by
    simp only [Real.dist_eq, picard, primitive, ContinuousMap.mul_apply, ContinuousMap.coe_mk,
      ContinuousMap.add_apply, expWeight, neg_mul, ← mul_sub, add_sub_add_left_eq_sub, abs_mul,
      abs_of_nonneg (Real.exp_pos _).le]
    rw [intervalIntegral.integral_sub (hdX.intervalIntegrable _ _) (hdY.intervalIntegrable _ _)]
    rfl
  change dist (picard hT d hd k x₀ w x s) (picard hT d hd k x₀ w y s) ≤ _
  rw [hcalc]
  calc
    _ ≤ Real.exp (-(k * s)) * ∫ z in 0..(s : ℝ), |g z| := by
      gcongr
      simpa only [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm (f := g) s.2.1)
    _ ≤ Real.exp (-(k * s)) * ∫ z in 0..(s : ℝ), (L * dist x y) * Real.exp (k * z) := by
      gcongr
      exact intervalIntegral.integral_mono_on s.2.1 (hg.abs.intervalIntegrable _ _)
        ((by fun_prop : Continuous (fun z : ℝ ↦ (L * dist x y) * Real.exp (k * z))).intervalIntegrable _ _)
        hpoint
    _ ≤ (L / k) * dist x y := by
      rw [intervalIntegral.integral_const_mul, integral_exp_linear hk.ne', Real.exp_neg]
      calc
        _ ≤ (Real.exp (k * s))⁻¹ * ((L * dist x y) * (Real.exp (k * s) / k)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hk.le)
              (mul_nonneg hL dist_nonneg)) (by positivity)
        _ = _ := by field_simp
    _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist x y := by
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      push_cast
      rw [div_le_iff₀ hk]
      dsimp [k]
      linarith

private lemma expWeight_cancel {T k : ℝ} (x : Path T) :
    expWeight T k * (expWeight T (-k) * x) = x := by
  ext s
  simp only [ContinuousMap.mul_apply, expWeight, ContinuousMap.coe_mk, ← mul_assoc,
    ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]

private lemma solution_map {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) {d : ℝ → ℝ → ℝ}
    (hd : Continuous fun p : ℝ × ℝ ↦ d p.1 p.2)
    (hLip : ∀ s ∈ Icc 0 T, ∀ x y, |d s y - d s x| ≤ L * |y - x|)
    (x₀ : ℝ) :
    ∃ S : Path T → Path T, Continuous S ∧
      (∀ w, S w = ContinuousMap.const _ x₀ + w + primitive hT d hd (S w)) ∧
      ∀ w x, x = ContinuousMap.const _ x₀ + w + primitive hT d hd x → S w = x := by
  let k := 2 * (L + 1)
  let P := picard hT d hd k x₀
  let hc (w : Path T) : ContractingWith (1 / 2) (P w) := contracting_picard hT hL hd hLip x₀ w
  let q (w : Path T) := (hc w).fixedPoint (P w)
  let S (w : Path T) := expWeight T k * q w
  have hw (w : Path T) : P w (q w) = q w := (hc w).fixedPoint_isFixedPt.eq
  have hq : LipschitzWith (2 * ‖expWeight T (-k)‖₊) q := by
    apply LipschitzWith.of_dist_le_mul
    intro w w'
    have hb (z : Path T) : dist (P w z) (P w' z) ≤ ‖expWeight T (-k)‖ * dist w w' := by
      rw [dist_eq_norm, dist_eq_norm]
      dsimp only [P, picard]
      rw [← mul_sub, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub]
      exact norm_mul_le _ _
    have H := (hc w).fixedPoint_lipschitz_in_map (hc w') hb
    convert H using 1
    push_cast
    ring
  refine ⟨S, continuous_const.mul hq.continuous, ?_, ?_⟩
  · intro w
    have H := congrArg (fun y : Path T ↦ expWeight T k * y) (hw w)
    simpa only [P, picard, expWeight_cancel, S] using H.symm
  · intro w x hx
    have he : expWeight T k * (expWeight T (-k) * x) = x := expWeight_cancel x
    have hfix : Function.IsFixedPt (P w) (expWeight T (-k) * x) := by
      change expWeight T (-k) * (ContinuousMap.const _ x₀ + w +
        primitive hT d hd (expWeight T k * (expWeight T (-k) * x))) = _
      rw [he, ← hx]
    change expWeight T k * (hc w).fixedPoint (P w) = x
    rw [← (hc w).fixedPoint_unique hfix, he]

local instance (T : ℝ) : MeasurableSpace (Path T) := borel (Path T)
local instance (T : ℝ) : BorelSpace (Path T) := ⟨rfl⟩

private lemma path_eval_embedding {T : ℝ} {D : Set (Icc (0 : ℝ) T)} [Countable D]
    (hD : Dense D) : MeasurableEmbedding (fun (f : Path T) (s : D) ↦ f s.val) := by
  have he : Continuous (fun (f : Path T) (s : D) ↦ f s.val) :=
    continuous_pi fun s ↦ continuous_eval_const s.val
  apply he.measurableEmbedding
  intro x y heq
  have h : EqOn x y D := fun s hs ↦ congrFun heq ⟨s, hs⟩
  ext s
  exact h.closure x.continuous y.continuous (hD s)

private def hittingPaths (T : ℝ) : Set (Path T) := {x | ∃ s, x s ≤ 0}

private lemma measurableSet_hittingPaths (T : ℝ) : MeasurableSet (hittingPaths T) := by
  have h : (hittingPaths T)ᶜ = {x : Path T | MapsTo x univ (Ioi 0)} := by
    ext x
    simp [hittingPaths, MapsTo, not_le]
  have hc : MeasurableSet (hittingPaths T)ᶜ := by
    rw [h]
    exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ isOpen_Ioi).measurableSet
  simpa only [compl_compl] using hc.compl


private lemma measurable_path {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} {B : Ω → Path T}
    (hB : ∀ s, Measurable fun ω ↦ B ω s) : Measurable B := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) T)
  let : Countable D := hDc.to_subtype
  exact (path_eval_embedding hD).measurable_comp_iff.mp (measurable_pi_lambda _ fun s ↦ hB s.val)

private def timePath (T : ℝ) : Path T := ⟨Subtype.val, continuous_subtype_val⟩

/-- The Brownian bridge is independent of the endpoint by joint Gaussianity and zero covariance. -/
private lemma bridge_coordinates_indep {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ) (t : ℝ≥0) (ht : 0 < (t : ℝ))
    (times : ι → Icc (0 : ℝ) (t : ℝ)) :
    IndepFun (fun ω i ↦ W (times i).val.toNNReal ω - ((times i : ℝ) / (t : ℝ)) * W t ω)
      (W t) μ := by
  classical
  let F (i : ι) (ω : Ω) := W (times i).val.toNNReal ω - ((times i : ℝ) / (t : ℝ)) * W t ω
  let G (_ : Unit) := W t
  have hP : IsGaussianProcess (Sum.elim F G) μ := by
    apply hW.isGaussianProcess.of_isGaussianProcess
    rintro (i | j)
    · let r := (times i).val.toNNReal
      let c := (times i : ℝ) / (t : ℝ)
      exact ⟨{r, t},
        { toFun x := x ⟨r, by simp⟩ - c * x ⟨t, by simp⟩
          map_add' x y := by simp; ring
          map_smul' k x := by simp; ring }, fun _ ↦ rfl⟩
    · exact ⟨{t},
        { toFun x := x ⟨t, by simp⟩
          map_add' x y := by simp
          map_smul' k x := by simp }, fun _ ↦ rfl⟩
  have hI : IndepFun (fun ω i ↦ F i ω) (fun ω j ↦ G j ω) μ := by
    apply hP.indepFun_of_covariance_eq_zero
      (fun i ↦ (hP.hasGaussianLaw_eval (Sum.inl i)).aemeasurable)
      (fun j ↦ (hP.hasGaussianLaw_eval (Sum.inr j)).aemeasurable)
    intro i j
    have : IsProbabilityMeasure μ := hP.isProbabilityMeasure
    have hti : (((times i).val.toNNReal : ℝ≥0) : ℝ) = (times i : ℝ) :=
      Real.coe_toNNReal _ (times i).2.1
    have hle : (times i).val.toNNReal ≤ t := by
      apply NNReal.coe_le_coe.mp
      rw [hti]
      exact (times i).2.2
    dsimp only [F, G]
    rw [covariance_fun_sub_left, covariance_const_mul_left, hW.covariance_fun_eval,
      hW.covariance_eval, min_eq_left hle, min_self, hti]
    · rw [div_mul_cancel₀ _ ht.ne', sub_self]
    all_goals
      first
      | exact (hW.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
      | exact (hW.isGaussianProcess.hasGaussianLaw_eval _).memLp_two.const_mul _
  exact hI.comp measurable_id (measurable_pi_apply ())

/-- A linear shift of the driver translates only the independent normal endpoint. -/
private lemma brownian_shift_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ) (t : ℝ≥0) (ht : t ≠ 0)
    {B : Ω → Path (t : ℝ)} (hB : ∀ ω s, B ω s = W s.val.toNNReal ω) (mB : Measurable B)
    (ε : ℝ) (hε : 0 ≤ ε) (A : Set (Path (t : ℝ))) (hA : MeasurableSet A) :
    μ.real ((fun ω ↦ B ω - ε • timePath (t : ℝ)) ⁻¹' A) - μ.real (B ⁻¹' A) ≤
      normalShiftGap (ε * Real.sqrt (t : ℝ)) := by
  have : IsProbabilityMeasure μ := hW.isGaussianProcess.isProbabilityMeasure
  have ht' : 0 < (t : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero ht)
  let σ := Real.sqrt (t : ℝ)
  have hσ : 0 < σ := Real.sqrt_pos.mpr ht'
  have hσ2 : σ ^ 2 = (t : ℝ) := Real.sq_sqrt ht'.le
  let u := ε * σ
  let ℓ := σ⁻¹ • timePath (t : ℝ)
  have hℓ (s : Icc (0 : ℝ) (t : ℝ)) : ℓ s = (s : ℝ) / σ := by
    simp [ℓ, timePath, smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hshift : u • ℓ = ε • timePath (t : ℝ) := by
    dsimp only [u, ℓ]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hσ.ne', mul_one]
  let Z (ω : Ω) := W t ω / σ
  let bridge (ω : Ω) := B ω - Z ω • ℓ
  have hZ : HasLaw Z (gaussianReal 0 1) μ := by
    have hvar : NNReal.mk (σ ^ 2) (sq_nonneg σ) = t := NNReal.eq hσ2
    have H := gaussianReal_div_const (hW.hasLaw_eval t) σ
    rw [hvar, div_self ht, zero_div] at H
    exact H
  have hZw : HasLaw (fun ω ↦ Z ω - u) (gaussianReal (-u) 1) μ := by
    simpa using gaussianReal_sub_const hZ u
  have hBr (ω : Ω) (s : Icc (0 : ℝ) (t : ℝ)) :
      bridge ω s = W s.val.toNNReal ω - ((s : ℝ) / (t : ℝ)) * W t ω := by
    simp only [bridge, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul, hB, hℓ, Z]
    congr 1
    calc
      W t ω / σ * ((s : ℝ) / σ) = (s : ℝ) / σ ^ 2 * W t ω := by
        field_simp
      _ = _ := by rw [hσ2]
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (Icc (0 : ℝ) (t : ℝ))
  let : Countable D := hDc.to_subtype
  have hEmb := path_eval_embedding hD
  have hI : IndepFun bridge (W t) μ := by
    change Indep (MeasurableSpace.comap bridge _) (MeasurableSpace.comap (W t) _) μ
    rw [← hEmb.comap_eq, MeasurableSpace.comap_comp]
    change IndepFun (fun ω (s : D) ↦ bridge ω s.val) (W t) μ
    simp_rw [hBr]
    exact bridge_coordinates_indep hW t ht' (fun s : D ↦ s.val)
  have hIZ : IndepFun bridge Z μ := hI.comp measurable_id (measurable_id.div_const σ)
  have hIZw : IndepFun bridge (fun ω ↦ Z ω - u) μ :=
    hIZ.comp measurable_id (measurable_id.sub_const u)
  have mZ : AEMeasurable Z μ := hZ.aemeasurable
  have mZw : AEMeasurable (fun ω ↦ Z ω - u) μ := hZw.aemeasurable
  have mBr : AEMeasurable bridge μ := mB.aemeasurable.sub (mZ.smul aemeasurable_const)
  let ν := μ.map bridge
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map mBr
  have hj : μ.map (fun ω ↦ (bridge ω, Z ω)) = ν.prod (gaussianReal 0 1) := by
    rw [hIZ.map_prod_eq_prod_map_map mBr mZ, hZ.map_eq]
  have hjw : μ.map (fun ω ↦ (bridge ω, Z ω - u)) = ν.prod (gaussianReal (-u) 1) := by
    rw [hIZw.map_prod_eq_prod_map_map mBr mZw, hZw.map_eq]
  let reconstruct (p : Path (t : ℝ) × ℝ) := p.1 + p.2 • ℓ
  have hrec : Continuous reconstruct := by fun_prop
  let C := reconstruct ⁻¹' A
  have hC : MeasurableSet C := hrec.measurable hA
  have hC₀ : (fun ω ↦ (bridge ω, Z ω)) ⁻¹' C = B ⁻¹' A := by
    ext ω
    change reconstruct (bridge ω, Z ω) ∈ A ↔ B ω ∈ A
    simp [reconstruct, bridge]
  have hC₁ : (fun ω ↦ (bridge ω, Z ω - u)) ⁻¹' C =
      (fun ω ↦ B ω - ε • timePath (t : ℝ)) ⁻¹' A := by
    ext ω
    change reconstruct (bridge ω, Z ω - u) ∈ A ↔ B ω - ε • timePath (t : ℝ) ∈ A
    rw [← hshift, show reconstruct (bridge ω, Z ω - u) = B ω - u • ℓ by
      simp only [reconstruct, bridge, sub_smul]; abel]
  rw [← hC₀, ← hC₁, measureReal_def, measureReal_def,
    ← Measure.map_apply_of_aemeasurable (mBr.prodMk mZ) hC,
    ← Measure.map_apply_of_aemeasurable (mBr.prodMk mZw) hC, hj, hjw]
  exact gaussian_prod_shift_bound ν u (mul_nonneg hε hσ.le) C hC

private def restrictPath {T : ℝ} {x : ℝ → ℝ} (hx : Continuous x) : Path T :=
  ⟨fun s ↦ x s, hx.comp continuous_subtype_val⟩

private lemma restrict_solution_eq {Ω : Type*} {t : ℝ≥0} {d : ℝ → ℝ → ℝ}
    {W : ℝ≥0 → Ω → ℝ} {X : Ω → ℝ → ℝ} {x₀ : ℝ}
    (hd : Continuous fun p : ℝ × ℝ ↦ d p.1 p.2)
    (hX : AdditiveSolution d W X t x₀) {B : Ω → Path (t : ℝ)}
    (hB : ∀ ω s, B ω s = W s.val.toNNReal ω) (ω : Ω) :
    restrictPath (T := (t : ℝ)) (hX.continuous_path ω) =
      (ContinuousMap.const _ x₀ : Path (t : ℝ)) + B ω +
        primitive (NNReal.coe_nonneg t) d hd (restrictPath (hX.continuous_path ω)) := by
  ext s
  let x : Path (t : ℝ) := restrictPath (hX.continuous_path ω)
  have hInt : (∫ z in 0..(s : ℝ), d z (extendPath (NNReal.coe_nonneg t) x z)) =
      ∫ z in 0..(s : ℝ), d z (X ω z) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le s.2.1]
    intro z hz
    change d z (extendPath (NNReal.coe_nonneg t) x z) = d z (X ω z)
    rw [extendPath_apply (NNReal.coe_nonneg t) _ ⟨hz.1, hz.2.trans s.2.2⟩]
    rfl
  change X ω s = x₀ + B ω s + ∫ z in 0..(s : ℝ),
    d z (extendPath (NNReal.coe_nonneg t) x z)
  rw [hB, hInt]
  exact hX.equation ω s s.2

private lemma hitsBy_preimage {Ω : Type*} {T : ℝ} {X : Ω → ℝ → ℝ} {F : Ω → Path T}
    (hF : ∀ ω s, F ω s = X ω s) : hitsBy X T = F ⁻¹' hittingPaths T := by
  ext ω
  change (∃ s ∈ Icc 0 T, X ω s ≤ 0) ↔ ∃ s : Icc (0 : ℝ) T, F ω s ≤ 0
  simp_rw [hF]
  exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨⟨s, hs⟩, h⟩, fun ⟨s, h⟩ ↦ ⟨s, s.2, h⟩⟩

private theorem prove_main : type_of% @OMA.S_mo_470730.main := by
  intro Ω mΩ μ W hW hMeas t ε L x₀ hε hL a b ha hb hDiff hLipA hLipB X Y hX hY
  have hgap := gap_le (ε * Real.sqrt (t : ℝ)) (mul_nonneg hε (Real.sqrt_nonneg _))
  suffices h : MeasurableSet (hitsBy X t \ hitsBy Y t) ∧
      μ.real (hitsBy X t \ hitsBy Y t) ≤ normalShiftGap (ε * Real.sqrt (t : ℝ)) by
    refine ⟨h.1, h.2, hgap, fun T htT ↦ h.2.trans (hgap.trans ?_)⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr htT)) hε)
      (Real.sqrt_nonneg _)
  by_cases ht : t = 0
  · subst t
    simp [hitsBy, hX.initial, hY.initial, normalShiftGap]
  have : IsProbabilityMeasure μ := hW.isGaussianProcess.isProbabilityMeasure
  obtain ⟨SA, hSA, _, uniqueA⟩ := solution_map (NNReal.coe_nonneg t) hL ha hLipA x₀
  obtain ⟨SB, hSB, eqB, uniqueB⟩ := solution_map (NNReal.coe_nonneg t) hL hb hLipB x₀
  let driver (ω : Ω) (s : ℝ) := X ω s - x₀ - ∫ z in 0..s, a z (X ω z)
  have hcDriver (ω : Ω) : Continuous (driver ω) :=
    ((hX.continuous_path ω).sub continuous_const).sub (intervalIntegral.continuous_primitive
      (fun r s ↦ (drift_continuous ha (hX.continuous_path ω)).intervalIntegrable r s) 0)
  let B (ω : Ω) : Path (t : ℝ) := restrictPath (hcDriver ω)
  have hB (ω : Ω) (s : Icc (0 : ℝ) (t : ℝ)) : B ω s = W s.val.toNNReal ω := by
    change driver ω s = _
    dsimp [driver]
    linarith [hX.equation ω s s.2]
  have mB : Measurable B := measurable_path (B := B) fun s ↦ by
    simpa only [hB] using hMeas s.val.toNNReal
  have hXA (ω : Ω) : SA (B ω) = restrictPath (hX.continuous_path ω) :=
    uniqueA (B ω) _ (restrict_solution_eq ha hX hB ω)
  have hYB (ω : Ω) : SB (B ω) = restrictPath (hY.continuous_path ω) :=
    uniqueB (B ω) _ (restrict_solution_eq hb hY hB ω)
  let A : Set (Path (t : ℝ)) := SB ⁻¹' hittingPaths (t : ℝ)
  have mA : MeasurableSet A := hSB.measurable (measurableSet_hittingPaths _)
  have eqX : hitsBy X t = (SA ∘ B) ⁻¹' hittingPaths (t : ℝ) :=
    hitsBy_preimage (fun ω s ↦ congrArg (fun f : Path (t : ℝ) ↦ f s) (hXA ω))
  have eqY : hitsBy Y t = B ⁻¹' A :=
    hitsBy_preimage (F := SB ∘ B) fun ω s ↦ congrArg (fun f : Path (t : ℝ) ↦ f s) (hYB ω)
  have mX : MeasurableSet (hitsBy X t) :=
    eqX ▸ (hSA.measurable.comp mB) (measurableSet_hittingPaths _)
  have mY : MeasurableSet (hitsBy Y t) := eqY ▸ mB mA
  refine ⟨MeasurableSet.diff mX mY, ?_⟩
  let Bshift (ω : Ω) := B ω - ε • timePath (t : ℝ)
  let U (ω : Ω) := extendPath (NNReal.coe_nonneg t) (SB (Bshift ω))
  have hU (ω : Ω) : Continuous (U ω) := continuous_extendPath ..
  have eqU : hitsBy U t = Bshift ⁻¹' A :=
    hitsBy_preimage (F := SB ∘ Bshift) fun ω s ↦
      (extendPath_apply (NNReal.coe_nonneg t) _ s.2).symm
  let d (s x : ℝ) := b s x - ε
  have hd : Continuous fun p : ℝ × ℝ ↦ d p.1 p.2 := hb.sub continuous_const
  have eqUd (ω : Ω) (s : ℝ) (hs : s ∈ Icc 0 (t : ℝ)) :
      U ω s = x₀ + W s.toNNReal ω + ∫ z in 0..s, d z (U ω z) := by
    have H := congrArg (fun f : Path (t : ℝ) ↦ f ⟨s, hs⟩) (eqB (Bshift ω))
    change SB (Bshift ω) ⟨s, hs⟩ = x₀ + Bshift ω ⟨s, hs⟩ + ∫ z in 0..s, b z (U ω z) at H
    have Hs : Bshift ω ⟨s, hs⟩ = W s.toNNReal ω - ε * s := by
      simp [Bshift, timePath, hB, smul_eq_mul]
    rw [← extendPath_apply (NNReal.coe_nonneg t) _ hs, Hs] at H
    change U ω s = _ at H
    dsimp only [d]
    rw [intervalIntegral.integral_sub ((drift_continuous hb (hU ω)).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul]
    linarith
  have hUX (ω : Ω) : ∀ s ∈ Icc 0 (t : ℝ), U ω s ≤ X ω s :=
    compare_solutions hd ha (hU ω) (hX.continuous_path ω) hLipA
      (fun s hs x ↦ by dsimp [d]; linarith [(abs_le.mp (hDiff s hs x)).1])
      (eqUd ω) (hX.equation ω)
  have hUY (ω : Ω) : ∀ s ∈ Icc 0 (t : ℝ), U ω s ≤ Y ω s :=
    compare_solutions hd hb (hU ω) (hY.continuous_path ω) hLipB
      (fun _ _ _ ↦ sub_le_self _ hε) (eqUd ω) (hY.equation ω)
  have hXU : hitsBy X t ⊆ hitsBy U t :=
    fun ω ⟨s, hs, hx⟩ ↦ ⟨s, hs, (hUX ω s hs).trans hx⟩
  have hYU : hitsBy Y t ⊆ hitsBy U t :=
    fun ω ⟨s, hs, hy⟩ ↦ ⟨s, hs, (hUY ω s hs).trans hy⟩
  calc
    μ.real (hitsBy X t \ hitsBy Y t) ≤ μ.real (hitsBy U t \ hitsBy Y t) :=
      measureReal_mono (fun _ hw ↦ ⟨hXU hw.1, hw.2⟩)
    _ = μ.real (hitsBy U t) - μ.real (hitsBy Y t) := measureReal_sdiff hYU mY
    _ ≤ normalShiftGap (ε * Real.sqrt (t : ℝ)) := by
      rw [eqU, eqY]
      exact brownian_shift_bound hW t ht hB mB ε hε A mA

end OMA.Mo470730

theorem OMA.solution : type_of% @OMA.S_mo_470730.main := OMA.Mo470730.prove_main
