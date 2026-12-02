import OMAStatements.S_mo_328348
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace OMA.Proof_mo_328348

open OMA.S_mo_328348
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Matrix

private def exampleMap (z : Plane) : Plane :=
  (z.1 ^ 2 * (6 + 3 * z.2 ^ 2), 2 * z.1 ^ 3 * z.2)

private def stretch (z : Plane) : Mat :=
  !![12 + 6 * z.2 ^ 2, 6 * z.1 * z.2; 6 * z.1 * z.2, 2 * z.1 ^ 2]

private noncomputable def step (x : ℝ) : ℝ := if 0 < x then 1 else -1

private noncomputable def polar (z : Plane) : Mat := if 0 < z.1 then 1 else -1

private lemma polar_entry (z : Plane) : polar z 0 0 = step z.1 := by
  by_cases h : 0 < z.1 <;> simp [polar, step, h]

private lemma exampleMap_analytic : AnalyticOnNhd ℝ exampleMap univ := by
  intro z _
  have hx : AnalyticAt ℝ (fun z : Plane => z.1) z := analyticAt_fst
  have hy : AnalyticAt ℝ (fun z : Plane => z.2) z := analyticAt_snd
  unfold exampleMap
  exact ((hx.pow 2).mul (analyticAt_const.add (analyticAt_const.mul (hy.pow 2)))).prod
    ((analyticAt_const.mul (hx.pow 3)).mul hy)

private lemma jacobian_exampleMap (z : Plane) : jacobian exampleMap z = z.1 • stretch z := by
  have hx : deriv (fun x : ℝ => x ^ 2 * (6 + 3 * z.2 ^ 2)) z.1 =
      (2 * z.1) * (6 + 3 * z.2 ^ 2) := by
    rw [deriv_mul_const_field, deriv_pow_field]
    norm_num
  have hy : deriv (fun y : ℝ => z.1 ^ 2 * (6 + 3 * y ^ 2)) z.2 =
      z.1 ^ 2 * (3 * (2 * z.2)) := by
    rw [deriv_const_mul_field, deriv_const_add, deriv_const_mul_field, deriv_pow_field]
    norm_num
  have kx : deriv (fun x : ℝ => 2 * x ^ 3 * z.2) z.1 = 2 * (3 * z.1 ^ 2) * z.2 := by
    rw [deriv_mul_const_field, deriv_const_mul_field, deriv_pow_field]
    norm_num
  have ky : deriv (fun y : ℝ => 2 * z.1 ^ 3 * y) z.2 = 2 * z.1 ^ 3 := deriv_const_mul_id _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobian, partialX, partialY, exampleMap, stretch, hx, hy, kx, ky] <;> ring

private lemma det_exampleMap (z : Plane) :
    (jacobian exampleMap z).det = 24 * z.1 ^ 4 * (1 - z.2 ^ 2) := by
  rw [jacobian_exampleMap, Matrix.det_fin_two]
  simp [stretch]
  ring

private lemma stretch_posDef {z : Plane} (hx : z.1 ≠ 0) (hy : z.2 ^ 2 < 1)
    {t : ℝ} (ht : 0 < t) : (t • stretch z).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · unfold Matrix.IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> simp [stretch, Matrix.conjTranspose_apply]
  · intro v hv
    have hform : star v ⬝ᵥ ((t • stretch z) *ᵥ v) =
        t * (2 * (z.1 * v 1 + 3 * z.2 * v 0) ^ 2 + 12 * (1 - z.2 ^ 2) * (v 0) ^ 2) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, stretch]
      ring
    have hc : 0 < 12 * (1 - z.2 ^ 2) := mul_pos (by norm_num) (sub_pos.mpr hy)
    rw [hform]
    apply mul_pos ht
    by_cases h : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        apply hv
        funext i
        fin_cases i <;> assumption
      simp only [h, mul_zero, add_zero, ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true]
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero hx h1))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (sq_nonneg _))
        (mul_pos hc (sq_pos_of_ne_zero h))

private lemma exampleMap_polar {z : Plane} (hx : z.1 ≠ 0) (hy : z.2 ^ 2 < 1) :
    IsPolarFactor (jacobian exampleMap z) (polar z) := by
  refine ⟨?_, |z.1| • stretch z, stretch_posDef hx hy (abs_pos.mpr hx), ?_⟩
  · by_cases h : 0 < z.1 <;> simp [polar, h]
  · rw [jacobian_exampleMap]
    by_cases h : 0 < z.1
    · simp [polar, h, abs_of_pos h]
    · simp [polar, h, abs_of_nonpos (le_of_not_gt h)]

private lemma ae_fst_ne_zero (μ ν : Measure ℝ) [NullSingletonClass μ] [SFinite ν] :
    ∀ᵐ z ∂μ.prod ν, z.1 ≠ 0 := by
  rw [ae_iff]
  have heq : {z : Plane | ¬ z.1 ≠ 0} = ({0} : Set ℝ) ×ˢ (univ : Set ℝ) := by
    ext z
    simp
  rw [heq, Measure.prod_prod, measure_singleton, zero_mul]

private lemma ae_disk_properties :
    ∀ᵐ z ∂volume.restrict disk, z.1 ≠ 0 ∧ z.2 ^ 2 < 1 := by
  have hnull : ∀ᵐ z : Plane ∂volume, z.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact ae_fst_ne_zero volume volume
  filter_upwards [ae_restrict_of_ae hnull, ae_restrict_mem (by
    unfold disk
    exact measurableSet_lt (by fun_prop) (by fun_prop))] with z hx hz
  exact ⟨hx, lt_of_le_of_lt (by linarith [sq_nonneg z.1]) hz⟩

private noncomputable def lower : Plane := (-(1/2), -(1/2))
private noncomputable def upper : Plane := (1/2, 1/2)

private lemma rectangle_subset_disk : closedRectangle lower upper ⊆ disk := by
  intro z hz
  have hx : z.1 ^ 2 ≤ (1/2 : ℝ) ^ 2 := sq_le_sq' hz.1.1 hz.1.2
  have hy : z.2 ^ 2 ≤ (1/2 : ℝ) ^ 2 := sq_le_sq' hz.2.1 hz.2.2
  change z.1 ^ 2 + z.2 ^ 2 < 1
  linarith only [hx, hy]

private noncomputable def rectangle : Measure Plane := rectangleMeasure lower upper

private noncomputable def bump (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (1/8) / ((n : ℝ) + 1)
  rOut := (1/4) / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := div_lt_div_of_pos_right (by norm_num) (by positivity)

private lemma bump_radius_le (n : ℕ) : (bump n).rOut ≤ 1/4 := by
  change (1/4 : ℝ) / ((n : ℝ) + 1) ≤ 1/4
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [Nat.cast_nonneg (α := ℝ) n]

private lemma bump_zero_of_half_le (n : ℕ) {x : ℝ} (hx : 1/2 ≤ |x|) : bump n x = 0 := by
  apply (bump n).zero_of_le_dist
  rw [Real.dist_eq, sub_zero]
  calc
    (bump n).rOut ≤ 1/4 := bump_radius_le n
    _ ≤ 1/2 := by norm_num
    _ ≤ |x| := hx

private lemma bump_center (n : ℕ) : bump n 0 = 1 :=
  (bump n).one_of_mem_closedBall (Metric.mem_closedBall_self (bump n).rIn_pos.le)

private noncomputable def test (n : ℕ) (z : Plane) : ℝ := bump n z.1 * bump 0 z.2

private lemma test_contDiff (n : ℕ) : ContDiff ℝ ∞ (test n) :=
  ((bump n).contDiff.comp contDiff_fst).mul ((bump 0).contDiff.comp contDiff_snd)

private lemma test_support (n : ℕ) : tsupport (test n) ⊆ openRectangle lower upper := by
  have hc : IsClosed (Metric.closedBall (0 : ℝ) (1/4) ×ˢ Metric.closedBall (0 : ℝ) (1/4)) :=
    Metric.isClosed_closedBall.prod Metric.isClosed_closedBall
  refine (closure_minimal ?_ hc).trans ?_
  · intro z hz
    have hx : z.1 ∈ Function.support ((bump n) : ℝ → ℝ) :=
      fun h => hz (by simp [test, h])
    have hy : z.2 ∈ Function.support ((bump 0) : ℝ → ℝ) :=
      fun h => hz (by simp [test, h])
    rw [ContDiffBump.support_eq] at hx hy
    exact ⟨(Metric.mem_ball.mp hx).le.trans (bump_radius_le n),
      (Metric.mem_ball.mp hy).le.trans (bump_radius_le 0)⟩
  · intro z hz
    have hx : |z.1| ≤ 1/4 := by simpa [Real.dist_eq] using hz.1
    have hy : |z.2| ≤ 1/4 := by simpa [Real.dist_eq] using hz.2
    obtain ⟨hxl, hxu⟩ := abs_le.mp hx
    obtain ⟨hyl, hyu⟩ := abs_le.mp hy
    exact ⟨⟨by change -(1/2 : ℝ) < z.1; linarith, by change z.1 < (1/2 : ℝ); linarith⟩,
      ⟨by change -(1/2 : ℝ) < z.2; linarith, by change z.2 < (1/2 : ℝ); linarith⟩⟩

private lemma test_partialX (n : ℕ) (z : Plane) :
    partialX (test n) z = deriv (bump n : ℝ → ℝ) z.1 * bump 0 z.2 := by
  exact deriv_mul_const_field (u := (bump n : ℝ → ℝ)) (bump 0 z.2)

/-- The two halves of the integral contribute the same boundary value at zero. -/
private lemma step_integral_deriv (n : ℕ) :
    (∫ x in Ioc (-(1/2) : ℝ) (1/2), step x * deriv (bump n : ℝ → ℝ) x) = -2 := by
  let d := deriv (bump n : ℝ → ℝ)
  let g := fun x => step x * d x
  have hb : ContDiff ℝ 1 (bump n : ℝ → ℝ) := (bump n).contDiff
  have hd : Continuous d := hb.continuous_deriv_one
  have hleft : EqOn g (fun x => -d x) (Ioc (-(1/2) : ℝ) 0) := by
    intro x hx
    simp [g, step, not_lt.mpr hx.2]
  have hright : EqOn g d (Ioc (0 : ℝ) (1/2)) := by
    intro x hx
    simp [g, step, hx.1]
  have hnl : -(1/2 : ℝ) ≤ 0 := by norm_num
  have hnr : (0 : ℝ) ≤ 1/2 := by norm_num
  have hi₁ : IntervalIntegrable g volume (-(1/2)) 0 := by
    apply (hd.neg.intervalIntegrable _ _).congr
    rw [uIoc_of_le hnl]
    exact hleft.symm
  have hi₂ : IntervalIntegrable g volume 0 (1/2) := by
    apply (hd.intervalIntegrable _ _).congr
    rw [uIoc_of_le hnr]
    exact hright.symm
  have hft (a b : ℝ) : ∫ x in a..b, d x = bump n b - bump n a :=
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hb.differentiable one_ne_zero x) (hd.intervalIntegrable a b)
  have hzero₁ : bump n (-(1/2)) = 0 := bump_zero_of_half_le n (by norm_num)
  have hzero₂ : bump n (1/2) = 0 := bump_zero_of_half_le n (by norm_num)
  calc
    (∫ x in Ioc (-(1/2) : ℝ) (1/2), g x) =
        (∫ x in -(1/2 : ℝ)..0, g x) + (∫ x in (0 : ℝ)..1/2, g x) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
        intervalIntegral.integral_of_le (hnl.trans hnr)]
    _ = -(∫ x in -(1/2 : ℝ)..0, d x) + (∫ x in (0 : ℝ)..1/2, d x) := by
      simp only [intervalIntegral.integral_of_le hnl, intervalIntegral.integral_of_le hnr]
      rw [setIntegral_congr_fun measurableSet_Ioc hleft,
        setIntegral_congr_fun measurableSet_Ioc hright, integral_neg]
    _ = -2 := by rw [hft, hft, bump_center, hzero₁, hzero₂]; norm_num

private lemma bump_integral_pos :
    0 < ∫ y in Ioc (-(1/2) : ℝ) (1/2), bump 0 y := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)]
  · exact integral_pos_of_integrable_nonneg_nonzero (bump 0).continuous
      ((bump 0).continuous.integrable_of_hasCompactSupport (bump 0).hasCompactSupport)
      (fun y => (bump 0).nonneg) (by rw [bump_center]; norm_num)
  · apply bump_zero_of_half_le
    by_contra! h
    exact hy ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩

private lemma test_left_integral (n : ℕ) :
    (∫ z, polar z 0 0 * partialX (test n) z ∂rectangle) =
      -2 * (∫ y in Ioc (-(1/2) : ℝ) (1/2), bump 0 y) := by
  simp_rw [polar_entry, test_partialX, ← mul_assoc]
  unfold rectangle rectangleMeasure lower upper
  rw [integral_prod_mul (fun x => step x * deriv (bump n : ℝ → ℝ) x) (bump 0 : ℝ → ℝ),
    step_integral_deriv]

/-- The test functions converge to zero off the vertical axis and are bounded by one. -/
private lemma test_integral_tendsto_zero {g : Plane → ℝ} (hg : Integrable g rectangle) :
    Tendsto (fun n => ∫ z, g z * test n z ∂rectangle) atTop (𝓝 0) := by
  have hr : Tendsto (fun n => (bump n).rOut) atTop (𝓝 0) := by
    simpa [bump, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1/4 : ℝ)
  have hae : ∀ᵐ z ∂rectangle, z.1 ≠ 0 := ae_fst_ne_zero _ _
  simpa only [integral_zero] using
    (tendsto_integral_of_dominated_convergence (μ := rectangle) (f := fun _ => (0 : ℝ))
      (F := fun n z => g z * test n z) (fun z => ‖g z‖)
      (fun n => hg.aestronglyMeasurable.mul (test_contDiff n).continuous.aestronglyMeasurable)
      hg.norm
      (fun n => Eventually.of_forall fun z => by
        rw [norm_mul, test, Real.norm_of_nonneg (mul_nonneg (bump n).nonneg (bump 0).nonneg)]
        exact mul_le_of_le_one_right (norm_nonneg _) <|
          mul_le_one₀ (bump n).le_one (bump 0).nonneg (bump 0).le_one)
      (hae.mono fun z hz => by
        have hs := (tendsto_order.1 hr).2 _ (dist_pos.mpr hz)
        exact tendsto_const_nhds.congr' (hs.mono fun n hn => by
          simp [test, (bump n).zero_of_le_dist hn.le])))

private lemma not_localSobolev {p : ℝ} (hp : 1 ≤ p) : ¬ LocalSobolev p polar := by
  intro h
  obtain ⟨_, g, _, hg, _, hw⟩ :=
    h lower upper (by norm_num [lower, upper]) (by norm_num [lower, upper])
      rectangle_subset_disk 0 0
  let _ : IsFiniteMeasure (rectangleMeasure lower upper) := by
    unfold rectangleMeasure lower upper
    infer_instance
  have hg' : Integrable g rectangle := hg.integrable (by simpa using ENNReal.ofReal_le_ofReal hp)
  let c := ∫ y in Ioc (-(1/2) : ℝ) (1/2), bump 0 y
  have heq (n : ℕ) : (∫ z, g z * test n z ∂rectangle) = 2 * c := by
    have htest := (hw (test n) (test_contDiff n) (test_support n)).1
    change (∫ z, polar z 0 0 * partialX (test n) z ∂rectangle) =
      -(∫ z, g z * test n z ∂rectangle) at htest
    rw [test_left_integral] at htest
    dsimp [c]
    linarith
  have hlim := test_integral_tendsto_zero hg'
  simp_rw [heq] at hlim
  have hz : (2 : ℝ) * c = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  exact (ne_of_gt (mul_pos (by norm_num) bump_integral_pos)) hz

end OMA.Proof_mo_328348

open OMA.S_mo_328348 OMA.Proof_mo_328348 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328348.main) := by
  intro h
  obtain ⟨p, hp, hpQ⟩ := h exampleMap polar
    (exampleMap_analytic.mono (Set.subset_univ _))
    (exampleMap_analytic.contDiff.contDiffOn)
    (ae_disk_properties.mono fun z ⟨hx, hy⟩ => by
      rw [det_exampleMap]
      exact mul_pos (mul_pos (by norm_num) ((by decide : Even 4).pow_pos hx)) (sub_pos.mpr hy))
    (ae_disk_properties.mono fun _ ⟨hx, hy⟩ => exampleMap_polar hx hy)
  exact not_localSobolev hp hpQ
