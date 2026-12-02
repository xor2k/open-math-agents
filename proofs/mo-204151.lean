import OMAStatements.S_mo_204151
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
The flat circle and a non-isometric change of frame give a small-time obstruction
 to a factor of the form `exp (c * t)`.
-/

open Bundle Manifold MeasureTheory Set Filter Function Bornology Topology
open scoped Bundle ContDiff Manifold Topology BigOperators
open OMA.S_mo_204151


noncomputable section

namespace OMA.Mo204151

universe uBase uModel uFiber

private abbrev C₀ := UnitAddCircle
private abbrev C : Type uBase := ULift.{uBase} C₀
private abbrev H := Model 1
private abbrev J := modelWithCorners 1
private abbrev R := 𝓘(ℝ, ℝ)
private def j : ℝ ≃ₗᵢ[ℝ] H := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
private def q₀ (r : ℝ) : C₀ := (r : C₀)
private def q (r : ℝ) : C.{uBase} := ULift.up (q₀ r)

private theorem q_zero : q.{uBase} 0 = (0 : C.{uBase}) := by
  apply ULift.down_injective
  change ((0 : ℝ) : C₀) = 0
  simp
private theorem q_add (r s : ℝ) : (q.{uBase} (r + s) : C.{uBase}) = q.{uBase} r + q.{uBase} s := by
  apply ULift.down_injective
  exact AddCircle.coe_add 1 r s
private theorem q_sub (r s : ℝ) : (q.{uBase} (r - s) : C.{uBase}) = q.{uBase} r - q.{uBase} s := by
  apply ULift.down_injective
  exact AddCircle.coe_sub 1 r s

private def μ : Measure C.{uBase} := Measure.map ULift.up (volume : Measure C₀)
private theorem up_preserving : MeasurePreserving (ULift.up : C₀ → C.{uBase}) volume μ :=
  ⟨(MeasurableEquiv.ulift.symm : C₀ ≃ᵐ C.{uBase}).measurable, rfl⟩

local instance liftedFiniteMeasure : IsFiniteMeasure (μ : Measure C.{uBase}) := by
  unfold μ
  infer_instance
private def Q (z : H) : C.{uBase} := q.{uBase} (j.symm z)

private theorem q_surj : Surjective (q.{uBase} : ℝ → C.{uBase}) :=
  (Homeomorph.ulift.symm : C₀ ≃ₜ C.{uBase}).surjective.comp QuotientAddGroup.mk_surjective
private theorem q_cont : Continuous (q.{uBase} : ℝ → C.{uBase}) :=
  continuous_uliftUp.comp (AddCircle.continuous_mk' 1)
private theorem Q_cont : Continuous Q.{uBase} := q_cont.comp j.symm.continuous

private def chart (a : ℝ) : OpenPartialHomeomorph C.{uBase} H :=
  (Homeomorph.ulift : C.{uBase} ≃ₜ C₀).transOpenPartialHomeomorph
    ((AddCircle.openPartialHomeomorphCoe 1 a).symm.transHomeomorph j.toHomeomorph)

private theorem chart_symm (a : ℝ) : (chart.{uBase} a).symm = Q.{uBase} := rfl
private theorem chart_source (a : ℝ) : (chart.{uBase} a).source = {q.{uBase} a}ᶜ := by
  ext x
  change (x.down ∈ ({q₀ a}ᶜ : Set C₀)) ↔ x ∈ ({q.{uBase} a}ᶜ : Set C.{uBase})
  simp only [mem_compl_iff, mem_singleton_iff]
  exact not_congr ⟨fun h => ULift.down_injective h, congrArg ULift.down⟩
private theorem chart_target (a : ℝ) : (chart.{uBase} a).target = j.symm ⁻¹' Ioo a (a + 1) := rfl

private def cut (x : C.{uBase}) : ℝ := (AddCircle.equivIco 1 0 x.down : ℝ) - 1 / 2

private theorem mem_chart (x : C.{uBase}) : x ∈ (chart.{uBase} (cut x)).source := by
  let r : ℝ := AddCircle.equivIco 1 0 x.down
  have hr : r ∈ Ico (0 : ℝ) (0 + 1) := (AddCircle.equivIco 1 0 x.down).property
  have hqr : q.{uBase} r = x := ULift.ext _ _ AddCircle.coe_equivIco
  rw [chart_source, mem_compl_iff, mem_singleton_iff]
  change x ≠ q.{uBase} (r - 1 / 2)
  rw [← hqr]
  have hlt : r - 1 / 2 < r - 1 / 2 + 1 := by linarith
  intro h
  have hh := AddCircle.coe_eq_coe_iff_of_mem_Ico
    (a := r - 1 / 2) (p := (1 : ℝ)) (x := r) (y := r - 1 / 2)
    (by constructor <;> linarith : r ∈ Ico (r - 1 / 2) (r - 1 / 2 + 1))
    (left_mem_Ico.mpr hlt)
  have := hh.mp (congrArg ULift.down h)
  linarith

local instance circleCharted : ChartedSpace H C.{uBase} where
  atlas := range chart
  chartAt x := chart.{uBase} (cut x)
  mem_chart_source := mem_chart
  chart_mem_atlas x := mem_range_self (cut x)

private theorem chart_eventually_translate (a : ℝ) (z : H) (hz : Q.{uBase} z ∈ (chart.{uBase} a).source) :
    (fun w : H => chart.{uBase} a (Q.{uBase} w)) =ᶠ[𝓝 z] fun w => w + (chart.{uBase} a (Q.{uBase} z) - z) := by
  let b := chart.{uBase} a (Q.{uBase} z) - z
  have hzb : z + b = chart.{uBase} a (Q.{uBase} z) := by dsimp [b]; abel
  have hb : Q.{uBase} b = 0 := by
    change q.{uBase} (j.symm (chart.{uBase} a (Q.{uBase} z) - z)) = 0
    rw [map_sub]
    rw [q_sub]
    change Q.{uBase} (chart.{uBase} a (Q.{uBase} z)) - Q.{uBase} z = 0
    have hh : Q.{uBase} (chart.{uBase} a (Q.{uBase} z)) = Q.{uBase} z := (chart.{uBase} a).left_inv hz
    rw [hh, sub_self]
  have hcont : Continuous fun w : H => w + b := continuous_id.add continuous_const
  have hzmem : z + b ∈ (chart.{uBase} a).target := hzb.symm ▸ (chart.{uBase} a).map_source hz
  have hN : ∀ᶠ w : H in 𝓝 z, w + b ∈ (chart.{uBase} a).target :=
    hcont.continuousAt.eventually_mem ((chart.{uBase} a).open_target.mem_nhds hzmem)
  filter_upwards [hN] with w hw
  have eq : Q.{uBase} (w + b) = Q.{uBase} w := by
    change q.{uBase} (j.symm (w + b)) = _
    rw [map_add]
    rw [q_add]
    change Q.{uBase} w + Q.{uBase} b = _
    rw [hb, add_zero]
  rw [← eq]
  exact (chart.{uBase} a).right_inv hw

local instance circleSmooth : IsManifold J ω C.{uBase} := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ z hz
  have hz' : Q.{uBase} z ∈ (chart.{uBase} b).source := hz.1.2
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ ω (fun w : H => chart.{uBase} b (Q.{uBase} w)) z
  have hd : ContDiffAt ℝ ω (fun w : H => w + (chart.{uBase} b (Q.{uBase} z) - z)) z :=
    (contDiff_id.add contDiff_const).contDiffAt
  exact hd.congr_of_eventuallyEq (chart_eventually_translate.{uBase} b z hz')

private theorem Q_hasMFDeriv (z : H) :
    HasMFDerivAt J J Q.{uBase} z (ContinuousLinearMap.id ℝ H) := by
  refine ⟨Q_cont.continuousAt, ?_⟩
  simp only [extChartAt, mfld_simps, chartAt_self_eq, comp_id]
  apply HasFDerivAt.hasFDerivWithinAt
  exact ((hasFDerivAt_id z).add_const _).congr_of_eventuallyEq
    (chart_eventually_translate.{uBase} (cut (Q.{uBase} z)) z (mem_chart (Q.{uBase} z)))

private theorem Q_smooth {k : ℕ∞ω} : ContMDiff J J k Q.{uBase} := by
  intro z
  rw [contMDiffAt_iff]
  refine ⟨Q_cont.continuousAt, ?_⟩
  simp only [extChartAt, mfld_simps, chartAt_self_eq, comp_id]
  apply ContDiffAt.contDiffWithinAt
  change ContDiffAt ℝ k (fun w : H => chart.{uBase} (cut (Q.{uBase} z)) (Q.{uBase} w)) z
  have hd : ContDiffAt ℝ k (fun w : H => w + (chart.{uBase} (cut (Q.{uBase} z)) (Q.{uBase} z) - z)) z :=
    (contDiff_id.add contDiff_const).contDiffAt
  exact hd.congr_of_eventuallyEq (chart_eventually_translate.{uBase} (cut (Q.{uBase} z)) z (mem_chart (Q.{uBase} z)))

private abbrev T := (TangentSpace J : C.{uBase} → Type)

private theorem tangent_change (a b x : C.{uBase}) (ha : x ∈ (chartAt H a).source)
    (hb : x ∈ (chartAt H b).source) :
    tangentCoordChange J a b x = ContinuousLinearMap.id ℝ H := by
  rw [tangentCoordChange_def]
  simp only [extChartAt, mfld_simps, fderivWithin_univ]
  have hq : Q.{uBase} (chartAt H a x) = x := (chartAt H a).left_inv ha
  have hz : Q.{uBase} (chartAt H a x) ∈ (chart.{uBase} (cut b)).source := by rw [hq]; exact hb
  have ht := chart_eventually_translate.{uBase} (cut b) (chartAt H a x) hz
  exact (((hasFDerivAt_id (chartAt H a x)).add_const _).congr_of_eventuallyEq ht).fderiv

private theorem tangent_coord (a x : C.{uBase}) (hx : x ∈ (chartAt H a).source) :
    (trivializationAt H T.{uBase} a).continuousLinearMapAt ℝ x = ContinuousLinearMap.id ℝ H := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]
  exact tangent_change x a x (mem_chart_source H x) hx

private theorem tangent_symm (a x : C.{uBase}) (hx : x ∈ (chartAt H a).source) :
    (trivializationAt H T.{uBase} a).symmL ℝ x = ContinuousLinearMap.id ℝ H := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hx]
  exact tangent_change a x x hx (mem_chart_source H x)

private theorem tangent_coord_val {a y : C.{uBase}} (hy : y ∈ (chartAt H a).source) (v : T.{uBase} y) :
    ((trivializationAt H T.{uBase} a) (TotalSpace.mk' H y v)).2 = (show H from v) := by
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ (trivializationAt H T.{uBase} a) hy v,
    tangent_coord a y hy]
  rfl

private theorem tangent_smooth_iff {k : ℕ∞ω} (s : ∀ x : C.{uBase}, T.{uBase} x) :
    ContMDiff J (J.prod 𝓘(ℝ, H)) k (fun x => TotalSpace.mk' H x (s x)) ↔
    ContMDiff J J k (fun x => (show H from s x)) := by
  apply forall_congr' fun x => ?_
  erw [contMDiffAt_section]
  refine ⟨fun h => h.congr_of_eventuallyEq ?_, fun h => h.congr_of_eventuallyEq ?_⟩ <;>
    filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
  · exact (tangent_coord_val hy (s y)).symm
  · exact tangent_coord_val hy (s y)

private theorem hom_smooth_iff {k : ℕ∞ω} (s : ∀ x : C.{uBase}, T.{uBase} x →L[ℝ] T.{uBase} x) :
    ContMDiff J (J.prod 𝓘(ℝ, H →L[ℝ] H)) k (fun x => TotalSpace.mk' (H →L[ℝ] H) x (s x)) ↔
    ContMDiff J 𝓘(ℝ, H →L[ℝ] H) k (fun x => (show H →L[ℝ] H from s x)) := by
  apply forall_congr' fun x => ?_
  erw [contMDiffAt_section]
  refine ⟨fun h => h.congr_of_eventuallyEq ?_, fun h => h.congr_of_eventuallyEq ?_⟩ <;>
    filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
  all_goals
    ext v
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, tangent_coord x y hy,
      tangent_symm x y hy] <;> rfl

private def flatMetric : ContMDiffRiemannianMetric J ∞ H T.{uBase} where
  inner _ := innerSL ℝ (E := H)
  symm _ v w := by
    change inner ℝ (E := H) v w = inner ℝ (E := H) w v
    exact real_inner_comm _ _
  pos _ v hv := by
    change 0 < inner ℝ (E := H) v v
    exact real_inner_self_pos.2 hv
  isVonNBounded _ := by
    change IsVonNBounded ℝ {v : H | inner ℝ v v < 1}
    have heq : Metric.ball (0 : H) 1 = {v : H | inner ℝ v v < 1} := by
      ext v
      simp only [Metric.mem_ball, dist_zero_right, norm_eq_sqrt_real_inner, mem_ofPred_eq]
      conv_lhs => rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      rw [Real.sqrt_lt_sqrt_iff]
      exact real_inner_self_nonneg
    rw [← heq]
    exact NormedSpace.isVonNBounded_ball ℝ H 1
  contMDiff := by
    intro x
    erw [contMDiffAt_section]
    let A : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ (E := H)
    have hA : ContMDiffAt J 𝓘(ℝ, H →L[ℝ] H →L[ℝ] ℝ) ∞ (fun _ : C.{uBase} => A) x := contMDiffAt_const
    apply hA.congr_of_eventuallyEq
    filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
    ext v w
    have hmem : y ∈ (trivializationAt (H →L[ℝ] ℝ) (fun z : C.{uBase} => T.{uBase} z →L[ℝ] ℝ) x).baseSet := by
      exact ⟨hy, mem_univ _⟩
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, tangent_symm x y hy,
      Trivialization.coe_linearMapAt_of_mem _ hmem, A] <;> rfl

local instance flatRiemannian : RiemannianBundle T.{uBase} := ⟨flatMetric.toRiemannianMetric⟩

local instance flatRiemannianSmooth : IsContMDiffRiemannianBundle J ∞ H T.{uBase} := by
  change letI : RiemannianBundle T.{uBase} := ⟨flatMetric.toRiemannianMetric⟩
    IsContMDiffRiemannianBundle J ∞ H T.{uBase}
  infer_instance

local instance flatFinite (x : C.{uBase}) : FiniteDimensional ℝ (T.{uBase} x) := by
  change FiniteDimensional ℝ H
  infer_instance

private theorem flat_inner {x : C.{uBase}} (u v : T.{uBase} x) :
    inner ℝ u v = inner ℝ (show H from u) (show H from v) := by
  change (innerSL ℝ (E := H)) u v = _
  rfl

private theorem flat_norm {x : C.{uBase}} (u : T.{uBase} x) : ‖u‖ = ‖(show H from u)‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, flat_inner]

private theorem volume_flat : IsMetricVolume (n := 1) (μ : Measure C.{uBase}) := by
  intro x
  let a := cut x
  let e := chart.{uBase} a
  change Measure.map (⇑e) (μ.restrict e.source) = _
  have he : Measurable (⇑e) :=
    j.continuous.measurable.comp
      (measurable_subtype_coe.comp ((AddCircle.measurableEquivIco 1 a).measurable.comp
        (MeasurableEquiv.ulift : C.{uBase} ≃ᵐ C₀).measurable))
  have hQ : Measure.map Q.{uBase} (volume.restrict e.target) = (μ : Measure C.{uBase}) := by
    have hI : (volume : Measure ℝ).restrict (Ioo a (a + 1)) = volume.restrict (Ioc a (a + 1)) := by
      apply Measure.restrict_congr_set
      have he : ∀ᵐ z : ℝ ∂volume, z ≠ a + 1 := by
        rw [ae_iff]; simp
      filter_upwards [he] with z hz
      apply propext
      change (a < z ∧ z < a + 1) ↔ (a < z ∧ z ≤ a + 1)
      exact and_congr_right (fun _ => ⟨le_of_lt, fun h => lt_of_le_of_ne h hz⟩)
    have hj : Measure.map j.symm (volume.restrict e.target) =
        volume.restrict (Ioo a (a + 1)) := by
      exact (j.symm.measurePreserving.restrict_preimage (s := Ioo a (a + 1)) measurableSet_Ioo).map_eq
    rw [show Q.{uBase} = q.{uBase} ∘ j.symm from rfl, ← Measure.map_map q_cont.measurable j.symm.continuous.measurable,
      hj, hI]
    have heq : q.{uBase} = (ULift.up : C₀ → C.{uBase}) ∘ q₀ := rfl
    have hq₀ : Measurable q₀ := (AddCircle.continuous_mk' 1).measurable
    have hm : Measure.map q₀ (volume.restrict (Ioc a (a + 1))) = (volume : Measure C₀) :=
      (AddCircle.measurePreserving_mk 1 a).map_eq
    rw [heq, ← Measure.map_map up_preserving.measurable hq₀, hm]
    rfl
  have hrestrict : (μ : Measure C.{uBase}).restrict e.source = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    rw [← hQ]
    apply (ae_map_iff Q_cont.measurable.aemeasurable (p := fun y => y ∈ e.source)
      e.open_source.measurableSet).mpr
    filter_upwards [ae_restrict_mem e.open_target.measurableSet] with z hz
    exact e.map_target hz
  rw [hrestrict, ← hQ, Measure.map_map he Q_cont.measurable]
  have hid : (⇑e ∘ Q) =ᵐ[volume.restrict e.target] (id : H → H) := by
    filter_upwards [ae_restrict_mem e.open_target.measurableSet] with z hz
    exact e.right_inv hz
  rw [Measure.map_congr hid, Measure.map_id]
  symm
  refine (withDensity_congr_ae (g := fun _ => 1) ?_).trans withDensity_one
  filter_upwards [ae_restrict_mem e.open_target.measurableSet] with z hz
  have hderiv : mfderiv J J (⇑e.symm) z = ContinuousLinearMap.id ℝ H := (Q_hasMFDeriv.{uBase} z).mfderiv
  let u : H := PiLp.single 2 (0 : Fin 1) 1
  change ENNReal.ofReal (Real.sqrt (Matrix.det (fun i j : Fin 1 =>
    inner ℝ (mfderiv J J (⇑e.symm) z (PiLp.single 2 i 1))
      (mfderiv J J (⇑e.symm) z (PiLp.single 2 j 1))))) = 1
  erw [Matrix.det_fin_one, hderiv]
  change ENNReal.ofReal (Real.sqrt (inner ℝ (E := T.{uBase} (e.symm z)) u u)) = 1
  erw [flat_inner]
  simp [u]

private theorem q_hasMFDeriv (r : ℝ) :
    HasMFDerivAt R J q.{uBase} r j.toContinuousLinearEquiv.toContinuousLinearMap := by
  have hj := (j.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := r)).hasMFDerivAt
  have hq : Q.{uBase} ∘ (j : ℝ → H) = q.{uBase} := by ext y; simp [Q]
  rw [← hq]
  have he : ContinuousLinearMap.id ℝ H ∘L j.toContinuousLinearEquiv.toContinuousLinearMap =
      j.toContinuousLinearEquiv.toContinuousLinearMap := by ext v; rfl
  have hd := (Q_hasMFDeriv.{uBase} (j r)).comp r hj
  erw [he] at hd
  exact hd

private theorem q_smooth {k : ℕ∞ω} : ContMDiff R J k q.{uBase} := by
  have hq : Q.{uBase} ∘ (j : ℝ → H) = q.{uBase} := by ext y; simp [Q]
  rw [← hq]
  exact Q_smooth.comp j.toContinuousLinearEquiv.contDiff.contMDiff

section Differentiation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem smooth_lift_iff {k : ℕ∞ω} {f : C.{uBase} → F} :
    ContMDiff J 𝓘(ℝ, F) k f ↔ ContDiff ℝ k (f ∘ q) := by
  constructor
  · intro hf
    exact (hf.comp q_smooth).contDiff
  · intro hf x
    have hc : ContMDiffAt J J k (chartAt H x : C.{uBase} → H) x :=
      (contMDiffOn_chart (I := J) (n := k) (x := x)).contMDiffAt
        ((chartAt H x).open_source.mem_nhds (mem_chart_source H x))
    have h := (hf.comp j.symm.toContinuousLinearEquiv.contDiff).contMDiff.contMDiffAt.comp x hc
    apply h.congr_of_eventuallyEq
    filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
    exact congrArg f ((chartAt H x).left_inv hy).symm

private def d (f : C.{uBase} → F) (x : C.{uBase}) : F := mfderiv J 𝓘(ℝ, F) f x (j 1)

private theorem d_on_lift {f : C.{uBase} → F} {r : ℝ} (hf : MDifferentiableAt J 𝓘(ℝ, F) f (q.{uBase} r)) :
    HasDerivAt (f ∘ q) (d f (q.{uBase} r)) r := by
  let A : ℝ →L[ℝ] F := mfderiv J 𝓘(ℝ, F) f (q.{uBase} r) ∘L
    j.toContinuousLinearEquiv.toContinuousLinearMap
  have hh : HasFDerivAt (f ∘ q) A r := (hf.hasMFDerivAt.comp r (q_hasMFDeriv r)).hasFDerivAt
  change HasDerivAt (f ∘ q) (A 1) r
  exact hh.hasDerivAt

private theorem d_dir (f : C.{uBase} → F) (x : C.{uBase}) (v : T.{uBase} x) :
    mfderiv J 𝓘(ℝ, F) f x v = (j.symm v) • d f x := by
  let w : H := v
  have hv : ((j.symm w) • j 1 : H) = w := by rw [← map_smul, smul_eq_mul, mul_one, j.apply_symm_apply]
  let A : H →L[ℝ] F := mfderiv J 𝓘(ℝ, F) f x
  change A w = j.symm w • A (j 1)
  calc A w = A (j.symm w • j 1) := congrArg A hv.symm
       _ = _ := A.map_smul _ _

private theorem d_smooth {k : ℕ∞ω} {f : C.{uBase} → F}
    (hf : ContMDiff J 𝓘(ℝ, F) (k + 1) f) : ContMDiff J 𝓘(ℝ, F) k (d f) := by
  apply smooth_lift_iff.mpr
  have hd : d f ∘ q.{uBase} = deriv (f ∘ q) := by
    funext r
    exact (d_on_lift (hf.mdifferentiableAt (by simp))).deriv.symm
  rw [hd]
  exact ContDiff.deriv' (smooth_lift_iff.mp hf)

end Differentiation

section FlatOperators

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem d_eq {f h : C.{uBase} → F} {x : C.{uBase}} (he : f =ᶠ[𝓝 x] h) : d f x = d h x := by
  unfold d
  rw [he.mfderiv_eq (I := J) (I' := 𝓘(ℝ, F))]
  rfl

private theorem d_const (w : F) (x : C.{uBase}) : d (fun _ => w) x = 0 := by
  unfold d
  rw [(hasMFDerivAt_const (I := J) (I' := 𝓘(ℝ, F)) (c := w) (x := x)).mfderiv]
  rfl

private theorem d_add {f u : C.{uBase} → F} {x : C.{uBase}}
    (hf : MDifferentiableAt J 𝓘(ℝ, F) f x) (hu : MDifferentiableAt J 𝓘(ℝ, F) u x) :
    d (fun y => f y + u y) x = d f x + d u x := by
  obtain ⟨r, rfl⟩ := q_surj x
  exact (d_on_lift (hf.add hu)).unique ((d_on_lift hf).add (d_on_lift hu))

private theorem d_smul {f : C.{uBase} → ℝ} {u : C.{uBase} → F} {x : C.{uBase}}
    (hf : MDifferentiableAt J R f x) (hu : MDifferentiableAt J 𝓘(ℝ, F) u x) :
    d (fun y => f y • u y) x = f x • d u x + d f x • u x := by
  obtain ⟨r, rfl⟩ := q_surj x
  exact (d_on_lift (hf.smul hu)).unique ((d_on_lift hf).smul (d_on_lift hu))

private theorem d_const_smul {u : C.{uBase} → F} {x : C.{uBase}} (a : ℝ)
    (hu : MDifferentiableAt J 𝓘(ℝ, F) u x) :
    d (fun y => a • u y) x = a • d u x := by
  obtain ⟨r, rfl⟩ := q_surj x
  exact (d_on_lift (mdifferentiableAt_const.smul hu)).unique ((d_on_lift hu).const_smul a)

private theorem d_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : F →L[ℝ] G) {f : C.{uBase} → F} {x : C.{uBase}} (hf : MDifferentiableAt J 𝓘(ℝ, F) f x) :
    d (fun y => A (f y)) x = A (d f x) := by
  obtain ⟨r, rfl⟩ := q_surj x
  have hA : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, G) A (f (q.{uBase} r)) :=
    A.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
  exact (d_on_lift (hA.comp _ hf)).unique (A.hasFDerivAt.comp_hasDerivAt r (d_on_lift hf))

private def lin (w : F) : H →L[ℝ] F :=
  j.symm.toContinuousLinearEquiv.toContinuousLinearMap.smulRight w

private theorem lin_smooth {k : ℕ∞ω} {f : C.{uBase} → F} (hf : ContMDiff J 𝓘(ℝ, F) k f) :
    ContMDiff J 𝓘(ℝ, H →L[ℝ] F) k (fun x => lin (f x)) := by
  exact ((ContinuousLinearMap.smulRightL ℝ H F
    j.symm.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.contMDiff).comp hf

private theorem tangent_mdifferentiable {s : ∀ x : C.{uBase}, T.{uBase} x} {x : C.{uBase}}
    (hs : MDifferentiableAt J (J.prod 𝓘(ℝ, H)) (fun y => TotalSpace.mk' H y (s y)) x) :
    MDifferentiableAt J J (fun y => (show H from s y)) x := by
  have h := (mdifferentiableAt_totalSpace J (fun y => TotalSpace.mk' H y (s y))).mp hs |>.2
  apply h.congr_of_eventuallyEq
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
  exact (tangent_coord_val hy (s y)).symm

private def D : CovariantDerivative J H T.{uBase} where
  toFun s x := lin (d (fun y => (show H from s y)) x)
  isCovariantDerivativeOnUniv := by
    constructor
    · intro s u x hs hu _
      have hh := d_add (tangent_mdifferentiable hs) (tangent_mdifferentiable hu)
      ext v
      change j.symm v • d (fun y => (show H from s y) + (show H from u y)) x = _
      rw [hh]
      exact smul_add (j.symm (show H from v)) (d (fun y => (show H from s y)) x)
        (d (fun y => (show H from u y)) x)
    · intro s f x hs hf _
      have hh := d_smul hf (tangent_mdifferentiable hs)
      ext v
      change j.symm v • d (fun y => f y • (show H from s y)) x = _
      rw [hh]
      change j.symm v • (f x • d _ x + d f x • (show H from s x)) =
        f x • (j.symm v • d _ x) + (show ℝ from mfderiv J R f x v) • (show H from s x)
      erw [d_dir, smul_add, smul_comm (j.symm v) (f x)]
      congr 1
      exact smul_smul _ _ _

private theorem D_smooth : D.ContMDiffCovariantDerivative ∞ := by
  apply CovariantDerivative.contMDiffCovariantDerivativeOn_univ_iff.mp
  constructor
  intro s hs
  rw [contMDiffOn_univ] at hs ⊢
  apply (hom_smooth_iff _).mpr
  exact lin_smooth (d_smooth (tangent_smooth_iff s |>.mp hs))

private theorem tangent_scale (x : C.{uBase}) (v : T.{uBase} x) : (j.symm v) • (show T.{uBase} x from j 1) = v := by
  change (j.symm (show H from v)) • j 1 = (show H from v)
  rw [← map_smul, smul_eq_mul, mul_one, j.apply_symm_apply]

set_option synthInstance.maxHeartbeats 80000 in
private theorem D_levi : IsLeviCivita (n := 1) D.{uBase} := by
  letI : IsContMDiffRiemannianBundle J 1 H T.{uBase} :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  refine ⟨D_smooth, ?_, ?_⟩
  · apply (CovariantDerivative.isMetricCompatible_iff D.{uBase}).mpr
    intro x X s u hX hs hu
    obtain ⟨r, rfl⟩ := q_surj x
    let s' : C.{uBase} → H := fun y => s y
    let u' : C.{uBase} → H := fun y => u y
    have hs' := tangent_mdifferentiable hs
    have hu' := tangent_mdifferentiable hu
    have hi : MDifferentiableAt J R (fun y => inner ℝ (s y) (u y)) (q.{uBase} r) := by
      let L : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ (E := H)
      have hL : MDifferentiableAt J 𝓘(ℝ, H →L[ℝ] ℝ) (fun y => L (s' y)) (q.{uBase} r) :=
        (L.hasFDerivAt.hasMFDerivAt.mdifferentiableAt).comp _ hs'
      apply (hL.clm_apply hu').congr_of_eventuallyEq
      exact Eventually.of_forall (fun y => flat_inner (s y) (u y))
    have he := (d_on_lift hi).unique (HasDerivAt.inner ℝ (d_on_lift hs') (d_on_lift hu'))
    have he' : d (fun y => inner ℝ (s y) (u y)) (q.{uBase} r) =
        inner ℝ (d s' (q.{uBase} r)) (u' (q.{uBase} r)) + inner ℝ (s' (q.{uBase} r)) (d u' (q.{uBase} r)) := by
      simpa only [Function.comp_apply, flat_inner, add_comm] using he
    change mfderiv J R (fun y => inner ℝ (s y) (u y)) (q.{uBase} r) (X (q.{uBase} r)) = _
    rw [d_dir, he']
    let z := q.{uBase} r
    let a : ℝ := j.symm (X z)
    let v : T.{uBase} z := a • d s' z
    let v' : T.{uBase} z := a • d u' z
    change a * (inner ℝ (d s' z) (u' z) + inner ℝ (s' z) (d u' z)) =
      inner ℝ v (u z) + inner ℝ (s z) v'
    erw [flat_inner v (u z), flat_inner (s z) v']
    change _ = inner ℝ (a • d s' z) (u' z) + inner ℝ (s' z) (a • d u' z)
    simp [inner_smul_left, inner_smul_right, mul_add]
  · ext x u v : 3
    let b : T.{uBase} x := j 1
    let a : ℝ := j.symm u
    let c : ℝ := j.symm v
    have hu : a • b = u := tangent_scale x u
    have hv : c • b = v := tangent_scale x v
    change D.{uBase}.torsion x u v = 0
    rw [← hu, ← hv]
    rw [(D.{uBase}.torsion x (a • b)).map_smul, (D.{uBase}.torsion x).map_smul, smul_apply,
      (D.{uBase}).torsion_self, smul_zero, smul_zero]

private theorem extend_flat {x : C.{uBase}} (v : T.{uBase} x) :
    (fun z => (show H from FiberBundle.extend H v z)) =ᶠ[𝓝 x] fun _ => (show H from v) := by
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with z hz
  unfold FiberBundle.extend
  rw [tangent_coord_val (mem_chart_source H x) v]
  rw [← Trivialization.symmL_apply _ (R := ℝ) hz, tangent_symm x z hz]
  rfl

private theorem D_extend {x : C.{uBase}} (v : T.{uBase} x) : D.{uBase} (FiberBundle.extend H v) x = 0 := by
  have he := d_eq (extend_flat v)
  rw [d_const] at he
  ext w
  change j.symm w • d (fun y => (show H from FiberBundle.extend H v y)) x = 0
  simp [he]

private theorem basis_one (x : C.{uBase}) (i : Fin (Module.finrank ℝ (T.{uBase} x))) :
    (j.symm (stdOrthonormalBasis ℝ (T.{uBase} x) i)) ^ 2 = 1 := by
  have hh := (stdOrthonormalBasis ℝ (T.{uBase} x)).orthonormal.norm_eq_one i
  rw [flat_norm] at hh
  have hnorm := j.symm.norm_map (show H from stdOrthonormalBasis ℝ (T.{uBase} x) i)
  rw [hh, Real.norm_eq_abs] at hnorm
  rw [← sq_abs, hnorm, one_pow]

private theorem finrank_flat (x : C.{uBase}) : Module.finrank ℝ (T.{uBase} x) = 1 := by
  change Module.finrank ℝ H = 1
  exact finrank_euclideanSpace_fin

private theorem scalar_flat (f : C.{uBase} → ℝ) (hf : ContMDiff J R 2 f) (x : C.{uBase}) :
    scalarOperator D.{uBase} f x = -d (d f) x := by
  classical
  unfold scalarOperator
  dsimp only
  congr 1
  calc
    _ = ∑ _i : Fin (Module.finrank ℝ (T.{uBase} x)), d (d f) x := by
      apply Finset.sum_congr rfl
      intro i _
      let v := stdOrthonormalBasis ℝ (T.{uBase} x) i
      let a := j.symm (show H from v)
      let X := FiberBundle.extend H v
      change (show ℝ from mfderiv J R (fun z => (show ℝ from mfderiv J R f z (X z))) x (X x)) -
        (show ℝ from mfderiv J R f x (D.{uBase} X x (X x))) = d (d f) x
      have hX : X x = v := FiberBundle.extend_apply_self H v
      erw [D_extend v, zero_apply, map_zero, sub_zero, d_dir, hX]
      have he : (fun z => mfderiv J R f z (X z)) =ᶠ[𝓝 x] fun z => a • d f z := by
        filter_upwards [extend_flat v] with y hy
        erw [d_dir]
        exact congrArg (fun w : H => j.symm w • d f y) hy
      rw [d_eq he, d_const_smul a ((d_smooth (k := 1) hf).mdifferentiableAt (by simp))]
      change a * (a * d (d f) x) = _
      rw [← mul_assoc, ← sq, basis_one, one_mul]
    _ = _ := by simp [finrank_flat]

end FlatOperators

section Heat

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private def g (z : ℝ) : ℝ := (Real.sqrt Real.pi)⁻¹ * Real.exp (-z ^ 2)
private def scale (t : ℝ) : ℝ := Real.sqrt (4 * t)
private def U (f : C.{uBase} → F) (t : ℝ) (x : C.{uBase}) : F :=
  ∫ z : ℝ, g z • f (x + q.{uBase} (scale t * z))

private theorem g_pos (z : ℝ) : 0 < g z := by unfold g; positivity

private theorem g_int : Integrable g := by
  have h := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)).const_mul
    (Real.sqrt Real.pi)⁻¹
  unfold g
  simpa only [neg_one_mul] using h

private theorem zg_int : Integrable (fun z : ℝ => z * g z) := by
  have h := (integrable_mul_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)).const_mul
    (Real.sqrt Real.pi)⁻¹
  convert h using 1
  ext z
  simp [g, mul_left_comm]

private theorem g_integral : ∫ z : ℝ, g z = 1 := by
  simp only [g, integral_const_mul]
  rw [show (fun z : ℝ => Real.exp (-z ^ 2)) = (fun z => Real.exp (-1 * z ^ 2)) by
    ext z; simp, integral_gaussian, div_one, inv_mul_cancel₀]
  positivity

private theorem continuous_bound {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    {f : X → F} (hf : Continuous f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty : (univ : Set X).Nonempty)
    hf.norm.continuousOn
  exact ⟨‖f x‖, norm_nonneg _, fun y => hx (mem_univ y)⟩

private theorem g_smul_integrable {f : ℝ → F} {a : ℝ → ℝ} (ha : Integrable a)
    (hf : Continuous f) {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) :
    Integrable (fun z => a z • f z) := by
  apply (ha.norm.mul_const B).mono'
  · exact ha.aestronglyMeasurable.smul hf.aestronglyMeasurable
  · exact ae_of_all _ (fun z => by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hB z) (norm_nonneg _))

private theorem U_cont {f : C.{uBase} → F} (hf : Continuous f) : Continuous (uncurry (U f)) := by
  obtain ⟨B, _, hbound⟩ := continuous_bound hf
  apply continuous_of_dominated (bound := fun z => ‖g z‖ * B)
  · intro p
    have he : Continuous (fun z : ℝ => f (p.2 + q.{uBase} (scale p.1 * z))) := by
      apply hf.comp
      exact continuous_const.add (q_cont.comp (continuous_const.mul continuous_id))
    exact g_int.aestronglyMeasurable.smul he.aestronglyMeasurable
  · intro p
    exact ae_of_all _ (fun z => (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _)))
  · exact g_int.norm.mul_const B
  · filter_upwards with z
    have hscale : Continuous scale := by unfold scale; fun_prop
    have hz : Continuous (fun a : ℝ × C.{uBase} => a.2 + q.{uBase} (scale a.1 * z)) :=
      continuous_snd.add (q_cont.comp ((hscale.comp continuous_fst).mul continuous_const))
    exact continuous_const.smul (hf.comp hz)

private theorem U_zero (f : C.{uBase} → F) : U f 0 = f := by
  ext x
  change (∫ z, g z • f (x + q.{uBase} (scale 0 * z))) = f x
  simp only [scale, mul_zero, Real.sqrt_zero, zero_mul, q_zero, add_zero]
  have he := ((ContinuousLinearMap.lsmul (E := F) ℝ ℝ).flip (f x)).integral_comp_comm g_int
  rw [g_integral] at he
  exact he.trans (one_smul ℝ _)

private theorem U_spatial_lift {f : C.{uBase} → F} (hf : ContMDiff J 𝓘(ℝ, F) 1 f)
    (t r : ℝ) : HasDerivAt (U f t ∘ q) (U (d f) t (q.{uBase} r)) r := by
  have hdf := (d_smooth (k := 0) hf).continuous
  obtain ⟨B, hB, hbound⟩ := continuous_bound hdf
  let shift (z : ℝ) := scale t * z
  let A (r z : ℝ) := g z • f (q.{uBase} (r + shift z))
  let A' (r z : ℝ) := g z • d f (q.{uBase} (r + shift z))
  have hder (r z : ℝ) : HasDerivAt (fun y => A y z) (A' r z) r := by
    have hh := d_on_lift (r := r + shift z) (hf.mdifferentiableAt (by simp))
    have hshift : HasDerivAt (fun y : ℝ => y + shift z) 1 r := (hasDerivAt_id r).add_const _
    change HasDerivAt (g z • ((f ∘ q) ∘ (fun y : ℝ => y + shift z))) (g z • d f (q.{uBase} (r + shift z))) r
    simpa only [one_smul] using (hh.scomp r hshift).const_smul (g z)
  have hmeas (r : ℝ) : AEStronglyMeasurable (A r) volume :=
    g_int.aestronglyMeasurable.smul (hf.continuous.comp (q_cont.comp (continuous_const.add
      (continuous_const.mul continuous_id)))).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (A' r) volume :=
    g_int.aestronglyMeasurable.smul (hdf.comp (q_cont.comp (continuous_const.add
      (continuous_const.mul continuous_id)))).aestronglyMeasurable
  obtain ⟨D, _, hD⟩ := continuous_bound hf.continuous
  have hi : Integrable (A r) := g_smul_integrable g_int
    (hf.continuous.comp (q_cont.comp (continuous_const.add (continuous_const.mul continuous_id))))
    (fun z => hD _)
  have hbound' : ∀ᵐ z : ℝ ∂volume, ∀ y ∈ (univ : Set ℝ), ‖A' y z‖ ≤ ‖g z‖ * B :=
    ae_of_all _ (fun z y _ => (norm_smul _ _).trans_le
      (mul_le_mul_of_nonneg_left (hbound _) (norm_nonneg _)))
  have hs := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := univ)
    univ_mem (Eventually.of_forall hmeas) hi hmeas' hbound' (g_int.norm.mul_const B)
    (ae_of_all _ fun z y _ => hder y z)).2
  simpa [A, A', U, Function.comp_def, q_add] using hs

private theorem U_smooth {f : C.{uBase} → F} {k : ℕ} (hf : ContMDiff J 𝓘(ℝ, F) k f) (t : ℝ) :
    ContMDiff J 𝓘(ℝ, F) k (U f t) := by
  induction k generalizing f with
  | zero =>
    change ContMDiff J 𝓘(ℝ, F) 0 (U f t)
    rw [contMDiff_zero_iff]
    exact (U_cont hf.continuous).comp (continuous_const.prodMk continuous_id)
  | succ k ih =>
    apply smooth_lift_iff.mpr
    change ContDiff ℝ ((k : ℕ∞ω) + 1) (U f t ∘ q)
    rw [contDiff_succ_iff_deriv]
    have hd := U_spatial_lift (hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))) t
    refine ⟨fun r => (hd r).differentiableAt, by simp, ?_⟩
    have he : deriv (U f t ∘ q) = U (d f) t ∘ q.{uBase} := funext fun r => (hd r).deriv
    rw [he]
    exact smooth_lift_iff.mp (ih (d_smooth (k := (k : ℕ∞ω)) hf))

private theorem U_d {f : C.{uBase} → F} (hf : ContMDiff J 𝓘(ℝ, F) 1 f) (t : ℝ) :
    d (U f t) = U (d f) t := by
  funext x
  obtain ⟨r, rfl⟩ := q_surj x
  exact (d_on_lift ((U_smooth (k := 1) hf t).mdifferentiableAt (by simp))).unique
    (U_spatial_lift hf t r)

private theorem g_deriv (z : ℝ) : HasDerivAt g (-2 * (z * g z)) z := by
  have h : HasDerivAt g ((Real.sqrt Real.pi)⁻¹ * (Real.exp (-z ^ 2) * -(2 * z ^ (2 - 1)))) z :=
    (((hasDerivAt_pow 2 z).neg.exp).const_mul (Real.sqrt Real.pi)⁻¹)
  have he : (Real.sqrt Real.pi)⁻¹ * (Real.exp (-z ^ 2) * -(2 * z ^ (2 - 1))) =
      -2 * (z * g z) := by unfold g; norm_num; ring
  rwa [he] at h

private theorem scale_deriv {t : ℝ} (ht : 0 < t) : HasDerivAt scale (2 / scale t) t := by
  have h : HasDerivAt scale (4 * 1 / (2 * scale t)) t :=
    (((hasDerivAt_id t).const_mul 4).sqrt (by simpa using (show 4 * t ≠ 0 by positivity)))
  convert h using 1
  have hs : scale t ≠ 0 := by unfold scale; positivity
  field_simp [hs] <;> ring

private theorem U_time {f : C.{uBase} → F} (hf : ContMDiff J 𝓘(ℝ, F) 2 f) {t : ℝ} (ht : 0 < t)
    (x : C.{uBase}) : HasDerivAt (fun s => U f s x) (U (d (d f)) t x) t := by
  obtain ⟨r, rfl⟩ := q_surj x
  have h1 : ContMDiff J 𝓘(ℝ, F) 1 (d f) := d_smooth (k := 1) hf
  have h2 : Continuous (d (d f)) := (d_smooth (k := 0) h1).continuous
  obtain ⟨B, hB, hB'⟩ := continuous_bound h1.continuous
  obtain ⟨D, _, hD⟩ := continuous_bound h2
  obtain ⟨A, _, hA⟩ := continuous_bound hf.continuous
  let v (s z : ℝ) : ℝ := r + scale s * z
  let F' (s z : ℝ) : F := (2 / scale s * (z * g z)) • d f (q.{uBase} (v s z))
  have hvc (s : ℝ) : Continuous (fun z => q.{uBase} (v s z)) :=
    q_cont.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hd (s : ℝ) (hs : 0 < s) (z : ℝ) :
      HasDerivAt (fun a => g z • f (q.{uBase} (v a z))) (F' s z) s := by
    have hv : HasDerivAt (fun a => v a z) (2 / scale s * z) s :=
      (((scale_deriv hs).mul_const z).const_add r)
    have hh := (d_on_lift (r := v s z) (hf.mdifferentiableAt (by simp))).scomp s hv
    have he : g z * (2 / scale s * z) = 2 / scale s * (z * g z) := by ring
    change HasDerivAt (g z • ((f ∘ q) ∘ (fun a => v a z)))
      ((2 / scale s * (z * g z)) • d f (q.{uBase} (v s z))) s
    simpa only [smul_smul, he] using hh.const_smul (g z)
  have hs : Ioi (t / 2) ∈ 𝓝 t := Ioi_mem_nhds (by linarith)
  have ha (s : ℝ) (hs : t / 2 < s) : 2 / scale s ≤ 2 / scale (t / 2) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by unfold scale; positivity)
    exact Real.sqrt_le_sqrt (by linarith)
  have hi : Integrable (fun z => g z • f (q.{uBase} (v t z))) :=
    g_smul_integrable g_int (hf.continuous.comp (hvc t)) (fun z => hA _)
  have hdom : ∀ᵐ z : ℝ ∂volume, ∀ s ∈ Ioi (t / 2),
      ‖F' s z‖ ≤ ‖z * g z‖ * (2 / scale (t / 2) * B) := by
    filter_upwards with z s hs
    have hpos : 0 ≤ 2 / scale s := by unfold scale; positivity
    dsimp only [F']
    rw [norm_smul, norm_mul, Real.norm_of_nonneg hpos, ← mul_assoc, mul_comm (2 / scale s), mul_assoc]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ha s hs) (hB' _) (norm_nonneg _) (div_nonneg (by norm_num) (Real.sqrt_nonneg _)))
      (norm_nonneg _)
  have hF := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Eventually.of_forall fun s => g_int.aestronglyMeasurable.smul
      (hf.continuous.comp (hvc s)).aestronglyMeasurable) hi
    ((zg_int.const_mul (2 / scale t)).aestronglyMeasurable.smul
      (h1.continuous.comp (hvc t)).aestronglyMeasurable) hdom
    (zg_int.norm.mul_const _) (ae_of_all _ fun z s hs => hd s (by linarith [show t / 2 < s from hs]) z)).2
  have hspace (z : ℝ) : HasDerivAt (fun w => d f (q.{uBase} (v t w)))
      (scale t • d (d f) (q.{uBase} (v t z))) z := by
    have hh := d_on_lift (r := v t z) (h1.mdifferentiableAt (by simp))
    have hv : HasDerivAt (v t) (scale t) z := by
      have h : HasDerivAt (fun x : ℝ => r + x * scale t) (1 * scale t) z :=
        ((hasDerivAt_id z).mul_const (scale t)).const_add r
      simpa only [v, one_mul, mul_one, mul_comm _ (scale t)] using h
    exact hh.scomp z hv
  have hparts := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := ContinuousLinearMap.lsmul (E := F) ℝ ℝ) (u := g) (v := fun z => d f (q.{uBase} (v t z)))
    (u' := fun z => -2 * (z * g z)) (v' := fun z => scale t • d (d f) (q.{uBase} (v t z)))
    (fun z _ => g_deriv z) (fun z _ => hspace z)
    (g_smul_integrable g_int (continuous_const.smul (h2.comp (hvc t))) (B := ‖scale t‖ * D)
      (fun z => (norm_smul _ _).trans_le (mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _))))
    (g_smul_integrable (zg_int.const_mul (-2)) (h1.continuous.comp (hvc t)) (fun z => hB' _))
    (g_smul_integrable g_int (h1.continuous.comp (hvc t)) (fun z => hB' _))
  have hscale : scale t ≠ 0 := by unfold scale; positivity
  have hl : (∫ z : ℝ, g z • (scale t • d (d f) (q.{uBase} (v t z)))) =
      scale t • ∫ z : ℝ, g z • d (d f) (q.{uBase} (v t z)) := by
    rw [← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun z => smul_comm (g z) (scale t) _)
  have hr : -(∫ z : ℝ, (-2 * (z * g z)) • d f (q.{uBase} (v t z))) =
      (2 : ℝ) • ∫ z : ℝ, (z * g z) • d f (q.{uBase} (v t z)) := by
    simp only [neg_mul, neg_smul, integral_neg, neg_neg]
    simp only [mul_smul (2 : ℝ), integral_smul]
  change (∫ z : ℝ, g z • (scale t • d (d f) (q.{uBase} (v t z)))) =
    -(∫ z : ℝ, (-2 * (z * g z)) • d f (q.{uBase} (v t z))) at hparts
  rw [hl, hr] at hparts
  have hEq : (∫ z, F' t z) = ∫ z, g z • d (d f) (q.{uBase} (v t z)) := by
    have hh := congrArg (fun w : F => (scale t)⁻¹ • w) hparts
    simp only [smul_smul, inv_mul_cancel₀ hscale, one_smul] at hh
    simp only [F', mul_smul, integral_smul, div_eq_mul_inv]
    rw [smul_comm (2 : ℝ) (scale t)⁻¹]
    simpa only [mul_smul] using hh.symm
  rw [hEq] at hF
  simpa [U, v, q_add] using hF

end Heat

private def G (t z : ℝ) : ℝ :=
  (scale t)⁻¹ * (Real.sqrt Real.pi)⁻¹ * Real.exp (-(scale t)⁻¹ ^ 2 * z ^ 2)

private theorem G_pos {t : ℝ} (ht : 0 < t) (z : ℝ) : 0 < G t z := by
  unfold G scale
  positivity

private theorem G_cont (t : ℝ) : Continuous (G t) := by unfold G; fun_prop

private theorem G_int {t : ℝ} (ht : 0 < t) : Integrable (G t) := by
  have h : 0 < (scale t)⁻¹ ^ 2 := by unfold scale; positivity
  exact (integrable_exp_neg_mul_sq h).const_mul _

private theorem G_decay {t : ℝ} (ht : 0 < t) :
    Asymptotics.IsBigO (cocompact ℝ) (G t) (fun x : ℝ => |x| ^ (-2 : ℝ)) := by
  let b : ℝ := (scale t)⁻¹ ^ 2
  have hb : 0 < b := by unfold b scale; positivity
  have h := (isLittleO_exp_neg_mul_sq_cocompact (a := (b : ℂ)) (by simpa using hb) (-2)).isBigO
  have h' := h.norm_left.const_mul_left ((scale t)⁻¹ * (Real.sqrt Real.pi)⁻¹)
  unfold G
  simpa only [Complex.norm_exp, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    Complex.ofReal_re, b] using h'

private def Z : ℤ ≃ AddSubgroup.zmultiples (1 : ℝ) :=
  Equiv.ofBijective (fun n => ⟨(n : ℝ), AddSubgroup.mem_zmultiples_iff.mpr ⟨n, by simp⟩⟩) (by
    constructor
    · intro m n h
      exact Int.cast_injective (congrArg Subtype.val h)
    · intro z
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp z.property
      exact ⟨n, Subtype.ext (by simpa using hn)⟩)

private def Zop : ℤ ≃ (AddSubgroup.zmultiples (1 : ℝ)).op :=
  Z.trans (AddOpposite.opEquiv.subtypeEquiv fun _ => Iff.rfl)

private theorem Zop_vadd (n : ℤ) (r : ℝ) : Zop n +ᵥ r = r + (n : ℝ) := rfl

private def circG (t : ℝ) : C₀ → ℝ := QuotientAddGroup.automorphize (G t)
private def p₀ (t : ℝ) (x y : C₀) : ℝ := circG t (y - x)

private theorem circG_lift (t r : ℝ) : circG t (q₀ r) = ∑' n : ℤ, G t (r + n) := by
  unfold circG QuotientAddGroup.automorphize AddAction.automorphize q₀
  change (∑' a : (AddSubgroup.zmultiples (1 : ℝ)).op, G t (a +ᵥ r)) = _
  rw [← Zop.tsum_eq]
  simp only [Function.comp_apply, Zop_vadd]

private def periodTerms (t : ℝ) (n : ℤ) : C(ℝ, ℝ) :=
  (⟨G t, G_cont t⟩ : C(ℝ, ℝ)).comp (ContinuousMap.addRight n)

private theorem period_summable {t : ℝ} (ht : 0 < t) : Summable (periodTerms t) := by
  apply ContinuousMap.summable_of_locally_summable_norm
  intro K
  exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((isBigO_norm_restrict_cocompact ⟨_, G_cont t⟩ zero_lt_two (G_decay ht) K).comp_tendsto
      Int.tendsto_coe_cofinite)

private theorem period_summable_at {t : ℝ} (ht : 0 < t) (r : ℝ) :
    Summable (fun n : ℤ => G t (r + n)) :=
  (ContinuousMap.hasSum_apply (period_summable ht).hasSum r).summable

private theorem circG_cont {t : ℝ} (ht : 0 < t) : Continuous (circG t) := by
  apply continuous_coinduced_dom.mpr
  change Continuous (circG t ∘ q₀)
  simp_rw [Function.comp_def, circG_lift, ← show ∀ n : ℤ, ∀ r : ℝ, periodTerms t n r = G t (r + n) from fun _ _ => rfl,
    ContinuousMap.tsum_apply (period_summable ht)]
  exact (∑' n, periodTerms t n).continuous

private theorem p₀_cont {t : ℝ} (ht : 0 < t) (x : C₀) : Continuous (p₀ t x) :=
  (circG_cont ht).comp (continuous_id.sub continuous_const)

private theorem p₀_pos {t : ℝ} (ht : 0 < t) (x y : C₀) : 0 < p₀ t x y := by
  obtain ⟨r, hr⟩ := (QuotientAddGroup.mk_surjective : Surjective q₀) (y - x)
  change q₀ r = y - x at hr
  rw [p₀, ← hr, circG_lift]
  exact (period_summable_at ht r).tsum_pos (fun _ => (G_pos ht _).le) 0 (G_pos ht _)

private theorem U₀_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : C₀ → F} (hf : Continuous f) {t : ℝ} (ht : 0 < t) (x : C₀) :
    (∫ z : ℝ, g z • f (x + q₀ (scale t * z))) = ∫ y, p₀ t x y • f y := by
  let k (z : ℝ) : F := G t z • f (x + q₀ z)
  obtain ⟨B, _, hB⟩ := continuous_bound hf
  have hk : Integrable k := g_smul_integrable (G_int ht)
    (hf.comp (continuous_const.add (AddCircle.continuous_mk' 1 : Continuous q₀))) (fun z => hB _)
  have hs : 0 < scale t := by unfold scale; positivity
  have hG (z : ℝ) : scale t * G t (scale t * z) = g z := by
    unfold G g
    have he : -(scale t)⁻¹ ^ 2 * (scale t * z) ^ 2 = -z ^ 2 := by field_simp <;> ring
    rw [he, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  have hauto : QuotientAddGroup.automorphize k = (fun y : C₀ => circG t y • f (x + y)) := by
    funext y
    obtain ⟨r, rfl⟩ := (QuotientAddGroup.mk_surjective : Surjective q₀) y
    unfold QuotientAddGroup.automorphize AddAction.automorphize
    change (∑' a : (AddSubgroup.zmultiples (1 : ℝ)).op, k (a +ᵥ r)) = _
    change (∑' a : (AddSubgroup.zmultiples (1 : ℝ)).op, k (a +ᵥ r)) =
      circG t (q₀ r) • f (x + q₀ r)
    rw [← Zop.tsum_eq, circG_lift]
    simp only [k, Zop_vadd]
    have he (n : ℤ) : q₀ (r + (n : ℝ)) = q₀ r := by
      change ((r + (n : ℝ) : ℝ) : C₀) = (r : C₀)
      simp
    simp only [he]
    exact ((ContinuousLinearMap.lsmul (E := F) ℝ ℝ).flip (f (x + q₀ r))).hasSum
      (period_summable_at ht r).hasSum |>.tsum_eq
  have hvol : Measure.map (QuotientAddGroup.mk : ℝ → C₀) (volume.restrict (Ioc 0 (0 + 1))) = volume :=
    (AddCircle.measurePreserving_mk 1 0).map_eq
  have hautoCont : Continuous (QuotientAddGroup.automorphize k : C₀ → F) := by
    rw [hauto]
    exact (circG_cont ht).smul (hf.comp (continuous_const.add continuous_id))
  have hfold := QuotientAddGroup.integral_eq_integral_automorphize
    (isAddFundamentalDomain_Ioc' (show (0 : ℝ) < 1 by norm_num) 0) hk hautoCont.aestronglyMeasurable
  rw [hvol, hauto] at hfold
  calc
    (∫ z : ℝ, g z • f (x + q₀ (scale t * z))) = scale t • ∫ z : ℝ, k (scale t * z) := by
      rw [← integral_smul]
      congr 1
      funext z
      change _ = scale t • (G t (scale t * z) • _)
      rw [smul_smul, hG]
    _ = ∫ z : ℝ, k z := by
      rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hs), smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    _ = ∫ y : C₀, circG t y • f (x + y) := hfold
    _ = ∫ y : C₀, p₀ t x y • f y := by
      simpa only [p₀, add_sub_cancel_left] using
        (integral_add_left_eq_self (μ := (volume : Measure C₀)) (fun y => p₀ t x y • f y) x)

private def p (t : ℝ) (x y : C.{uBase}) : ℝ := p₀ t x.down y.down

private theorem p_cont {t : ℝ} (ht : 0 < t) (x : C.{uBase}) : Continuous (p t x) :=
  (p₀_cont ht x.down).comp continuous_uliftDown

private theorem p_pos {t : ℝ} (ht : 0 < t) (x y : C.{uBase}) : 0 < p t x y := p₀_pos ht x.down y.down

private theorem U_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : C.{uBase} → F} (hf : Continuous f) {t : ℝ} (ht : 0 < t) (x : C.{uBase}) :
    U f t x = ∫ y, p t x y • f y ∂μ := by
  rw [← up_preserving.integral_comp (MeasurableEquiv.ulift.symm : C₀ ≃ᵐ C.{uBase}).measurableEmbedding
    (g := fun y => p t x y • f y)]
  exact U₀_integral (hf.comp continuous_uliftUp) ht x.down

private theorem scalar_kernel : IsScalarHeatKernel (n := 1) (μ : Measure C.{uBase}) (scalarOperator D.{uBase}) p := by
  refine ⟨fun _ ht x => p_cont ht x, ?_⟩
  intro f hf
  have hf2 : ContMDiff J R 2 f := hf.of_le (by decide)
  refine ⟨U f, (U_cont hf.continuous).continuousOn, U_zero f, fun t ht => ⟨U_smooth (k := 2) hf2 t, ?_⟩⟩
  intro x
  have he : d (d (U f t)) = U (d (d f)) t := by
    rw [U_d (hf2.of_le (by decide)), U_d (d_smooth (k := 1) hf2)]
  refine ⟨?_, ((p_cont ht x).mul hf.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), ?_⟩
  · rw [scalar_flat _ (U_smooth (k := 2) hf2 t), neg_neg, he]
    exact U_time hf2 ht x
  · simpa only [smul_eq_mul] using U_integral hf.continuous ht x

private abbrev W : Type uFiber := ULift.{uFiber} ℂ
private abbrev F₁ : Type uModel := ULift.{uModel} ℂ
private abbrev B (_ : C.{uBase}) := W.{uFiber}
private abbrev CI := 𝓘(ℝ, W.{uFiber})

local instance liftInner : InnerProductSpace ℝ W.{uFiber} where
  __ := (inferInstance : NormedSpace ℝ W.{uFiber})
  inner x y := inner ℝ x.down y.down
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm (𝕜 := ℝ) x.down y.down
  add_left x y z := InnerProductSpace.add_left (𝕜 := ℝ) x.down y.down z.down
  smul_left x y r := InnerProductSpace.smul_left (𝕜 := ℝ) x.down y.down r

local instance liftFinite : FiniteDimensional ℝ F₁.{uModel} :=
  (LinearIsometryEquiv.ulift ℝ ℂ : F₁.{uModel} ≃ₗᵢ[ℝ] ℂ).symm.toLinearEquiv.finiteDimensional

private def modelIso : W.{uFiber} ≃ₗᵢ[ℝ] F₁.{uModel} :=
  (LinearIsometryEquiv.ulift ℝ ℂ : W.{uFiber} ≃ₗᵢ[ℝ] ℂ).trans
    (LinearIsometryEquiv.ulift ℝ ℂ : F₁.{uModel} ≃ₗᵢ[ℝ] ℂ).symm

private def mixedEquiv : TotalSpace F₁.{uModel} B.{uBase, uFiber} ≃ C.{uBase} × W.{uFiber} where
  toFun z := (z.proj, z.snd)
  invFun z := ⟨z.1, z.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

local instance mixedTopology : TopologicalSpace (TotalSpace F₁.{uModel} B.{uBase, uFiber}) :=
  TopologicalSpace.induced mixedEquiv inferInstance

private def mixedHomeo : TotalSpace F₁.{uModel} B.{uBase, uFiber} ≃ₜ C.{uBase} × W.{uFiber} :=
  mixedEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

private def mixedTriv : Trivialization F₁.{uModel} (π F₁.{uModel} B.{uBase, uFiber}) where
  toOpenPartialHomeomorph := (mixedHomeo.trans
    ((Homeomorph.refl C.{uBase}).prodCongr modelIso.toHomeomorph)).toOpenPartialHomeomorph
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := rfl
  target_eq := univ_prod_univ.symm
  proj_toFun _ _ := rfl

local instance mixedBundle : FiberBundle F₁.{uModel} B.{uBase, uFiber} where
  trivializationAtlas' := {mixedTriv}
  trivializationAt' _ := mixedTriv
  mem_baseSet_trivializationAt' := mem_univ
  trivialization_mem_atlas' _ := mem_singleton _
  totalSpaceMk_isInducing' _ := mixedHomeo.symm.isInducing.comp (isInducing_const_prod.2 .id)

local instance mixedLinear : mixedTriv.IsLinear ℝ where
  linear _ _ := ⟨fun u v => modelIso.map_add u v, fun a u => modelIso.map_smul a u⟩

private theorem mixedCoordChange (x : C.{uBase}) :
    (mixedTriv : Trivialization F₁.{uModel} (π F₁.{uModel} B.{uBase, uFiber})).coordChangeL
      ℝ mixedTriv x = ContinuousLinearEquiv.refl ℝ F₁.{uModel} := by
  apply ContinuousLinearEquiv.ext
  funext z
  rw [Trivialization.coordChangeL_apply' _ _ ⟨mem_univ _, mem_univ _⟩]
  change modelIso.{uModel, uFiber} (modelIso.{uModel, uFiber}.symm z) = z
  exact modelIso.{uModel, uFiber}.apply_symm_apply z

local instance mixedVector : VectorBundle ℝ F₁.{uModel} B.{uBase, uFiber} where
  trivialization_linear' e he := by
    have he' : e = mixedTriv := he.out
    subst e
    infer_instance
  continuousOn_coordChange' e e' he he' := by
    have he₁ : e = mixedTriv := he.out
    have he₂ : e' = mixedTriv := he'.out
    subst e
    subst e'
    simp only [mixedCoordChange]
    exact continuous_const.continuousOn

local instance mixedSmooth {k : ℕ∞ω} : ContMDiffVectorBundle k F₁.{uModel} B.{uBase, uFiber} J where
  contMDiffOn_coordChangeL e e' he he' := by
    have he₁ : e = mixedTriv := he.out
    have he₂ : e' = mixedTriv := he'.out
    subst e
    subst e'
    simp only [mixedCoordChange]
    exact contMDiffOn_const

private theorem mixedCoord (a y : C.{uBase}) :
    (trivializationAt F₁.{uModel} B.{uBase, uFiber} a).continuousLinearMapAt ℝ y = modelIso.toContinuousLinearEquiv := by
  ext z
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (mem_univ _) z]
  rfl

private theorem mixedSymm (a y : C.{uBase}) :
    (trivializationAt F₁.{uModel} B.{uBase, uFiber} a).symmL ℝ y = modelIso.symm.toContinuousLinearEquiv := by
  apply ContinuousLinearMap.ext
  intro z
  rw [Trivialization.symmL_apply _ (mem_univ _)]
  change mixedTriv.symm y z = _
  unfold Trivialization.symm Pretrivialization.symm
  have hy : y ∈ (mixedTriv : Trivialization F₁.{uModel} (π F₁.{uModel} B.{uBase, uFiber})).toPretrivialization.baseSet := mem_univ _
  rw [dif_pos hy]
  rfl

local instance mixedMetric : IsContMDiffRiemannianBundle J ∞ F₁.{uModel} B.{uBase, uFiber} := by
  let A : W.{uFiber} →L[ℝ] W.{uFiber} →L[ℝ] ℝ := innerSL ℝ (E := W.{uFiber})
  refine ⟨fun _ => A, ?_, fun _ _ _ => rfl⟩
  intro x
  erw [contMDiffAt_section]
  let L : F₁.{uModel} →L[ℝ] F₁.{uModel} →L[ℝ] ℝ := innerSL ℝ (E := F₁.{uModel})
  apply (contMDiffAt_const (c := L)).congr_of_eventuallyEq
  filter_upwards with y
  ext z v
  have hy : y ∈ (trivializationAt (F₁.{uModel} →L[ℝ] ℝ) (fun b : C.{uBase} => B.{uBase, uFiber} b →L[ℝ] ℝ) x).baseSet :=
    ⟨mem_univ _, mem_univ _⟩
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, mixedSymm,
    Trivialization.coe_linearMapAt_of_mem _ hy, L]
  rfl

private def w (x : C.{uBase}) : ℝ := 2 + (fourier 1 x.down).re

private theorem w_pos (x : C.{uBase}) : 0 < w x := by
  have h := Complex.abs_re_le_norm (fourier 1 x.down)
  have he : ‖fourier 1 x.down‖ = 1 := Circle.norm_coe _
  rw [he] at h
  have := (abs_le.mp h).1
  unfold w
  linarith

private theorem w_lift (r : ℝ) : w (q.{uBase} r) = 2 + Real.cos (2 * Real.pi * r) := by
  change 2 + (fourier 1 (q₀ r)).re = _
  unfold q₀
  rw [fourier_coe_apply, Complex.exp_re]
  norm_num [Complex.mul_im]

private theorem w_smooth : ContMDiff J R ∞ w := by
  apply smooth_lift_iff.mpr
  simp_rw [Function.comp_def, w_lift]
  fun_prop

private theorem w_zero : w (q.{uBase} 0) = 3 := by norm_num [w_lift]

private theorem w_half : w (q.{uBase} (1 / 2)) = 1 := by
  rw [w_lift, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
  norm_num

private theorem w_inv_smooth : ContMDiff J R ∞ (fun x => (w x)⁻¹) :=
  w_smooth.inv₀ (fun x => (w_pos x).ne')

private theorem trivial_smooth {k : ℕ∞ω} (s : C.{uBase} → W.{uFiber}) :
    ContMDiff J (J.prod 𝓘(ℝ, F₁.{uModel})) k (fun x => TotalSpace.mk' F₁.{uModel} (E := B.{uBase, uFiber}) x (s x)) ↔
    ContMDiff J CI k s := by
  apply forall_congr' fun x => ?_
  erw [contMDiffAt_section]
  change ContMDiffAt J 𝓘(ℝ, F₁.{uModel}) k (fun y => modelIso (s y)) x ↔ _
  constructor
  · intro hs
    have hh := modelIso.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp x hs
    have hcomp : (fun y : C.{uBase} => modelIso.{uModel, uFiber}.symm (modelIso.{uModel, uFiber} (s y))) = s :=
      funext fun y => modelIso.{uModel, uFiber}.symm_apply_apply (s y)
    rw [← hcomp]
    exact hh
  · intro hs
    exact modelIso.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt.comp x hs

private theorem trivial_mdifferentiable {s : C.{uBase} → W.{uFiber}} {x : C.{uBase}}
    (hs : MDifferentiableAt J (J.prod 𝓘(ℝ, F₁.{uModel})) (fun y => TotalSpace.mk' F₁.{uModel} (E := B.{uBase, uFiber}) y (s y)) x) :
    MDifferentiableAt J CI s x := by
  have he := ((mdifferentiableAt_totalSpace J (fun y => TotalSpace.mk' F₁.{uModel} (E := B.{uBase, uFiber}) y (s y))).mp hs).2
  change MDifferentiableAt J 𝓘(ℝ, F₁.{uModel}) (fun y => modelIso (s y)) x at he
  have hh := modelIso.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.comp x he
  have hcomp : (fun y : C.{uBase} => modelIso.{uModel, uFiber}.symm (modelIso.{uModel, uFiber} (s y))) = s :=
    funext fun y => modelIso.{uModel, uFiber}.symm_apply_apply (s y)
  rw [← hcomp]
  exact hh

private theorem hom_trivial_smooth {k : ℕ∞ω} (s : C.{uBase} → H →L[ℝ] W.{uFiber})
    (hs : ContMDiff J 𝓘(ℝ, H →L[ℝ] W.{uFiber}) k s) :
    ContMDiff J (J.prod 𝓘(ℝ, H →L[ℝ] F₁.{uModel})) k
      (fun x => TotalSpace.mk' (H →L[ℝ] F₁.{uModel}) (E := fun y => T.{uBase} y →L[ℝ] B.{uBase, uFiber} y) x (s x)) := by
  intro x
  erw [contMDiffAt_section]
  have hh := (ContinuousLinearMap.compL ℝ H W.{uFiber} F₁.{uModel}
    modelIso.toContinuousLinearEquiv.toContinuousLinearMap).contDiff.contMDiff.contMDiffAt.comp x hs.contMDiffAt
  apply hh.congr_of_eventuallyEq
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
  ext v
  simp [Function.comp_def, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    tangent_symm x y hy, mixedCoord] <;> rfl

private def gauge (f : C.{uBase} → W.{uFiber}) (x : C.{uBase}) : W.{uFiber} := w x • f x
private def ungauge (f : C.{uBase} → W.{uFiber}) (x : C.{uBase}) : W.{uFiber} := (w x)⁻¹ • f x

@[simp] private theorem ungauge_gauge (f : C.{uBase} → W.{uFiber}) : ungauge (gauge f) = f := by
  funext x
  change (w x)⁻¹ • (w x • f x) = f x
  rw [smul_smul, inv_mul_cancel₀ (w_pos x).ne', one_smul]

@[simp] private theorem gauge_ungauge (f : C.{uBase} → W.{uFiber}) : gauge (ungauge f) = f := by
  funext x
  change w x • ((w x)⁻¹ • f x) = f x
  rw [smul_smul, mul_inv_cancel₀ (w_pos x).ne', one_smul]

private theorem gauge_smooth {k : ℕ∞ω} [ENat.LEInfty k] {f : C.{uBase} → W.{uFiber}}
    (hf : ContMDiff J CI k f) : ContMDiff J CI k (gauge f) :=
  (w_smooth.of_le ENat.LEInfty.out).smul hf

private theorem ungauge_smooth {k : ℕ∞ω} [ENat.LEInfty k] {f : C.{uBase} → W.{uFiber}}
    (hf : ContMDiff J CI k f) : ContMDiff J CI k (ungauge f) :=
  (w_inv_smooth.of_le ENat.LEInfty.out).smul hf

private def conn : CovariantDerivative J F₁.{uModel} B.{uBase, uFiber} where
  toFun s x := lin (gauge (d (ungauge s)) x)
  isCovariantDerivativeOnUniv := by
    constructor
    · intro s u x hs hu _
      have hs' : MDifferentiableAt J CI (ungauge s) x :=
        (w_inv_smooth.mdifferentiableAt (by simp)).smul (trivial_mdifferentiable hs)
      have hu' : MDifferentiableAt J CI (ungauge u) x :=
        (w_inv_smooth.mdifferentiableAt (by simp)).smul (trivial_mdifferentiable hu)
      have he : ungauge (s + u) = fun y => ungauge s y + ungauge u y := by
        funext y
        exact smul_add _ _ _
      apply ContinuousLinearMap.ext
      intro v
      change j.symm v • (w x • d (ungauge (s + u)) x) =
        j.symm v • (w x • d (ungauge s) x) + j.symm v • (w x • d (ungauge u) x)
      rw [he, d_add hs' hu', smul_add, smul_add]
    · intro s f x hs hf _
      have hs' : MDifferentiableAt J CI (ungauge s) x :=
        (w_inv_smooth.mdifferentiableAt (by simp)).smul (trivial_mdifferentiable hs)
      have he : ungauge (f • s) = fun y => f y • ungauge s y := by
        funext y
        exact smul_comm ((w y)⁻¹) (f y) (s y)
      apply ContinuousLinearMap.ext
      intro v
      change j.symm v • (w x • d (ungauge (f • s)) x) =
        f x • (j.symm v • (w x • d (ungauge s) x)) + (show ℝ from mfderiv J R f x v) • s x
      erw [he, d_smul hf hs', d_dir, smul_add, smul_add, smul_comm (w x) (f x),
        smul_comm (j.symm v) (f x), smul_comm (w x) (d f x)]
      change _ + j.symm v • (d f x • gauge (ungauge s) x) = _
      rw [gauge_ungauge]
      congr 1
      exact smul_smul _ _ _

private theorem conn_smooth : conn.ContMDiffCovariantDerivative ∞ := by
  apply CovariantDerivative.contMDiffCovariantDerivativeOn_univ_iff.mp
  constructor
  intro s hs
  rw [contMDiffOn_univ] at hs ⊢
  have hs' : ContMDiff J CI ∞ s := (trivial_smooth s).mp hs
  have hd : ContMDiff J CI ∞ (d (ungauge s)) :=
    d_smooth (k := ∞) (by simpa using ungauge_smooth hs')
  exact hom_trivial_smooth _ (lin_smooth (gauge_smooth hd))

private theorem conn_nonmetric : ¬ (conn.{uBase, uModel, uFiber}).IsMetricCompatible := by
  intro hc
  let s : C.{uBase} → W.{uFiber} := gauge (fun _ => 1)
  have hs : ContMDiff J (J.prod 𝓘(ℝ, F₁.{uModel})) ∞ (fun x => TotalSpace.mk' F₁.{uModel} (E := B.{uBase, uFiber}) x (s x)) :=
    (trivial_smooth s).mpr (gauge_smooth contMDiff_const)
  have hparallel (x : C.{uBase}) (v : T.{uBase} x) : conn.{uBase, uModel, uFiber} s x v = 0 := by
    change j.symm v • (w x • d (ungauge (gauge (fun _ => 1))) x) = 0
    rw [ungauge_gauge, d_const, smul_zero, smul_zero]
  have hzero (x : C.{uBase}) : d (fun y => inner ℝ (s y) (s y)) x = 0 := by
    have he := hc.mvfderiv_inner_eq (x := x) (fun y => (show T.{uBase} y from j 1))
      (hs.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
    let v : T.{uBase} x := j 1
    change d (fun y => inner ℝ (s y) (s y)) x =
      inner ℝ (conn.{uBase, uModel, uFiber} s x v) (s x) +
        inner ℝ (s x) (conn.{uBase, uModel, uFiber} s x v) at he
    rw [hparallel, inner_zero_left, inner_zero_right, add_zero] at he
    exact he
  have hd : ∀ r : ℝ, HasDerivAt (fun r => inner ℝ (s (q.{uBase} r)) (s (q.{uBase} r))) 0 r := by
    intro r
    rw [← hzero (q.{uBase} r)]
    exact d_on_lift ((hs.inner_bundle (F := F₁.{uModel}) hs).mdifferentiableAt (by simp))
  have he := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) 0 (1 / 2)
  norm_num [s, gauge, w_zero, w_half, inner_smul_left, inner_smul_right] at he

private def V₀ : W.{uFiber} →L[ℝ] W.{uFiber} :=
  ((Complex.imCLM.comp (LinearIsometryEquiv.ulift ℝ ℂ : W.{uFiber} ≃ₗᵢ[ℝ] ℂ).toContinuousLinearEquiv.toContinuousLinearMap).smulRight 1)

private def iW : W.{uFiber} := ULift.up Complex.I
private def V (x : C.{uBase}) : B.{uBase, uFiber} x →L[ℝ] B.{uBase, uFiber} x := V₀.{uFiber}

@[simp] private theorem V_one : V₀.{uFiber} 1 = 0 := by
  apply ULift.down_injective
  change (1 : ℂ).im • (1 : ℂ) = 0
  simp
@[simp] private theorem V_I : V₀.{uFiber} iW.{uFiber} = 1 := by
  apply ULift.down_injective
  change Complex.I.im • (1 : ℂ) = 1
  simp
@[simp] private theorem V_V (z : W.{uFiber}) : V₀.{uFiber} (V₀.{uFiber} z) = 0 := by
  change V₀.{uFiber} (z.down.im • (1 : W.{uFiber})) = 0
  rw [map_smul, V_one, smul_zero]

private theorem V_smooth : SmoothPotential (n := 1) (F := F₁.{uModel}) (E := B.{uBase, uFiber}) V.{uBase, uFiber} := by
  intro a
  let Vmodel : F₁.{uModel} →L[ℝ] F₁.{uModel} := modelIso.toContinuousLinearEquiv.toContinuousLinearMap ∘L V₀.{uFiber} ∘L modelIso.symm.toContinuousLinearEquiv.toContinuousLinearMap
  apply (contMDiff_const (c := Vmodel)).contMDiffOn.congr
  intro x hx
  ext z
  rw [mixedCoord, mixedSymm]
  rfl

private theorem V_nonsymm : ¬ ∀ (x : C.{uBase}) (u v : B.{uBase, uFiber} x), inner ℝ (V.{uBase, uFiber} x u) v = inner ℝ u (V.{uBase, uFiber} x v) := by
  intro h
  have he := h (q.{uBase} 0) iW.{uFiber} 1
  change inner ℝ (V₀.{uFiber} iW.{uFiber}) (1 : W.{uFiber}) = inner ℝ iW.{uFiber} (V₀.{uFiber} 1) at he
  norm_num at he

private theorem bundle_flat {f : C.{uBase} → W.{uFiber}} (hf : ContMDiff J CI 2 f) (x : C.{uBase}) :
    bundleOperator D.{uBase} conn.{uBase, uModel, uFiber} V.{uBase, uFiber} (gauge f) x = -(w x • d (d f) x) + w x • V₀.{uFiber} (f x) := by
  classical
  unfold bundleOperator
  dsimp only
  rw [show V.{uBase, uFiber} x ((gauge f) x) = w x • V₀.{uFiber} (f x) by exact V₀.map_smul _ _]
  congr 2
  calc
    _ = ∑ _i : Fin (Module.finrank ℝ (T.{uBase} x)), w x • d (d f) x := by
      apply Finset.sum_congr rfl
      intro i _
      let v := stdOrthonormalBasis ℝ (T.{uBase} x) i
      let a := j.symm (show H from v)
      let X := FiberBundle.extend H v
      change conn.{uBase, uModel, uFiber} (fun z => conn.{uBase, uModel, uFiber} (gauge f) z (X z)) x (X x) - conn.{uBase, uModel, uFiber} (gauge f) x (D.{uBase} X x (X x)) = _
      have hX : X x = v := FiberBundle.extend_apply_self H v
      rw [D_extend v, zero_apply, map_zero, sub_zero, hX]
      have he : ungauge (fun z => (conn.{uBase, uModel, uFiber} : CovariantDerivative J F₁.{uModel} B.{uBase, uFiber}) (gauge f) z (X z)) =ᶠ[𝓝 x] fun z => a • d f z := by
        filter_upwards [extend_flat v] with y hy
        change (w y)⁻¹ • (j.symm (X y) • (w y • d (ungauge (gauge f)) y)) = _
        rw [ungauge_gauge, smul_comm (w y)⁻¹, smul_smul ((w y)⁻¹) (w y),
          inv_mul_cancel₀ (w_pos y).ne', one_smul]
        exact congrArg (fun z : H => j.symm z • d f y) hy
      change a • (w x • d (ungauge (fun z => conn.{uBase, uModel, uFiber} (gauge f) z (X z))) x) = _
      rw [d_eq he, d_const_smul a ((d_smooth (k := 1) hf).mdifferentiableAt (by simp)),
        smul_comm (w x) a, smul_smul]
      rw [← sq, show a ^ 2 = 1 from basis_one x i, one_smul]
    _ = _ := by simp [finrank_flat]

private def N (t : ℝ) : W.{uFiber} →L[ℝ] W.{uFiber} := ContinuousLinearMap.id ℝ W.{uFiber} - t • V₀.{uFiber}
private def K (t : ℝ) (x y : C.{uBase}) : B.{uBase, uFiber} y →L[ℝ] B.{uBase, uFiber} x := ((w x * (w y)⁻¹) * p t x y) • N.{uFiber} t

private theorem N_deriv {f : ℝ → W.{uFiber}} {f' : W.{uFiber}} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u => N.{uFiber} u (f u)) (N.{uFiber} t f' - V₀.{uFiber} (f t)) t := by
  have hv : HasDerivAt (fun u => V₀.{uFiber} (f u)) (V₀.{uFiber} f') t := V₀.hasFDerivAt.comp_hasDerivAt t hf
  have hi : HasDerivAt (fun u : ℝ => u) 1 t := hasDerivAt_id t
  have he : HasDerivAt (fun u => f u - u • V₀.{uFiber} (f u))
      (f' - (t • V₀.{uFiber} f' + (1 : ℝ) • V₀.{uFiber} (f t))) t := hf.sub (hi.smul hv)
  have hn : N.{uFiber} t f' - V₀.{uFiber} (f t) = f' - (t • V₀.{uFiber} f' + (1 : ℝ) • V₀.{uFiber} (f t)) := by
    change f' - t • V₀.{uFiber} f' - V₀.{uFiber} (f t) = _
    rw [one_smul, sub_add_eq_sub_sub]
  rw [hn]
  exact he

private theorem bundle_kernel : IsBundleHeatKernel (n := 1) (F := F₁.{uModel}) (E := B.{uBase, uFiber})
    (μ : Measure C.{uBase}) (bundleOperator D.{uBase} conn.{uBase, uModel, uFiber} V.{uBase, uFiber}) K.{uBase, uFiber} := by
  refine ⟨?_, ?_⟩
  · intro t ht x a
    have hscalar : Continuous (fun y : C.{uBase} => (w x * (w y)⁻¹) * p t x y) :=
      (continuous_const.mul w_inv_smooth.continuous).mul (p_cont ht x)
    have hc : Continuous (fun y : C.{uBase} => ((w x * (w y)⁻¹) * p t x y) •
        ((N.{uFiber} t).comp (modelIso.symm.toContinuousLinearEquiv.toContinuousLinearMap : F₁.{uModel} →L[ℝ] W.{uFiber}))) :=
      hscalar.smul continuous_const
    apply hc.continuousOn.congr
    intro y hy
    change (K.{uBase, uFiber} t x y).comp ((trivializationAt F₁.{uModel} B.{uBase, uFiber} a).symmL ℝ y) = _
    rw [mixedSymm]
    rfl
  · intro s hs
    let f := ungauge s
    have hf : ContMDiff J CI 2 f := (ungauge_smooth ((trivial_smooth s).mp hs)).of_le (by decide)
    let v (t : ℝ) : C.{uBase} → W.{uFiber} := fun y => N.{uFiber} t (U f t y)
    have hv (t : ℝ) : ContMDiff J CI 2 (v t) :=
      (N.{uFiber} t).contDiff.contMDiff.comp (U_smooth (k := 2) hf t)
    refine ⟨fun t => gauge (v t), ?_, ?_, fun t ht => ⟨(trivial_smooth _).mpr (gauge_smooth (hv t)), ?_⟩⟩
    · apply Continuous.continuousOn
      change Continuous (mixedHomeo.symm ∘
        fun z : ℝ × C.{uBase} => (z.2, gauge (v z.1) z.2))
      apply mixedHomeo.symm.continuous.comp
      have hU := U_cont hf.continuous
      have hV : Continuous (fun a : ℝ × C.{uBase} => V₀.{uFiber} (U f a.1 a.2)) := V₀.continuous.comp hU
      exact continuous_snd.prodMk ((w_smooth.continuous.comp continuous_snd).smul
        (hU.sub (continuous_fst.smul hV)))
    · change gauge (v 0) = s
      have he : v 0 = f := by ext x; simp [v, U_zero, N]
      rw [he, gauge_ungauge]
    · intro x
      have hK : Continuous (fun y => K.{uBase, uFiber} t x y (s y)) := by
        change Continuous (fun y => ((w x * (w y)⁻¹) * p t x y) • N.{uFiber} t (s y))
        exact (continuous_const.mul w_inv_smooth.continuous |>.mul (p_cont ht x)).smul
          ((N.{uFiber} t).continuous.comp ((trivial_smooth s).mp hs).continuous)
      refine ⟨?_, hK.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
      · rw [bundle_flat (hv t)]
        have hdd : d (d (v t)) x = N.{uFiber} t (U (d (d f)) t x) := by
          have h1 : d (v t) = fun y => N.{uFiber} t (d (U f t) y) := by
            funext y
            exact d_clm (N.{uFiber} t) ((U_smooth (k := 2) hf t).mdifferentiableAt (by simp))
          rw [h1, d_clm (N.{uFiber} t) ((d_smooth (k := 1) (U_smooth (k := 2) hf t)).mdifferentiableAt (by simp)),
            U_d (hf.of_le (by decide)), U_d (d_smooth (k := 1) hf)]
        have hn : V₀.{uFiber} (v t x) = V₀.{uFiber} (U f t x) := by
          change V₀.{uFiber} (U f t x - t • V₀.{uFiber} (U f t x)) = _
          rw [map_sub, map_smul, V_V, smul_zero, sub_zero]
        rw [hdd, hn, neg_add, neg_neg, ← smul_neg, ← smul_add, ← sub_eq_add_neg]
        exact (N_deriv (U_time hf ht x)).const_smul (w x)
      · have hi : Integrable (fun y => p t x y • f y) μ :=
          ((p_cont ht x).smul hf.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        change w x • (N.{uFiber} t (U f t x)) = _
        rw [U_integral hf.continuous ht x, ← (N.{uFiber} t).integral_comp_comm hi, ← integral_smul]
        congr 1
        funext y
        change w x • (N.{uFiber} t (p t x y • ((w y)⁻¹ • s y))) =
          ((w x * (w y)⁻¹) * p t x y) • N.{uFiber} t (s y)
        rw [map_smul, map_smul, smul_smul, smul_smul]
        congr 1
        ring

private theorem no_bound : ¬ ∃ c : ℝ, ∀ t > 0, ∀ x y : C.{uBase}, ‖K.{uBase, uFiber} t x y‖ ≤ Real.exp (c * t) * p t x y := by
  rintro ⟨c, hc⟩
  have hcont : ContinuousAt (fun t : ℝ => Real.exp (c * t)) 0 := by fun_prop
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), Real.exp (c * t) < 3 :=
    hcont.eventually_lt continuousAt_const (by norm_num)
  obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhds_iff.mp hnear
  let t := ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have ht' : Real.exp (c * t) < 3 := hεt (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    dsimp [t]; linarith)
  let x := q.{uBase} 0
  let y := q.{uBase} (1 / 2)
  have he : ‖K.{uBase, uFiber} t x y (1 : W.{uFiber})‖ = 3 * p t x y := by
    have hp := p_pos ht x y
    change ‖((w x * (w y)⁻¹) * p t x y) • (N.{uFiber} t 1)‖ = _
    rw [show w x = 3 from w_zero, show w y = 1 from w_half, inv_one, mul_one]
    have hn : N.{uFiber} t 1 = 1 := by change 1 - t • V₀.{uFiber} 1 = 1; rw [V_one, smul_zero, sub_zero]
    rw [hn, norm_smul, norm_one, mul_one, Real.norm_of_nonneg (by positivity)]
  have hn := (K.{uBase, uFiber} t x y).le_opNorm (1 : W.{uFiber})
  rw [he] at hn
  simp only [norm_one, mul_one] at hn
  have hp := p_pos ht x y
  exact (not_le_of_gt (mul_lt_mul_of_pos_right ht' hp)) (hn.trans (hc t ht x y))

set_option synthInstance.maxHeartbeats 80000 in
private theorem flat_circle_counterexample : ¬ (type_of% @OMA.S_mo_204151.main.{uBase, uModel, uFiber}) := by
  intro h
  exact no_bound (h (n := 1) C.{uBase} F₁.{uModel} B.{uBase, uFiber} μ volume_flat D.{uBase} D_levi conn.{uBase, uModel, uFiber} conn_smooth V.{uBase, uFiber} V_smooth
    conn_nonmetric V_nonsymm p K.{uBase, uFiber} scalar_kernel bundle_kernel)

end OMA.Mo204151

open OMA.Mo204151 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_204151.main) :=
  flat_circle_counterexample
