import OMAStatements.S_mo_404548
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set Filter Topology MeasureTheory InnerProductSpace
open scoped Laplacian ContDiff

namespace OMA.Mo404548Aux
abbrev E := OMA.S_mo_404548.Space 2

private noncomputable abbrev D (v : E) (f : E → ℝ) : E → ℝ := fun x => fderiv ℝ f x v
private noncomputable abbrev B := stdOrthonormalBasis ℝ E

private theorem diffD {f : E → ℝ} {a b : WithTop ℕ∞}
    (h : ContDiff ℝ b f) (hab : a + 1 ≤ b) (v : E) : ContDiff ℝ a (D v f) :=
  (h.fderiv_right hab).clm_apply contDiff_const

private theorem lap_eq {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    Δ f = fun x => ∑ i, D (B i) (D (B i) f) x := by
  funext x
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f B]
  apply Finset.sum_congr rfl
  intro i hi
  rw [iteratedFDeriv_two_apply]
  symm
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) |>.differentiableAt
  simp [D, fderiv_clm_apply hd (differentiableAt_const (B i))]

private theorem diffL {f : E → ℝ} {a b : WithTop ℕ∞} (h : ContDiff ℝ b f)
    (h2 : (2 : WithTop ℕ∞) ≤ b) (hab : a + 1 + 1 ≤ b) :
    ContDiff ℝ a (Δ f) := by
  rw [lap_eq (h.of_le h2)]
  exact ContDiff.sum fun i _ => diffD (diffD h hab (B i)) le_rfl (B i)

private theorem suppL (f : E → ℝ) : tsupport (Δ f) ⊆ tsupport f := by
  intro x hx
  by_contra hn
  rw [notMem_tsupport_iff_eventuallyEq] at hn
  have hz : Δ f =ᶠ[𝓝 x] (fun _ => 0) := by
    simpa [laplacian_eq_iteratedFDeriv_orthonormalBasis _ B] using laplacian_congr_nhds hn
  exact (notMem_tsupport_iff_eventuallyEq.mpr hz) hx

private theorem compactL {f : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (Δ f) :=
  hf.of_isClosed_subset isClosed_closure (suppL f)

private theorem compactD {f : E → ℝ} (hf : HasCompactSupport f) (v : E) :
    HasCompactSupport (D v f) :=
  hf.of_isClosed_subset isClosed_closure (tsupport_fderiv_apply_subset ℝ v)

private theorem green {f g : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) :
    (∫ x, f x * (Δ g) x) = ∫ x, (Δ f) x * g x := by
  have hfD (v : E) : ContDiff ℝ 1 (D v f) := diffD hf (by norm_num) v
  have hgD (v : E) : ContDiff ℝ 1 (D v g) := diffD hg (by norm_num) v
  have hfDD (v : E) : Continuous (D v (D v f)) :=
    (diffD (a := 0) (hfD v) (by norm_num) v).continuous
  have hgDD (v : E) : Continuous (D v (D v g)) :=
    (diffD (a := 0) (hgD v) (by norm_num) v).continuous
  have hleft (v : E) : Integrable (fun x => f x * D v (D v g) x) :=
    (hf.continuous.mul (hgDD v)).integrable_of_hasCompactSupport
      (compactD (compactD hc v) v).mul_left
  have hright (v : E) : Integrable (fun x => D v (D v f) x * g x) :=
    ((hfDD v).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hmid (v : E) : Integrable (fun x => D v f x * D v g x) :=
    ((hfD v).continuous.mul (hgD v).continuous).integrable_of_hasCompactSupport
      (compactD hc v).mul_left
  have hparts (v : E) : (∫ x, f x * D v (D v g) x) = ∫ x, D v (D v f) x * g x := by
    have h₁ := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (v := v) (f := f) (g := D v g)
      (hmid v) (hleft v)
      ((hf.continuous.mul (hgD v).continuous).integrable_of_hasCompactSupport
        (compactD hc v).mul_left)
      (fun x _ => (hf.differentiable (by norm_num)).differentiableAt)
      (fun x _ => ((hgD v).differentiable (by norm_num)).differentiableAt)
    have h₂ := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (v := v) (f := D v f) (g := g)
      (hright v) (hmid v)
      (((hfD v).continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left)
      (fun x _ => ((hfD v).differentiable (by norm_num)).differentiableAt)
      (fun x _ => (hg.differentiable (by norm_num)).differentiableAt)
    rw [h₁, h₂, neg_neg]
  simp_rw [lap_eq hf, lap_eq hg, Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hleft (B i)),
    integral_finsetSum _ (fun i _ => hright (B i))]
  exact Finset.sum_congr rfl fun i _ => hparts (B i)

private abbrev Ω : Set E := Metric.ball 0 1

private theorem zero_mem : (0 : E) ∈ Ω := Metric.mem_ball_self zero_lt_one

private theorem smooth_ball : OMA.S_mo_404548.SmoothBoundary Ω := by
  intro x hx
  have hxnorm : ‖x‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using Metric.frontier_ball_subset_sphere hx
  refine ⟨univ, fun y => ‖y‖ ^ 2 - 1, isOpen_univ, mem_univ x,
    ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn, by simp [hxnorm], ?_, ?_⟩
  · rw [fderiv_sub_const, fderiv_norm_sq_apply]
    intro h
    have h' := congrArg (fun L : E →L[ℝ] ℝ => L x) h
    simp [innerSL_apply_apply, hxnorm] at h'
  · filter_upwards with y
    apply propext
    change dist y 0 < 1 ↔ ‖y‖ ^ 2 - 1 < 0
    rw [dist_zero_right]
    constructor <;> intro hy <;> nlinarith [norm_nonneg y]

private theorem lap_norm_sq : Δ (fun x : E => ‖x‖ ^ 2) = fun _ => 8 := by
  have hD (v : E) : D v (fun x : E => ‖x‖ ^ 2) =
      fun x => (2 • (innerSL ℝ v) : E →L[ℝ] ℝ) x := by
    funext x
    simp [D, fderiv_norm_sq_apply, innerSL_apply_apply, real_inner_comm]
  rw [lap_eq (contDiff_norm_sq ℝ)]
  funext x
  simp_rw [hD, D, ContinuousLinearMap.fderiv, smul_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, B.orthonormal.norm_eq_one]
  norm_num

private theorem exists_test : ∃ b : E → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
    tsupport b ⊆ Ω ∧ (Δ b) 0 ≠ 0 := by
  let c : ContDiffBump (0 : E) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let q : E → ℝ := fun x => ‖x‖ ^ 2
  let b : E → ℝ := c * q
  have hs : tsupport b ⊆ Ω := calc
    tsupport b ⊆ tsupport (c : E → ℝ) := tsupport_mul_subset_left
    _ = Metric.closedBall 0 (1/2) := c.tsupport_eq
    _ ⊆ Ω := Metric.closedBall_subset_ball (by norm_num)
  refine ⟨b, c.contDiff.mul (contDiff_norm_sq ℝ),
    HasCompactSupport.intro (isCompact_closedBall (0 : E) 1) ?_, hs, ?_⟩
  · intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun h => hx (Metric.ball_subset_closedBall (hs h)))
  · have hb : b =ᶠ[𝓝 (0 : E)] q := by
      filter_upwards [c.eventuallyEq_one] with x hx
      change c x * q x = q x
      simp [show c x = 1 from hx]
    have h := (laplacian_congr_nhds hb).eq_of_nhds
    rw [h]
    change (Δ (fun x : E => ‖x‖ ^ 2)) 0 ≠ 0
    rw [lap_norm_sq]
    norm_num

end OMA.Mo404548Aux

set_option maxHeartbeats 1000000 in
open OMA.S_mo_404548 OMA.Mo404548Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_404548.main) := by
  intro H
  obtain ⟨b, hb, hbc, hbs, hb0⟩ := exists_test
  have two_inf : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hbL : ContDiff ℝ ∞ (Δ b) := diffL hb two_inf (by simp)
  let w : E → ℝ := Δ (Δ b)
  have hw : ContDiff ℝ ∞ w := diffL hbL two_inf (by simp)
  have hwc : HasCompactSupport w := compactL (compactL hbc)
  have hws : tsupport w ⊆ Ω := (suppL (Δ b)).trans ((suppL b).trans hbs)
  have hwne : ∃ x, w x ≠ 0 := by
    by_contra! h
    have hp : 0 < ∫ x, (Δ b) x * (Δ b) x :=
      (hbL.continuous.mul hbL.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
        (compactL hbc).mul_left (fun x => mul_self_nonneg _) (mul_ne_zero hb0 hb0)
    rw [green (hbL.of_le two_inf) (hb.of_le two_inf) hbc] at hp
    change 0 < ∫ x, w x * b x at hp
    simp [h] at hp
  obtain ⟨z, hz⟩ := hwne
  let A : ℝ := ∫ x, w x * w x
  let I : ℝ := ∫ x, |w x|
  have hA : 0 < A :=
    (hw.continuous.mul hw.continuous).integral_pos_of_hasCompactSupport_nonneg_nonzero
      hwc.mul_left (fun x => mul_self_nonneg _) (mul_ne_zero hz hz)
  have hI : 0 ≤ I := integral_nonneg fun x => abs_nonneg _
  let ε : ℝ := A / (I + 1)
  have hε : 0 < ε := div_pos hA (by linarith)
  have hεA : ε * I < A := by
    have heq : ε * (I + 1) = A := div_mul_cancel₀ A (ne_of_gt (show 0 < I + 1 by linarith))
    linarith [mul_add ε I 1]
  let g : C(ZeroSet Ω (fun _ : E => (0 : ℝ)), ℝ) :=
    ⟨fun x => w x, hw.continuous.comp continuous_subtype_val⟩
  have hzero : Δ (fun _ : E => (0 : ℝ)) = fun _ => 0 := by
    ext x
    simp [laplacian_eq_iteratedFDeriv_orthonormalBasis _ B]
  obtain ⟨u, hu, he⟩ := H 2 (by decide) Ω Metric.isOpen_ball
    ((convex_ball (0 : E) 1).isConnected ⟨0, zero_mem⟩)
    Metric.isBounded_ball smooth_ball (fun _ => 0) continuous_const.continuousOn
    ⟨contDiffOn_const, by
      intro x _
      change (Δ (Δ (fun _ : E => (0 : ℝ)))) x = 0
      simp only [hzero]⟩ g ε hε
  have hu4 : ContDiff ℝ 4 u := by
    simpa using (contDiffOn_univ.mp hu.1)
  have huL : ContDiff ℝ 2 (Δ u) := diffL hu4 (by norm_num) (by norm_num)
  have huz (x : E) : (Δ (Δ u)) x = 0 := by
    exact hu.2 x (mem_univ x)
  have hu2 : ContDiff ℝ 2 u := hu4.of_le (by norm_num)
  have hvanish : (∫ x, u x * w x) = 0 := by
    change (∫ x, u x * (Δ (Δ b)) x) = 0
    rw [green hu2 (hbL.of_le two_inf) (compactL hbc),
      green huL (hb.of_le two_inf) hbc]
    simp [huz]
  have hwabs : Integrable (fun x => |w x|) :=
    hw.continuous.abs.integrable_of_hasCompactSupport
      (hwc.mono fun x hx h => hx (by simp [h]))
  have hle : ‖∫ x, (u x - w x) * w x‖ ≤ ε * I := by
    rw [show ε * I = ∫ x, ε * |w x| from (integral_const_mul _ _).symm]
    apply norm_integral_le_of_norm_le (hwabs.const_mul ε)
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hx : x ∈ closure Ω
    · have h := he ⟨x, hx, rfl⟩
      change |u x - w x| < ε at h
      exact mul_le_mul_of_nonneg_right h.le (abs_nonneg _)
    · have hz' : w x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hs => hx (subset_closure (hws hs)))
      simp [hz']
  simp_rw [sub_mul] at hle
  have hui : Integrable (fun x => u x * w x) :=
    (hu2.continuous.mul hw.continuous).integrable_of_hasCompactSupport hwc.mul_left
  have hwi : Integrable (fun x => w x * w x) :=
    (hw.continuous.mul hw.continuous).integrable_of_hasCompactSupport hwc.mul_left
  rw [integral_sub hui hwi, hvanish, zero_sub, norm_neg, Real.norm_eq_abs,
    abs_of_pos hA] at hle
  exact hεA.not_ge hle
