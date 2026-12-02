import OMAStatements.S_mo_315834
import Mathlib

open Set

namespace OMA.S_mo_315834

private noncomputable def well (a x : ℝ) : ℝ :=
  a * (1 - Real.exp (-(x * x))) + (1 - Real.cos x)

private theorem hasDerivAt_well (a x : ℝ) :
    HasDerivAt (well a) (2 * a * Real.mulExpNegMulSq 1 x + Real.sin x) x := by
  have h : HasDerivAt (fun y : ℝ => Real.exp (-(y * y)))
      (Real.exp (-(x * x)) * -(1 * x + x * 1)) x :=
    ((hasDerivAt_id' x).mul (hasDerivAt_id' x)).neg.exp
  have hsum := ((h.const_sub 1).const_mul a).add ((Real.hasDerivAt_cos x).const_sub 1)
  refine hsum.congr_deriv ?_
  simp only [Real.mulExpNegMulSq, one_mul]
  ring

private theorem well_global_min {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ≠ 0) :
    well a 0 < well a x := by
  have he : Real.exp (-(x * x)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_self_pos.mpr hx))
  have hcos := Real.cos_le_one x
  have hwell : 0 < a * (1 - Real.exp (-(x * x))) := mul_pos ha (sub_pos.mpr he)
  simpa [well] using add_pos_of_pos_of_nonneg hwell (sub_nonneg.mpr hcos)

/- The endpoints of the interval are higher than its midpoint. -/
private theorem well_local_min {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ x : ℝ, 0 < x ∧ IsLocalMin (well a) x := by
  have hπ := Real.pi_pos
  have hmid : 2 * Real.pi ∈ Icc Real.pi (3 * Real.pi) := ⟨by linarith, by linarith⟩
  have hdiff : Differentiable ℝ (well a) := fun x => (hasDerivAt_well a x).differentiableAt
  have hcont := hdiff.continuous
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_, hmid⟩ hcont.continuousOn
  have hlow : well a (2 * Real.pi) < 1 := by
    rw [well, Real.cos_two_pi, sub_self, add_zero]
    exact (mul_lt_of_lt_one_right ha (sub_lt_self _ (Real.exp_pos _))).trans_le ha'
  have hhigh {y : ℝ} (hy : Real.cos y = -1) : 1 < well a y := by
    rw [well, hy]
    have he : Real.exp (-(y * y)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_self_nonneg y))
    have hnonneg := mul_nonneg ha.le (sub_nonneg.mpr he)
    linarith
  have hxlow := (hmin hmid).trans_lt hlow
  have hleft : Real.pi < x := by
    refine hx.1.lt_of_ne (fun h => ?_)
    rw [← h] at hxlow
    exact (hhigh Real.cos_pi).not_gt hxlow
  have hright : x < 3 * Real.pi := by
    refine hx.2.lt_of_ne (fun h => ?_)
    rw [h] at hxlow
    have hcos := Real.cos_nat_mul_pi 3
    norm_num at hcos
    exact (hhigh hcos).not_gt hxlow
  exact ⟨x, hπ.trans hleft, hmin.isLocalMin (Icc_mem_nhds hleft hright)⟩

private theorem well_even (a x : ℝ) : well a (-x) = well a x := by
  simp [well]

private theorem well_properties {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Differentiable ℝ (well a) ∧ Differentiable ℝ (deriv (well a)) ∧
    ¬ ConvexOn ℝ univ (well a) ∧
    (∀ x : ℝ, x ≠ 0 → well a 0 < well a x) ∧
    (∃ x y : ℝ, x ≠ y ∧ x ≠ 0 ∧ y ≠ 0 ∧ IsLocalMin (well a) x ∧ IsLocalMin (well a) y) ∧
    (∃ M : ℝ, ∀ x, ‖deriv (well a) x‖ ≤ M) ∧
    (∃ L : NNReal, LipschitzWith L (deriv (well a))) := by
  have hderiv : deriv (well a) = fun x => 2 * a * Real.mulExpNegMulSq 1 x + Real.sin x :=
    funext fun x => (hasDerivAt_well a x).deriv
  obtain ⟨x, hx, hmin⟩ := well_local_min ha ha'
  have hneg : IsLocalMin (well a) (-x) := by
    have h : IsLocalMin (well a) (-(-x)) := by simpa using hmin
    have hcomp := h.comp_continuous (g := fun y : ℝ => -y) continuous_neg.continuousAt
    have heven : well a ∘ (fun y : ℝ => -y) = well a := funext (well_even a)
    rwa [heven] at hcomp
  refine ⟨fun x => (hasDerivAt_well a x).differentiableAt, ?_, ?_,
    fun _ => well_global_min ha, ⟨x, -x, by linarith, hx.ne', by linarith, hmin, hneg⟩, ?_, ?_⟩
  · rw [hderiv]
    fun_prop
  · intro hconv
    exact (well_global_min ha hx.ne').not_ge (IsMinOn.of_isLocalMin_of_convex_univ hmin hconv 0)
  · refine ⟨2 * a + 1, fun y => ?_⟩
    rw [hderiv]
    calc
      ‖2 * a * Real.mulExpNegMulSq 1 y + Real.sin y‖
          ≤ ‖2 * a * Real.mulExpNegMulSq 1 y‖ + ‖Real.sin y‖ := norm_add_le _ _
      _ ≤ 2 * a + 1 := by
        rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * a),
          Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add
          (mul_le_of_le_one_right (by positivity) (Real.abs_mulExpNegMulSq_one_le_one y))
          (Real.abs_sin_le_one y)
  · rw [hderiv]
    have hgauss := Real.lipschitzWith_one_mulExpNegMulSq zero_lt_one
    have hscale := lipschitzWith_smul (β := ℝ) (2 * a)
    exact ⟨_, (hscale.comp hgauss).add Real.lipschitzWith_sin⟩

end OMA.S_mo_315834

theorem OMA.solution : type_of% @OMA.S_mo_315834.main := by
  exact ⟨OMA.S_mo_315834.well 1, OMA.S_mo_315834.well_properties one_pos le_rfl⟩
