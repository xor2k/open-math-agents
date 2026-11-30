import OMAStatements.S_mo_473972
import Mathlib

/-!
Solution of mo-473972: witness u = 5 x + x^3 - 6 x y^2. It solves 2 u_xx + u_yy = 0 classically,
hence weakly (integration by parts in each variable), and the circle integral equals -3 pi.
-/

namespace OMA.P_mo_473972

open MeasureTheory
open scoped ContDiff

noncomputable def u : ℝ × ℝ → ℝ := fun p => 5 * p.1 + p.1 ^ 3 - 6 * p.1 * p.2 ^ 2

/-- twice the x derivative of u -/
noncomputable def fx : ℝ × ℝ → ℝ := fun p => 2 * 5 + 6 * p.1 ^ 2 - 12 * p.2 ^ 2

/-- the y derivative of u -/
noncomputable def fy : ℝ × ℝ → ℝ := fun p => -(12 * p.1 * p.2)

lemma u_fderiv (p v : ℝ × ℝ) :
    fderiv ℝ u p v = (5 + 3 * p.1 ^ 2 - 6 * p.2 ^ 2) * v.1 - 12 * p.1 * p.2 * v.2 := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h := ((h1.const_mul 5).add (h1.pow 3)).sub ((h1.const_mul 6).mul (h2.pow 2))
  have e : fderiv ℝ u p = _ := h.fderiv
  rw [e]
  simp
  ring

lemma fx_fderiv (p v : ℝ × ℝ) :
    fderiv ℝ fx p v = 12 * p.1 * v.1 - 24 * p.2 * v.2 := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h := (((h1.pow 2).const_mul 6).const_add (2 * 5)).sub ((h2.pow 2).const_mul 12)
  have e : fderiv ℝ fx p = _ := h.fderiv
  rw [e]
  simp
  ring

lemma fy_fderiv (p v : ℝ × ℝ) :
    fderiv ℝ fy p v = -(12 * p.2 * v.1) - 12 * p.1 * v.2 := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have h := ((h1.const_mul 12).mul h2).neg
  have e : fderiv ℝ fy p = _ := h.fderiv
  rw [e]
  simp
  ring

lemma u_smooth : ContDiff ℝ ∞ u := by
  unfold u
  fun_prop

lemma fx_diff : Differentiable ℝ fx := by
  unfold fx
  fun_prop

lemma fy_diff : Differentiable ℝ fy := by
  unfold fy
  fun_prop

lemma fx_cont : Continuous fx := fx_diff.continuous

lemma fy_cont : Continuous fy := fy_diff.continuous

lemma dx_u (p : ℝ × ℝ) : OMA.S_mo_473972.dx u p = 5 + 3 * p.1 ^ 2 - 6 * p.2 ^ 2 := by
  unfold OMA.S_mo_473972.dx
  rw [u_fderiv]
  ring

lemma dy_u (p : ℝ × ℝ) : OMA.S_mo_473972.dy u p = -(12 * p.1 * p.2) := by
  unfold OMA.S_mo_473972.dy
  rw [u_fderiv]
  ring

lemma weak (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ p, 2 * OMA.S_mo_473972.dx u p * OMA.S_mo_473972.dx φ p
      + OMA.S_mo_473972.dy u p * OMA.S_mo_473972.dy φ p) = 0 := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφc : Continuous φ := hφ.continuous
  have hdc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hcx : Continuous (fun p => fderiv ℝ φ p ((1 : ℝ), (0 : ℝ))) :=
    hdc.clm_apply continuous_const
  have hcy : Continuous (fun p => fderiv ℝ φ p ((0 : ℝ), (1 : ℝ))) :=
    hdc.clm_apply continuous_const
  have hsx : HasCompactSupport (fun p => fderiv ℝ φ p ((1 : ℝ), (0 : ℝ))) := hc.fderiv_apply ℝ _
  have hsy : HasCompactSupport (fun p => fderiv ℝ φ p ((0 : ℝ), (1 : ℝ))) := hc.fderiv_apply ℝ _
  have ex : (fun p => fderiv ℝ fx p ((1 : ℝ), (0 : ℝ)) * φ p) = fun p => 12 * p.1 * φ p := by
    funext p
    rw [fx_fderiv]
    ring
  have ey : (fun p => fderiv ℝ fy p ((0 : ℝ), (1 : ℝ)) * φ p) = fun p => -(12 * p.1 * φ p) := by
    funext p
    rw [fy_fderiv]
    ring
  have i0 : Integrable (fun p : ℝ × ℝ => 12 * p.1 * φ p) :=
    (Continuous.mul (by fun_prop) hφc).integrable_of_hasCompactSupport hc.mul_left
  have i1 : Integrable (fun p => fx p * fderiv ℝ φ p ((1 : ℝ), (0 : ℝ))) :=
    (fx_cont.mul hcx).integrable_of_hasCompactSupport hsx.mul_left
  have i2 : Integrable (fun p => fy p * fderiv ℝ φ p ((0 : ℝ), (1 : ℝ))) :=
    (fy_cont.mul hcy).integrable_of_hasCompactSupport hsy.mul_left
  have i3 : Integrable (fun p => fx p * φ p) :=
    (fx_cont.mul hφc).integrable_of_hasCompactSupport hc.mul_left
  have i4 : Integrable (fun p => fy p * φ p) :=
    (fy_cont.mul hφc).integrable_of_hasCompactSupport hc.mul_left
  have px : ∫ p, fx p * fderiv ℝ φ p ((1 : ℝ), (0 : ℝ))
      = - ∫ p, fderiv ℝ fx p ((1 : ℝ), (0 : ℝ)) * φ p :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (by rw [ex]; exact i0) i1 i3
      (fun x _ => fx_diff x) (fun x _ => hφd x)
  have py : ∫ p, fy p * fderiv ℝ φ p ((0 : ℝ), (1 : ℝ))
      = - ∫ p, fderiv ℝ fy p ((0 : ℝ), (1 : ℝ)) * φ p :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (by rw [ey]; exact i0.neg) i2 i4
      (fun x _ => fy_diff x) (fun x _ => hφd x)
  have e0 : (fun p => 2 * OMA.S_mo_473972.dx u p * OMA.S_mo_473972.dx φ p
      + OMA.S_mo_473972.dy u p * OMA.S_mo_473972.dy φ p)
      = fun p => fx p * fderiv ℝ φ p ((1 : ℝ), (0 : ℝ))
        + fy p * fderiv ℝ φ p ((0 : ℝ), (1 : ℝ)) := by
    funext p
    rw [dx_u, dy_u]
    unfold OMA.S_mo_473972.dx OMA.S_mo_473972.dy fx fy
    ring
  rw [e0, integral_add i1 i2, px, py, ex, ey, integral_neg]
  ring

lemma circle :
    (∫ t in (0:ℝ)..(2 * Real.pi),
      (2 * (5 + 3 * Real.cos t ^ 2 - 6 * Real.sin t ^ 2) * Real.cos t
        + -(12 * Real.cos t * Real.sin t) * Real.sin t)
        * (-(12 * Real.cos t * Real.sin t) * Real.sin t)) = -(3 * Real.pi) := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => -(3 / 2) * t + (12 * Real.cos t ^ 5 * Real.sin t
          + 12 * Real.cos t ^ 3 * Real.sin t + 48 * Real.cos t * Real.sin t ^ 5
          - 27 * Real.cos t * Real.sin t ^ 3 - 45 / 2 * (Real.cos t * Real.sin t)))
        ((2 * (5 + 3 * Real.cos t ^ 2 - 6 * Real.sin t ^ 2) * Real.cos t
        + -(12 * Real.cos t * Real.sin t) * Real.sin t)
        * (-(12 * Real.cos t * Real.sin t) * Real.sin t)) t := by
    intro t _
    have hc := Real.hasDerivAt_cos t
    have hs := Real.hasDerivAt_sin t
    have h := ((hasDerivAt_id t).const_mul (-(3 / 2 : ℝ))).add
      ((((((hc.pow 5).const_mul 12).mul hs).add (((hc.pow 3).const_mul 12).mul hs)).add
        ((hc.const_mul 48).mul (hs.pow 5))).sub ((hc.const_mul 27).mul (hs.pow 3))
        |>.sub ((hc.mul hs).const_mul (45 / 2 : ℝ)))
    refine h.congr_deriv ?_
    have hq := Real.sin_sq_add_cos_sq t
    have e : Real.cos t ^ 2 = 1 - Real.sin t ^ 2 := by linarith
    have e4 : Real.cos t ^ 4 = (1 - Real.sin t ^ 2) ^ 2 := by rw [← e]; ring
    have e6 : Real.cos t ^ 6 = (1 - Real.sin t ^ 2) ^ 3 := by rw [← e]; ring
    have l : ∀ a b : ℝ, a - b = 0 → a = b := fun a b hab => by linarith
    apply l
    simp only [Pi.pow_apply]
    ring_nf
    rw [e6, e4, e]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

end OMA.P_mo_473972

open OMA.P_mo_473972 in
theorem OMA.solution : type_of% @OMA.S_mo_473972.main := by
  refine ⟨u, u_smooth, weak, ?_⟩
  show (∫ t in (0:ℝ)..(2 * Real.pi),
      (2 * OMA.S_mo_473972.dx u (Real.cos t, Real.sin t) * Real.cos t
        + OMA.S_mo_473972.dy u (Real.cos t, Real.sin t) * Real.sin t)
        * (OMA.S_mo_473972.dy u (Real.cos t, Real.sin t) * Real.sin t)) < 0
  simp only [dx_u, dy_u]
  rw [circle]
  have := Real.pi_pos
  linarith
