import OMAStatements.S_mo_499456
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set

namespace Holonomy

private lemma integral_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {c : E} {r B : ℝ} (hr : 0 < r)
    (hf : Continuous f) (h : ∀ x ∈ Ioc 0 r, ‖f x - c‖ ≤ B) :
    ‖(∫ x in (0 : ℝ)..r, f x) - r • c‖ ≤ B * r := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := r) (C := B) (f := fun x => f x - c) (by
      rw [uIoc_of_le hr.le]
      exact h)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
    sub_zero, abs_of_pos hr] at hb
  exact hb

end Holonomy

theorem OMA.solution : type_of% @OMA.S_mo_499456.main := by
  intro A _ _ _ p Ω q hp hΩ hq hp0 hq0
  let f : ℝ → ℝ → A := fun s t => p s t * Ω s t * q s t
  have hf : Continuous (Function.uncurry f) := (hp.mul hΩ).mul hq
  have h0 : f 0 0 = Ω 0 0 := by simp [f, hp0, hq0]
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro η hη
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp
    (hf.continuousAt (x := (0, 0))) (η / 2) (half_pos hη)
  refine ⟨δ, hδ, ?_⟩
  intro r hr hrδ
  change 0 < r at hr
  let g : ℝ → A := fun s => ∫ t in (0 : ℝ)..r, f s t
  have hg : Continuous g :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf continuous_const
  have bound : ‖(∫ s in (0 : ℝ)..r, g s) - r • r • Ω 0 0‖ ≤ η / 2 * r * r := by
    refine Holonomy.integral_error hr hg fun s hs => ?_
    refine Holonomy.integral_error hr (hf.uncurry_left s) fun t ht => ?_
    have hst : dist (s, t) ((0, 0) : ℝ × ℝ) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, sub_zero, abs_of_pos hr, abs_of_pos hs.1,
        abs_of_pos ht.1] at hrδ ⊢
      exact ⟨hs.2.trans_lt hrδ, ht.2.trans_lt hrδ⟩
    have H : dist (f s t) (f 0 0) < η / 2 := hd hst
    rw [h0, dist_eq_norm] at H
    exact H.le
  rw [smul_smul, ← pow_two, mul_assoc, ← pow_two] at bound
  change dist ((r ^ 2)⁻¹ • (∫ s in (0 : ℝ)..r, g s)) (Ω 0 0) < η
  have hpos := pow_pos hr 2
  rw [dist_eq_norm, ← inv_smul_smul₀ hpos.ne' (Ω 0 0), ← smul_sub,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left bound (inv_pos.mpr hpos).le)
  rw [mul_comm (η / 2), inv_mul_cancel_left₀ hpos.ne']
  exact half_lt_self hη
