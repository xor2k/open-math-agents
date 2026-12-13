import OMAStatements.S_mo_283385
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_283385.main := by
  intro α lam R Φ hα bc radii
  obtain ⟨a, b, ha, hb, hab, hRa, hRb⟩ := radii
  have rel (r : ℝ) (hr : 0 < r) (hR : R r ≠ 0) :
      (r : ℂ)⁻¹ * deriv Φ 0 = α * Φ 0 := by
    apply mul_left_cancel₀ hR
    have h := bc r hr
    rw [neg_mul, neg_add_eq_zero] at h
    simpa only [mul_left_comm (R r)] using h
  have hd : deriv Φ 0 = 0 := by
    by_contra hn
    exact hab (Complex.ofReal_injective (inv_injective
      (mul_right_cancel₀ hn ((rel a ha hRa).trans (rel b hb hRb).symm))))
  have hz : Φ 0 = 0 := by
    have h := (rel a ha hRa).symm
    rw [hd, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hα
  refine ⟨hz, hd, ?_⟩
  intro hf hg ode x
  have df (t : ℝ) := (hf t).hasDerivAt
  have dg (t : ℝ) : HasDerivAt (deriv Φ) (-(lam * Φ t)) t := by
    rw [← eq_neg_of_add_eq_zero_left (ode t)]
    exact (hg t).hasDerivAt
  have prod (y : ℝ) : deriv Φ y * Φ y + Φ y * deriv Φ y = 0 := by
    let W := fun t : ℝ => deriv Φ t * Φ (y + y - t) + Φ t * deriv Φ (y + y - t)
    have dW (t : ℝ) : HasDerivAt W 0 t := by
      have u := HasDerivAt.comp_const_sub (y + y) t (df (y + y - t))
      have v := HasDerivAt.comp_const_sub (y + y) t (dg (y + y - t))
      convert! ((dg t).mul u).add ((df t).mul v) using 1
      all_goals first | rfl | ring | trace_state
    have h := is_const_of_deriv_eq_zero (fun t => (dW t).differentiableAt)
      (fun t => (dW t).deriv) y 0
    simpa [W, hd, hz] using h
  have ds (t : ℝ) : HasDerivAt (fun z => Φ z * Φ z) 0 t := by
    exact prod t ▸ (df t).mul (df t)
  have h := is_const_of_deriv_eq_zero (fun t => (ds t).differentiableAt)
    (fun t => (ds t).deriv) x 0
  simpa [hz, mul_eq_zero] using h
