import OMAStatements.S_mo_242239

namespace OMA.P242239

open OMA.S_mo_242239
open Set
open scoped Topology

private noncomputable def warp (x : ℝ) : ℝ := 1 + Real.smoothTransition x

private theorem warp_smooth : ContDiff ℝ (⊤ : ℕ∞) warp :=
  contDiff_const.add Real.smoothTransition.contDiff

private theorem deriv_warp_of_neg {x : ℝ} (hx : x < 0) : deriv warp x = 0 := by
  have h : warp =ᶠ[𝓝 x] fun _ : ℝ => (1 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [warp, Real.smoothTransition.zero_of_nonpos (le_of_lt hy)]
  simpa only [deriv_const] using h.deriv_eq

private abbrev base : Pt := (-1, 0)

-- Every segment starting to the left of the deleted line stays on that side.
private theorem travel_left {q : Pt} {θ : Real.Angle}
    (h : Travel warp {z | z.1 ≠ 0} base q θ) : q.1 < 0 ∧ θ = 0 := by
  induction h with
  | start _ => exact ⟨by norm_num [base], rfl⟩
  | step prev x y hx hy beg inside ih =>
    obtain ⟨hq, hθ⟩ := ih
    have hstart : x 0 < 0 := (congrArg Prod.fst beg).trans_lt hq
    have hneg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x t < 0 := by
      by_contra! hxt
      obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1 hx.continuous.continuousOn
        (show (0 : ℝ) ∈ Icc (x 0) (x t) from ⟨hstart.le, hxt⟩)
      exact (inside s ⟨hs.1, hs.2.trans ht.2⟩) hs0
    have hint : (∫ t in (0 : ℝ)..1, deriv warp (x t) * deriv y t) = 0 := by
      calc
        _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [uIcc_of_le zero_le_one] at ht
          simp only [deriv_warp_of_neg (hneg t ht), zero_mul]
        _ = 0 := intervalIntegral.integral_zero
    exact ⟨hneg 1 (right_mem_Icc.mpr zero_le_one), by simp [hθ, hint]⟩

private theorem travel_horizontal {f : ℝ → ℝ} {p : Pt} {a b c : ℝ} {θ : Real.Angle}
    (h : Travel f univ p (a, b) θ) : Travel f univ p (c, b) θ := by
  have hc : a + (c - a) * 1 = c := by ring
  simpa [hc] using h.step (fun t => a + (c - a) * t) (fun _ => b)
    (by fun_prop) contDiff_const (by simp) (fun _ _ => mem_univ _)

private theorem travel_vertical {f : ℝ → ℝ} {p : Pt} {a b d : ℝ} {θ : Real.Angle}
    (h : Travel f univ p (a, b) θ) :
    Travel f univ p (a, d) (θ + ((deriv f a * (d - b) : ℝ) : Real.Angle)) := by
  have hd : b + (d - b) * 1 = d := by ring
  have hderiv (t : ℝ) : deriv (fun s : ℝ => b + (d - b) * s) t = d - b := by
    rw [deriv_const_add, deriv_const_mul_id]
  simpa [hd, hderiv, intervalIntegral.integral_const] using
    h.step (fun _ => a) (fun t => b + (d - b) * t)
      contDiff_const (by fun_prop) (by simp) (fun _ _ => mem_univ _)

private theorem ambient_pi : (Real.pi : Real.Angle) ∈ hol warp univ base := by
  obtain ⟨r, _, hr⟩ := exists_deriv_eq_slope warp (a := 0) (b := 1) zero_lt_one
    warp_smooth.continuous.continuousOn
    (warp_smooth.differentiable (by simp)).differentiableOn
  have hr' : deriv warp r = 1 := by
    norm_num [warp, Real.smoothTransition.zero, Real.smoothTransition.one] at hr
    exact hr
  have hleft : deriv warp (-1) = 0 := deriv_warp_of_neg (by norm_num)
  -- The rectangle crosses the line horizontally and accumulates its rotation on the right edge.
  have h0 : Travel warp univ base (-1, 0) 0 := .start (mem_univ _)
  have h1 := travel_horizontal (c := r) h0
  have h2 := travel_vertical (d := Real.pi) h1
  have h3 := travel_horizontal (c := -1) h2
  have h4 := travel_vertical (d := 0) h3
  simpa [hol, base, hr', hleft] using h4

end OMA.P242239

open OMA.P242239 OMA.S_mo_242239 Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242239.main) := by
  intro h
  have heq := h warp warp_smooth
    (fun x => add_pos_of_pos_of_nonneg zero_lt_one (Real.smoothTransition.nonneg x))
    0 base (by norm_num [base])
  have hloop : Travel warp {z | z.1 ≠ 0} base base (Real.pi : Real.Angle) := by
    change (Real.pi : Real.Angle) ∈ hol warp {z | z.1 ≠ 0} base
    rw [heq]
    exact ambient_pi
  have hcos := congrArg Real.Angle.cos (travel_left hloop).2
  norm_num [Real.Angle.cos_coe_pi, Real.Angle.cos_zero] at hcos
