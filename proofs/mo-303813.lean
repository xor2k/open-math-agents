import OMAStatements.S_mo_303813

open OMA.S_mo_303813
open MeasureTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_303813.main := by
  intro μ hμ
  have invariant (F : ℝ → ℝ) (hF : Integrable F μ) (t : ℝ) :
      (∫ x, P μ t F x ∂μ) = ∫ x, F x ∂μ := by
    let m : ℝ := ∫ x, F x ∂μ
    have hc : Integrable (fun _ : ℝ => m) μ := integrable_const m
    have hd : Integrable (fun x => F x - m) μ := hF.sub hc
    have he : Integrable (fun x => Real.exp (-t) * (F x - m)) μ :=
      hd.const_mul _
    change (∫ x, m + Real.exp (-t) * (F x - m) ∂μ) = m
    rw [integral_add hc he, integral_const_mul, integral_sub hF hc]
    simp [m]
  refine ⟨invariant, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F hF s t x
    unfold P
    change
      (∫ y, P μ t F y ∂μ) + Real.exp (-s) *
        (P μ t F x - (∫ y, P μ t F y ∂μ)) =
      (∫ y, F y ∂μ) + Real.exp (-(s + t)) * (F x - (∫ y, F y ∂μ))
    rw [invariant F hF t, neg_add, Real.exp_add]
    unfold P
    ring
  · intro F x
    simp [P]
  · intro t x
    simp [P]
  · intro F hF hnonneg t ht x
    have hm : 0 ≤ ∫ y, F y ∂μ := integral_nonneg hnonneg
    have he : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
    have hle : Real.exp (-t) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr ht)
    unfold P
    calc
      0 ≤ (1 - Real.exp (-t)) * (∫ y, F y ∂μ) + Real.exp (-t) * F x :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hle) hm) (mul_nonneg he (hnonneg x))
      _ = _ := by ring
  · intro F x t
    have h := (hasDerivAt_id t).neg.exp.mul_const (F x - ∫ y, F y ∂μ)
    simpa [P, correction, id, Pi.add_def] using (hasDerivAt_const t (∫ y, F y ∂μ)).add h
  · intro F x
    have h : Tendsto (fun _ : ℝ => F x - ∫ y, F y ∂μ) atTop
        (𝓝 (F x - ∫ y, F y ∂μ)) := tendsto_const_nhds
    simpa [correction] using Real.tendsto_exp_neg_atTop_nhds_zero.mul h
  · intro F t x
    unfold P correction
    rw [add_sub_cancel_left, sub_self, abs_zero]
