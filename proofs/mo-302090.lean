import OMAStatements.S_mo_302090

open OMA.S_mo_302090
open MeasureTheory

lemma location_pullback {n m : ℕ} (f : E n → ℝ)
    (hf : Differentiable ℝ f) (L : E m →L[ℝ] E n) (θ u v : E m) :
    parameterForm f L θ u v = spatialForm f (L u) (L v) := by
  have hd (x : E n) :
      fderiv ℝ (fun a => f (x - L a)) θ =
        (fderiv ℝ f (x - L θ)).comp (-L) := by
    have hg : HasFDerivAt (fun a => x - L a) (-L) θ := by
      change HasFDerivAt ((fun _ : E m => x) - ⇑L) (-L) θ
      simpa only [zero_sub] using (hasFDerivAt_const x θ).sub L.hasFDerivAt
    exact ((hf (x - L θ)).hasFDerivAt.comp θ hg).fderiv
  unfold parameterForm spatialForm
  simp only [hd, ContinuousLinearMap.comp_apply, neg_apply, map_neg, neg_mul_neg]
  exact integral_sub_right_eq_self
    (fun x => fderiv ℝ f x (L u) * fderiv ℝ f x (L v) / f x) (L θ)

theorem OMA.solution : type_of% @OMA.S_mo_302090.main := by
  constructor
  · intro n m f hf L θ u v
    exact location_pullback f hf L θ u v
  · intro n f hf b hb θ
    simp only [location_pullback f hf, ContinuousLinearMap.id_apply, spatialForm,
      ← pow_two]
    simp_rw [Finset.sum_div]
    rw [integral_finsetSum]
    intro i hi
    exact hb i
