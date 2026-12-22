import OMAStatements.S_mo_462121
import Mathlib

namespace OMA_Helpers

noncomputable def f (z : ℂ) : ℂ := Complex.exp ((starRingEnd ℂ) z)

lemma f_not_diff : ¬ Differentiable ℂ f := by
  intro h
  have h0 := (h 0).hasDerivAt
  have key : ∀ w : ℂ, deriv f 0 * w = (starRingEnd ℂ) w := by
    intro w
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * w) w 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w
    have h0' : HasDerivAt f (deriv f 0) (((0 : ℝ) : ℂ) * w) := by simpa using h0
    have h2 := h0'.comp (0 : ℝ) h1
    have h3 : HasDerivAt (fun t : ℝ => (t : ℂ) * (starRingEnd ℂ) w) ((starRingEnd ℂ) w) 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const ((starRingEnd ℂ) w)
    have h4 := h3.cexp
    have h5 : (f ∘ fun t : ℝ => (t : ℂ) * w)
        = fun t : ℝ => Complex.exp ((t : ℂ) * (starRingEnd ℂ) w) := by
      funext t
      simp [f]
    rw [h5] at h2
    simpa using h2.unique h4
  have a := key 1
  have b := key Complex.I
  simp only [mul_one, map_one] at a
  rw [a, Complex.conj_I] at b
  have := congrArg Complex.im b
  norm_num at this

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462121.main) := by
  intro H
  letI : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty
  have h := @H (Multiplicative ℂ) _ _ (chartedSpaceSelf ℂ)
    (inferInstanceAs (IsManifold (modelWithCornersSelf ℂ ℂ) ⊤ ℂ))
    Empty Empty _ _ _ inferInstance (fun _ => ℂ) _ _
    ⟨fun g _ => OMA_Helpers.f g.toAdd • LinearMap.id⟩
    (by intro i v; simp [OMA_Helpers.f])
    (by intro g h i v; simp [OMA_Helpers.f, Complex.exp_add, mul_assoc]) 0 (1 : ℂ)
  have h' : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ)
      (fun g : ℂ => OMA_Helpers.f g * 1) := h
  rw [mdifferentiable_iff_differentiable] at h'
  exact OMA_Helpers.f_not_diff (by simpa using h')
