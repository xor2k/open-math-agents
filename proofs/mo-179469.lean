import OMAStatements.S_mo_179469

namespace OMA.Helper
open OMA.S_mo_179469

lemma geo_flat (w : ℝ → ℝ) (h0 : w 0 = 1) (h1 : deriv w 0 = 0) :
    Geo w id (fun _ => 0) := by
  refine ⟨differentiable_id, differentiable_const _, ⟨1, fun t => by simp [h0]⟩, fun t => ?_, fun t => by simp [h0]⟩
  simp only [deriv_const', h1, mul_zero, zero_mul]
  exact hasDerivAt_const _ _

lemma jac_sin (w : ℝ → ℝ) (h0 : w 0 = 1) (h2 : deriv (deriv w) 0 = -1) : Jac w Real.sin := by
  refine ⟨Real.differentiable_sin, fun t => ?_⟩
  rw [h0, h2, Real.deriv_sin]
  simpa using Real.hasDerivAt_cos t

lemma f_deriv : deriv f = fun y => -y + 4*y^3 := by
  funext y
  have h : HasDerivAt f (0 - ((2:ℕ):ℝ) * y ^ (2 - 1) / 2 + ((4:ℕ):ℝ) * y ^ (4 - 1)) y :=
    ((hasDerivAt_const y (1:ℝ)).sub ((hasDerivAt_pow 2 y).div_const 2)).add (hasDerivAt_pow 4 y)
  rw [h.deriv]
  push_cast
  ring

lemma f_deriv2 : deriv (deriv f) 0 = -1 := by
  rw [f_deriv]
  have h : HasDerivAt (fun y : ℝ => -y + 4*y^3) (-1 + 4 * (((3:ℕ):ℝ) * (0:ℝ) ^ (3 - 1))) 0 :=
    ((hasDerivAt_id (0:ℝ)).neg).add ((hasDerivAt_pow 3 (0:ℝ)).const_mul 4)
  rw [h.deriv]
  norm_num

lemma f_pos (y : ℝ) : 0 < f y := by
  unfold f
  nlinarith [sq_nonneg (y^2 - 1/4)]

lemma f0 : f 0 = 1 := by unfold f; norm_num

lemma f1 : deriv f 0 = 0 := by rw [f_deriv]; norm_num

lemma no_periodic : ¬ ∃ (x y : ℝ → ℝ) (T : ℝ), 0 < T ∧ Geo f x y ∧ Function.Periodic x T ∧ Function.Periodic y T := by
  rintro ⟨x, y, T, hT, ⟨hx, hy, ⟨c, hc⟩, -, hu⟩, px, py⟩
  obtain ⟨t, -, ht⟩ := exists_deriv_eq_zero hT hx.continuous.continuousOn (by simpa using (px 0).symm)
  have hc0 : c = 0 := by rw [← hc t, ht, mul_zero]
  obtain ⟨s, -, hs⟩ := exists_deriv_eq_zero hT hy.continuous.continuousOn (by simpa using (py 0).symm)
  have hpos : 0 < f (y s) := f_pos _
  have h1 := hc s
  rw [hc0] at h1
  have hxs : deriv x s = 0 := by
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h (by positivity)
    · exact h
  have h2 := hu s
  rw [hs, hxs] at h2
  norm_num at h2

end OMA.Helper

open OMA.Helper OMA.S_mo_179469 in
theorem OMA.solution : type_of% @OMA.S_mo_179469.main := by
  refine ⟨⟨⟨?_, f_pos⟩, geo_flat f f0 f1, ⟨Real.sin, jac_sin f f0 f_deriv2, Real.sin_zero, Real.sin_pi, by simp⟩, no_periodic⟩, ?_⟩
  · unfold f; fun_prop
  · intro w _ _ h0 h1 h2
    refine ⟨id, fun _ => 0, Real.sin, geo_flat w h0 h1, fun _ => rfl, fun t => AddCircle.coe_add_period _ _, jac_sin w h0 h2, Real.sin_periodic, Real.sin_zero, by simp⟩
