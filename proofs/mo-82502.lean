import OMAStatements.S_mo_82502

namespace OMA.H82502
open OMA.S_mo_82502

lemma rad_pos (t : ℝ) : 0 < rad t := Real.sqrt_pos.2 (by positivity)
lemma rad_sq (t : ℝ) : rad t ^ 2 = 1 + t^2 := Real.sq_sqrt (by positivity)

lemma hd_rad (t : ℝ) : HasDerivAt rad (t / rad t) t := by
  have h0 : (1 + t^2) ≠ 0 := by positivity
  have h := ((hasDerivAt_pow 2 t).const_add 1).sqrt h0
  have := rad_pos t
  refine h.congr_deriv ?_
  unfold rad at *
  field_simp
  norm_num

lemma add_rad_pos (t : ℝ) : 0 < t + rad t := by
  have h1 := rad_pos t
  have h2 := rad_sq t
  by_contra h
  nlinarith

lemma hd_ash (t : ℝ) : HasDerivAt ash (1 / rad t) t := by
  have h := ((hasDerivAt_id' t).add (hd_rad t)).log (ne_of_gt (add_rad_pos t))
  refine h.congr_deriv ?_
  have h1 := rad_pos t
  have h2 := add_rad_pos t
  simp only [Pi.add_apply]
  field_simp
  ring

lemma hd_f (t : ℝ) : HasDerivAt f (ash t) t := by
  have h := (((hasDerivAt_id' t).mul (hd_ash t))).sub (hd_rad t)
  refine h.congr_deriv ?_
  have h1 := rad_pos t
  field_simp
  ring

lemma hd_g (t : ℝ) : HasDerivAt g (rad t) t := by
  have h := ((((hasDerivAt_id' t).mul (hd_rad t))).add (hd_ash t)).div_const 2
  refine h.congr_deriv ?_
  have h1 := rad_pos t
  have h2 := rad_sq t
  field_simp
  nlinarith

lemma hd_lin (b c t : ℝ) : HasDerivAt (fun t => b + c*t) c t := by
  simpa using ((hasDerivAt_id' t).const_mul c).const_add b

lemma hd_pos (r s c b t : ℝ) (hc : 0 < c) : HasDerivAt (pos r s c b) (vel r s c b t) t := by
  have h1 := (hd_f (b+c*t)).comp t (hd_lin b c t)
  have h2 := (hd_g (b+c*t)).comp t (hd_lin b c t)
  have h := ((h1.const_mul r).add (h2.const_mul s)).div_const (c^2)
  refine h.congr_deriv ?_
  simp only [vel]
  field_simp

lemma hd_vel (r s c b t : ℝ) (hc : 0 < c) : HasDerivAt (vel r s c b) (acc r s c b t) t := by
  have h1 := (hd_ash (b+c*t)).comp t (hd_lin b c t)
  have h2 := (hd_rad (b+c*t)).comp t (hd_lin b c t)
  have h := ((h1.const_mul r).add (h2.const_mul s)).div_const c
  refine h.congr_deriv ?_
  have := rad_pos (b + c*t)
  simp only [acc]
  field_simp

lemma const_of (w : ℝ → ℝ) (T : ℝ) (h : ∀ t ∈ Set.Icc 0 T, HasDerivAt w 0 t) :
    ∀ t ∈ Set.Icc 0 T, w t = w 0 := by
  apply constant_of_has_deriv_right_zero
  · intro t ht; exact (h t ht).continuousAt.continuousWithinAt
  · intro t ht; exact (h t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt

end OMA.H82502

open OMA.H82502 OMA.S_mo_82502 in
theorem OMA.solution : type_of% @OMA.S_mo_82502.main := by
  intro r s c b T x₀ v₀ x₁ v₁ hc hT
  constructor
  · rintro ⟨x, v, hx0, hv0, hxT, hvT, hd⟩
    have hw := const_of (fun t => v t - vel r s c b t) T (fun t ht =>
      ((hd t ht).2.sub (hd_vel r s c b t hc)).congr_deriv (by ring))
    have hTm : T ∈ Set.Icc 0 T := ⟨hT, le_rfl⟩
    have hwT : v T - vel r s c b T = v 0 - vel r s c b 0 := hw T hTm
    have hy := const_of (fun t => x t - pos r s c b t - (v₀ - vel r s c b 0) * t) T
      (fun t ht => by
        have e := (((hd t ht).1.sub (hd_pos r s c b t hc)).sub
          ((hasDerivAt_id' t).const_mul (v₀ - vel r s c b 0)))
        refine e.congr_deriv ?_
        have : v t - vel r s c b t = v 0 - vel r s c b 0 := hw t ht
        rw [← hv0]; linarith)
    have hyT : x T - pos r s c b T - (v₀ - vel r s c b 0) * T
        = x 0 - pos r s c b 0 - (v₀ - vel r s c b 0) * 0 := hy T hTm
    constructor
    · rw [← hvT, ← hv0]; linarith
    · rw [← hxT, ← hx0]; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨fun t => x₀ + (v₀ - vel r s c b 0) * t + pos r s c b t - pos r s c b 0,
      fun t => v₀ + vel r s c b t - vel r s c b 0, by simp, by simp, by rw [h2], by rw [h1],
      fun t _ => ⟨?_, ?_⟩⟩
    · have e := ((((hasDerivAt_id' t).const_mul (v₀ - vel r s c b 0)).const_add x₀).add
        (hd_pos r s c b t hc)).sub_const (pos r s c b 0)
      exact e.congr_deriv (by ring)
    · have e := ((hd_vel r s c b t hc).const_add v₀).sub_const (vel r s c b 0)
      exact e
