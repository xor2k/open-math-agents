import OMAStatements.S_mo_105489

theorem OMA.solution : type_of% @OMA.S_mo_105489.main := by
  intro w h f g hw hs ha
  have hp (z : ℂ) (hz : z ∈ w.source) :
      (deriv w z) ^ (-(h : ℂ)) = (deriv w.symm (w z)) ^ (h : ℂ) := by
    have hc := (hs (w z) (w.map_source hz)).hasDerivAt.comp z
      (hw z hz).hasDerivAt
    have he : id =ᶠ[nhds z] (w.symm ∘ w) := by
      filter_upwards [w.eventually_left_inverse hz] with y hy
      exact hy.symm
    have hm : deriv w.symm (w z) * deriv w z = 1 :=
      (hc.congr_of_eventuallyEq he).deriv.symm.trans (deriv_id z)
    have hn : deriv w z ≠ 0 := by
      intro hz₀
      simp [hz₀] at hm
    rw [eq_inv_of_mul_eq_one_left hm, Complex.cpow_def_of_ne_zero hn,
      Complex.cpow_def_of_ne_zero (inv_ne_zero hn), Complex.log_inv _ (ha z hz),
      mul_neg, neg_mul]
  constructor
  · intro H u hu
    have he := hp (w.symm u) (w.map_target hu)
    rw [w.right_inv hu] at he
    simpa only [w.right_inv hu, he] using H (w.symm u) (w.map_target hu)
  · intro H z hz
    simpa only [w.left_inv hz, hp z hz] using H (w z) (w.map_source hz)
