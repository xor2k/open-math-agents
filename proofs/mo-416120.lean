import OMAStatements.S_mo_416120

theorem OMA.solution : type_of% @OMA.S_mo_416120.main := by
  intro E _ _ T _ hnorm hinvariant
  have hinner (x y : E) : (inner ℂ (T x) (T y)).re = (inner ℂ x y).re := by
    change RCLike.re (inner ℂ (T x) (T y)) = RCLike.re (inner ℂ x y)
    simp only [re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← map_add, hnorm]
  have hnormI (x : E) : ‖Complex.I • x‖ = ‖x‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  have hsign (y : E) : T (Complex.I • y) = Complex.I • T y ∨
      T (Complex.I • y) = -(Complex.I • T y) := by
    have hsquare := hinvariant (Complex.I • y) y
    simp only [hinner] at hsquare
    have hself : (inner ℂ (Complex.I • y) (Complex.I • y)).re = ‖y‖ ^ 2 := by
      calc
        _ = ‖Complex.I • y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
        _ = _ := by rw [hnormI]
    rw [hself] at hsquare
    have hsq : (inner ℂ (T (Complex.I • y)) (Complex.I • T y)).re ^ 2 = (‖y‖ ^ 2) ^ 2 := by
      linarith only [hsquare]
    have hleft : ‖T (Complex.I • y)‖ = ‖y‖ := (hnorm _).trans (hnormI y)
    have hright : ‖Complex.I • T y‖ = ‖y‖ := (hnormI _).trans (hnorm y)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · left
      apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ)
      · rw [hleft, hright]
      · rw [hright]
        exact h
    · right
      apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ)
      · rw [norm_neg, hleft, hright]
      · rw [norm_neg, hright, inner_neg_right, map_neg]
        change -(inner ℂ (T (Complex.I • y)) (Complex.I • T y)).re = ‖y‖ ^ 2
        rw [h, neg_neg]
  have hglobal : (∀ x : E, T (Complex.I • x) = Complex.I • T x) ∨
      (∀ x : E, T (Complex.I • x) = -(Complex.I • T x)) := by
    classical
    by_cases h : ∀ x : E, T (Complex.I • x) = Complex.I • T x
    · exact Or.inl h
    · obtain ⟨x, hx⟩ := not_forall.mp h
      have hxneg := (hsign x).resolve_left hx
      right
      intro y
      by_contra hy
      have hypos := (hsign y).resolve_right hy
      rcases hsign (x + y) with hxy | hxy
      · simp only [smul_add, map_add, hypos] at hxy
        exact hx (add_right_cancel hxy)
      · simp only [smul_add, map_add, neg_add, hxneg] at hxy
        exact hy (add_left_cancel hxy)
  have hreal (r : ℝ) (x : E) : T ((r : ℂ) • x) = (r : ℂ) • T x := by
    simpa only [Complex.coe_smul] using T.map_smul r x
  have hdecomp (z : ℂ) (x : E) :
      z • x = (z.re : ℂ) • x + (z.im : ℂ) • (Complex.I • x) := by
    calc
      z • x = ((z.re : ℂ) + z.im * Complex.I) • x := by rw [Complex.re_add_im]
      _ = _ := by rw [add_smul, mul_smul]
  rcases hglobal with h | h
  · left
    intro z x
    calc
      T (z • x) = (z.re : ℂ) • T x + (z.im : ℂ) • (Complex.I • T x) := by
        rw [hdecomp z x, map_add, hreal, hreal, h]
      _ = z • T x := (hdecomp z (T x)).symm
  · right
    intro z x
    have hconj : (starRingEnd ℂ) z = (z.re : ℂ) + z.im * (-Complex.I) := by
      calc
        (starRingEnd ℂ) z = (starRingEnd ℂ) ((z.re : ℂ) + z.im * Complex.I) := by
          rw [Complex.re_add_im]
        _ = _ := by rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    rw [hdecomp z x, map_add, hreal, hreal, h, hconj, add_smul, mul_smul, neg_smul]
