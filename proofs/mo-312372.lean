import OMAStatements.S_mo_312372

open Real MeasureTheory

private theorem complexGaussianIntegral (a : ℝ) (ha : 0 < a) :
    (∫ z : ℂ, Real.exp (-a * ‖z‖ ^ 2)) = π / a := by
  calc
    (∫ z : ℂ, Real.exp (-a * ‖z‖ ^ 2)) =
        ∫ p : ℝ × ℝ, Real.exp (-a * p.1 ^ 2) * Real.exp (-a * p.2 ^ 2) := by
      rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
        Complex.measurableEquivRealProd.symm.measurableEmbedding]
      apply integral_congr_ae
      filter_upwards with p
      rw [← Real.exp_add, Complex.sq_norm]
      simp only [Complex.measurableEquivRealProd_symm_apply, Complex.normSq_apply]
      congr 1
      ring
    _ = π / a := by
      let g : ℝ → ℝ := fun x => Real.exp (-a * x ^ 2)
      rw [Measure.volume_eq_prod, integral_prod_mul g g]
      change (∫ x : ℝ, Real.exp (-a * x ^ 2)) * (∫ x : ℝ, Real.exp (-a * x ^ 2)) = π / a
      rw [integral_gaussian, ← pow_two, Real.sq_sqrt (div_pos Real.pi_pos ha).le]

private theorem completeSquare (a b : ℝ) (ha : a ≠ 0) (z w : ℂ) :
    -a * ‖z‖ ^ 2 + 2 * b * (z * w).re =
      b * (b / a) * ‖w‖ ^ 2 - a * ‖z - (↑(b / a) : ℂ) * star w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, zero_mul, sub_zero]
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_312372.main := by
  intro σ s C0 N r hσ hs
  let R : ℝ := ∑ k, ‖r k‖ ^ 2
  let b : ℝ := 1 / (2 * σ ^ 2)
  let a : ℝ := (N : ℝ) * b + 1 / (2 * s ^ 2)
  have ha : 0 < a := by dsimp [a, b]; positivity
  refine ⟨C0 / (2 * s ^ 2 * a) * Real.exp (-b * R), b / a, ?_⟩
  intro Y θc
  let w : ℂ := Y * Complex.exp (-(θc * Complex.I))
  let c : ℂ := (↑(b / a) : ℂ) * star w
  have hw : ‖w‖ = ‖Y‖ := by
    dsimp only [w]
    rw [← neg_mul, ← Complex.ofReal_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  let K : ℝ := C0 / (s ^ 2 * (2 * π)) * Real.exp (-b * R + b * (b / a) * ‖Y‖ ^ 2)
  let F : ℂ → ℝ := fun z => K * Real.exp (-a * ‖z - c‖ ^ 2)
  calc
    -- The radial factor is the Jacobian for planar Lebesgue measure.
    _ = ∫ p in Complex.polarCoord.target, p.1 • F (Complex.polarCoord.symm p) := by
      rw [Complex.polarCoord_target]
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) (fun p _ => ?_)
      let z : ℂ := Complex.polarCoord.symm p
      have hz : z = (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) := by
        dsimp only [z]
        rw [Complex.exp_ofReal_mul_I, Complex.polarCoord_symm_apply]
      have hcross : (Y * z * Complex.exp (-(θc * Complex.I))).re = (z * w).re := by
        congr 1
        dsimp [w]
        ring
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← hz, hcross]
      have hrad : p.1 ^ 2 = ‖z‖ ^ 2 := by
        dsimp only [z]
        rw [Complex.norm_polarCoord_symm, sq_abs]
      have hexponent :
          -b * (R - 2 * (z * w).re + (N : ℝ) * ‖z‖ ^ 2) + -p.1 ^ 2 / (2 * s ^ 2) =
            (-b * R + b * (b / a) * ‖Y‖ ^ 2) + -a * ‖z - c‖ ^ 2 := by
        rw [hrad, ← hw]
        calc
          _ = -b * R + (-a * ‖z‖ ^ 2 + 2 * b * (z * w).re) := by dsimp [a]; ring
          _ = _ := by rw [completeSquare a b ha.ne' z w]; ring
      dsimp only [F, K, smul_eq_mul]
      calc
        _ = p.1 * (C0 / (s ^ 2 * (2 * π))) *
            (Real.exp (-b * (R - 2 * (z * w).re + (N : ℝ) * ‖z‖ ^ 2)) *
              Real.exp (-p.1 ^ 2 / (2 * s ^ 2))) := by ring
        _ = _ := by
          rw [← Real.exp_add, hexponent, Real.exp_add]
          ring
    _ = ∫ z : ℂ, F z := Complex.integral_comp_polarCoord_symm F
    _ = K * (π / a) := by
      dsimp only [F]
      rw [integral_const_mul, integral_sub_right_eq_self (fun z : ℂ => Real.exp (-a * ‖z‖ ^ 2)),
        complexGaussianIntegral a ha]
    _ = _ := by
      have hcoeff : b * (b / a) = (b / a) / (2 * σ ^ 2) := by dsimp [b]; ring
      dsimp only [K]
      rw [Real.exp_add, hcoeff]
      field_simp [hs.ne', Real.pi_ne_zero, ha.ne']
