import OMAStatements.S_mo_514498
import Mathlib

open OMA.S_mo_514498

theorem OMA.solution : type_of% @OMA.S_mo_514498.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Only scalar lifts in SL(2, C) are +-I
    intro M0 lam hdet
    have hsc : (lam • M0).det = lam ^ 2 * M0.det := by
      rw [Matrix.det_smul, Fintype.card_fin]
    rw [hsc, hdet, mul_neg, mul_one]
    constructor
    · intro h
      have hfac : (lam - Complex.I) * (lam + Complex.I) = 0 := by
        calc (lam - Complex.I) * (lam + Complex.I) = lam ^ 2 + 1 := by
              ring_nf; rw [Complex.I_sq]; ring
          _ = 0 := by linear_combination -h
      rcases mul_eq_zero.mp hfac with hl | hl
      · exact Or.inl (sub_eq_zero.mp hl)
      · exact Or.inr (eq_neg_of_add_eq_zero_left hl)
    · rintro (rfl | rfl) <;> simp [Complex.I_sq]
  · -- (2) Real det = -1 lifts form a Z/2-torsor with purely imaginary trace
    intro M0 hdet
    dsimp only
    let MC : Matrix (Fin 2) (Fin 2) ℂ := M0.map (fun x : ℝ => (x : ℂ))
    have hdetC : MC.det = -1 := by
      have hm : MC.det = ((M0.det : ℝ) : ℂ) := by
        rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp [MC]
      rw [hm, hdet]; simp
    have htrC : MC.trace = (M0.trace : ℂ) := by
      rw [Matrix.trace, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [MC]
    have hdP : (Complex.I • MC).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, hdetC, Complex.I_sq]; norm_num
    have hdM : ((-Complex.I) • MC).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, hdetC]; simp [Complex.I_sq]
    have htP : (Complex.I • MC).trace = Complex.I * (M0.trace : ℂ) := by
      rw [Matrix.trace_smul, htrC, smul_eq_mul]
    have htM : ((-Complex.I) • MC).trace = -Complex.I * (M0.trace : ℂ) := by
      rw [Matrix.trace_smul, htrC, smul_eq_mul]
    have hreP : (Complex.I • MC).trace.re = 0 := by
      rw [htP]; simp [Complex.mul_re]
    have hreM : ((-Complex.I) • MC).trace.re = 0 := by
      rw [htM]; simp [Complex.mul_re]
    have hs1 : (-1 : ℂ) • (Complex.I • MC) = (-Complex.I) • MC := by
      rw [smul_smul]; norm_num
    have hs2 : (-1 : ℂ) • ((-Complex.I) • MC) = Complex.I • MC := by
      rw [smul_smul]; norm_num
    have hne : Complex.I • MC ≠ (-Complex.I) • MC := fun heq => by
      have h0 : (2 * Complex.I) • MC = 0 := by
        ext i j
        have hij := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X i j) heq
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
        linear_combination hij
      have hMC0 : MC = 0 := by
        ext i j
        have hij := congr_arg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X i j) h0
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hij ⊢
        exact (mul_eq_zero.mp hij).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      rw [hMC0, Matrix.det_zero] at hdetC
      norm_num at hdetC
    exact ⟨hdP, hdM, htP, htM, hreP, hreM, hs1, hs2, hne⟩
  · -- (3) Characteristic equation & real hyperbolic gap |r + r⁻¹| > 2
    intro μ hμ
    constructor
    · field_simp [hμ]; ring
    · intro r hr0 hr1 hrm1
      have hsq : 0 < (r - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hr1)
      have hsq' : 0 < (r + 1) ^ 2 := sq_pos_of_ne_zero (by intro h; exact hrm1 (by linarith))
      rcases lt_or_gt_of_ne hr0 with hlt | hgt
      · have hneg : r + r⁻¹ < -2 := by
          have : r ^ 2 + 2 * r + 1 > 0 := by nlinarith
          have hmul : (r + r⁻¹) * r = r ^ 2 + 1 := by field_simp [hr0]
          nlinarith
        rw [abs_of_neg (by linarith)]; linarith
      · have hpos : 2 < r + r⁻¹ := by
          have hmul : (r + r⁻¹) * r = r ^ 2 + 1 := by field_simp [hr0]
          nlinarith
        rw [abs_of_pos (by linarith)]; exact hpos
  · -- (4) Concrete M0 = ![![2, 1], ![1, 0]] witness
    have hd0 : matM0.det = -1 := by
      rw [Matrix.det_fin_two]; unfold matM0; norm_num
    have hdP : (Complex.I • matM0).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, hd0, Complex.I_sq]; norm_num
    have hdM : ((-Complex.I) • matM0).det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, hd0]; simp [Complex.I_sq]
    have htP : (Complex.I • matM0).trace = 2 * Complex.I := by
      rw [Matrix.trace_smul, Matrix.trace, Fin.sum_univ_two]; unfold matM0; norm_num; ring
    have htM : ((-Complex.I) • matM0).trace = -2 * Complex.I := by
      rw [Matrix.trace_smul, Matrix.trace, Fin.sum_univ_two]; unfold matM0; norm_num; ring
    have hμ_eq : (Complex.I * ((1 + Real.sqrt 2 : ℝ) : ℂ)) ^ 2 -
        2 * Complex.I * (Complex.I * ((1 + Real.sqrt 2 : ℝ) : ℂ)) + 1 = 0 := by
      have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      calc (Complex.I * ((1 + Real.sqrt 2 : ℝ) : ℂ)) ^ 2 -
            2 * Complex.I * (Complex.I * ((1 + Real.sqrt 2 : ℝ) : ℂ)) + 1
          = Complex.I ^ 2 * (1 + 2 * ((Real.sqrt 2 : ℝ) : ℂ) + ((Real.sqrt 2 : ℝ) : ℂ) ^ 2) -
            2 * Complex.I ^ 2 * (1 + ((Real.sqrt 2 : ℝ) : ℂ)) + 1 := by push_cast; ring
        _ = 0 := by rw [Complex.I_sq, hsq2]; ring
    have hμ_gt : 1 < ‖Complex.I * ((1 + Real.sqrt 2 : ℝ) : ℂ)‖ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
    exact ⟨hd0, hdP, hdM, htP, htM, hμ_eq, hμ_gt⟩
