import OMAStatements.S_mo_370425

theorem OMA.solution : type_of% @OMA.S_mo_370425.main := by
  intro A _ _ _ _ W hW f g
  rcases hW with hHermitian | hPositive
  · simpa only [star_mul, star_star] using hHermitian (star g * f)
  · -- A real diagonal forces the sum of the two cross terms to be real.
    have cross_im (x y : A) :
        (W (star x * y)).im + (W (star y * x)).im = 0 := by
      simpa only [star_add, add_mul, mul_add, map_add, Complex.add_im,
        (hPositive x).2, (hPositive y).2, zero_add, add_zero, add_comm] using
        (hPositive (x + y)).2
    have him := cross_im f g
    have hre := cross_im f (Complex.I • g)
    simp only [mul_smul_comm, star_smul, smul_mul_assoc, map_smul,
      smul_eq_mul, Complex.star_def, Complex.conj_I, neg_mul,
      Complex.I_mul_im, Complex.neg_im] at hre
    apply Complex.ext
    · rw [Complex.star_def, Complex.conj_re]
      linarith only [hre]
    · rw [Complex.star_def, Complex.conj_im]
      linarith only [him]
