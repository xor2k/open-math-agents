import OMAStatements.S_mo_142570

theorem OMA.solution : type_of% @OMA.S_mo_142570.main := by
  rintro ⟨D, m, hm, he, hchain⟩
  have hdouble :
      (fun t : ℝ => Complex.exp (Complex.I * (2 : ℝ) * (t : ℂ))) =
        (fun t : ℝ => (Complex.exp (Complex.I * (t : ℂ))) ^ 2) := by
    funext t
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsingle : D (fun t => Complex.exp (Complex.I * (t : ℂ))) 0 = m 1 := by
    simpa using he 1 0
  rw [← hdouble, he 2 0, hsingle] at hchain
  have hscale : m 2 = 2 * m 1 := by simpa using hchain
  have hsquare : Complex.I * 2 = 4 * Complex.I := calc
    Complex.I * 2 = (m 2) ^ 2 := by simpa using (hm 2).symm
    _ = 4 * (m 1) ^ 2 := by rw [hscale]; ring
    _ = 4 * Complex.I := by rw [show (m 1) ^ 2 = Complex.I by simpa using hm 1]
  have him := congrArg Complex.im hsquare
  norm_num [Complex.mul_im] at him
