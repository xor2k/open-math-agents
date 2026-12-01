import OMAStatements.S_arxiv_1904_01188

open OMA.S_arxiv_1904_01188

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_01188.main := by
  intro k _ y z _ _
  have hmode : greenKernel (k : ℝ) y z = greenKernel |(k : ℝ)| y z := by
    rcases le_total 0 (k : ℝ) with h | h
    · rw [abs_of_nonneg h]
    · simp [abs_of_nonpos h, greenKernel, neg_mul, Real.sinh_neg]
  rw [hmode]
  generalize |(k : ℝ)| = q
  let a := q * (1 - max y z)
  let b := q * min y z
  have hsum : a + b = q + -q * |y - z| := by
    rw [← max_sub_min_eq_abs']
    dsimp [a, b]
    ring
  have hdiff : a + -b = q + -q * (y + z) := by
    rw [← min_add_max y z]
    dsimp [a, b]
    ring
  have hneg (x : ℝ) : -(q + -q * x) = -q + q * x := by ring
  have hproduct : Real.sinh a * Real.sinh b =
      (Real.exp (a + b) + Real.exp (-(a + b)) -
        Real.exp (a + -b) - Real.exp (-(a + -b))) / 4 := by
    simp only [Real.sinh_eq, neg_add_rev, neg_neg, Real.exp_add]
    ring
  change Real.sinh a * Real.sinh b / (q * Real.sinh q) = _
  rw [hproduct, hsum, hdiff, hneg, hneg, div_div, mul_assoc]
  simp only [Real.exp_add]
