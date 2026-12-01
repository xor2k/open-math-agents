import OMAStatements.S_mo_62390

open OMA.S_mo_62390

private def diagSum (A : Mat 2) : ℂ := A 0 0 + A 1 1

private def diagDiff (A : Mat 2) : ℂ := A 0 0 - A 1 1

/-- Give the trace coordinate less weight than the traceless coordinates. -/
private def weightedPair (A B : Mat 2) : ℂ :=
  star (diagSum A) * diagSum B + 2 * (star (diagDiff A) * diagDiff B) +
    4 * (star (A 0 1) * B 0 1) + 4 * (star (A 1 0) * B 1 0)

private theorem re_star_mul_self (z : ℂ) :
    (star z * z).re = Complex.normSq z := by
  change (starRingEnd ℂ z * z).re = _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

private def counterexampleForm : HermitianForm 2 where
  pair := weightedPair
  add_right := by
    intro A B C
    simp only [weightedPair, diagSum, diagDiff, Matrix.add_apply]
    ring
  smul_right := by
    intro z A B
    simp only [weightedPair, diagSum, diagDiff, Matrix.smul_apply, smul_eq_mul]
    ring
  conjugate_symmetry := by
    intro A B
    simp only [weightedPair, star_add, star_mul, star_star, star_ofNat]
    ring
  positive := by
    intro A hA
    have htr := Complex.normSq_nonneg (diagSum A)
    have hdiff := Complex.normSq_nonneg (diagDiff A)
    have h01 := Complex.normSq_nonneg (A 0 1)
    have h10 := Complex.normSq_nonneg (A 1 0)
    simp only [weightedPair, Complex.add_re, Complex.mul_re (2 : ℂ),
      Complex.mul_re (4 : ℂ), Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, re_star_mul_self]
    by_contra! h
    have ht : diagSum A = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have hd : diagDiff A = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have h01' : A 0 1 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have h10' : A 1 0 = 0 := Complex.normSq_eq_zero.mp (by linarith)
    have h00' : A 0 0 = 0 := by
      unfold diagSum at ht
      unfold diagDiff at hd
      linear_combination (ht + hd) / 2
    have h11' : A 1 1 = 0 := by
      unfold diagSum at ht
      unfold diagDiff at hd
      linear_combination (ht - hd) / 2
    apply hA
    ext i j
    fin_cases i <;> fin_cases j <;> simpa using (by assumption : A _ _ = 0)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62390.main) := by
  intro h
  obtain ⟨X, Y, hXY, hYX, horth⟩ := h 2 counterexampleForm
  let P : Mat 2 := Matrix.of fun i j => X 0 i * Y j 0
  let Q : Mat 2 := Matrix.of fun i j => X 1 i * Y j 1
  have htr : diagSum P = 1 := by
    have he := congrArg (fun A : Mat 2 => A 0 0) hXY
    simpa [diagSum, P, Matrix.mul_apply, Fin.sum_univ_two] using he
  have hdet : P 0 0 * P 1 1 = P 0 1 * P 1 0 := by
    dsimp [P]
    ring
  have hsum : P + Q = 1 := by
    ext i j
    have he := congrArg (fun A : Mat 2 => A j i) hYX
    simpa [P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      eq_comm, mul_comm] using he
  have hzero : weightedPair P Q = 0 := horth 0 1 (by decide)
  have hQ : Q = 1 - P := by
    calc
      Q = (P + Q) - P := by abel
      _ = 1 - P := by rw [hsum]
  have htrQ : diagSum Q = 1 := by
    rw [hQ]
    simp only [diagSum, Matrix.sub_apply, Matrix.one_apply_eq]
    unfold diagSum at htr
    linear_combination -htr
  have hdiffQ : diagDiff Q = -diagDiff P := by
    rw [hQ]
    simp only [diagDiff, Matrix.sub_apply, Matrix.one_apply_eq]
    ring
  have h01Q : Q 0 1 = -P 0 1 := by
    rw [hQ, Matrix.sub_apply, Matrix.one_apply_ne (by decide), zero_sub]
  have h10Q : Q 1 0 = -P 1 0 := by
    rw [hQ, Matrix.sub_apply, Matrix.one_apply_ne (by decide), zero_sub]
  -- Orthogonality would make the traceless contribution equal to the trace contribution.
  have hnorm : 2 * Complex.normSq (diagDiff P) +
      4 * Complex.normSq (P 0 1) + 4 * Complex.normSq (P 1 0) = 1 := by
    simp only [weightedPair, htr, htrQ, star_one, mul_one, hdiffQ, h01Q, h10Q] at hzero
    have hr := congrArg Complex.re hzero
    simp only [mul_neg, Complex.add_re, Complex.neg_re, Complex.one_re, Complex.zero_re,
      Complex.mul_re (2 : ℂ), Complex.mul_re (4 : ℂ), Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, re_star_mul_self] at hr
    linarith
  -- The rank-one identity forces the traceless contribution to be at least twice as large.
  have hdisc : diagDiff P * diagDiff P + 4 * (P 0 1 * P 1 0) = 1 := by
    calc
      _ = diagSum P ^ 2 := by
        rw [← hdet]
        unfold diagDiff diagSum
        ring
      _ = 1 := by rw [htr, one_pow]
  have hre := congrArg Complex.re hdisc
  simp only [Complex.add_re, Complex.mul_re (4 : ℂ), Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero, Complex.mul_re, Complex.one_re] at hre
  simp only [Complex.normSq_apply] at hnorm
  nlinarith only [hre, hnorm, sq_nonneg (diagDiff P).im,
    sq_nonneg ((P 0 1).re - (P 1 0).re), sq_nonneg ((P 0 1).im + (P 1 0).im)]
