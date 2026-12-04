import OMAStatements.S_mo_471239

open OMA.S_mo_471239

theorem OMA.solution : type_of% @OMA.S_mo_471239.main := by
  constructor
  · intro x y
    have hpos : 0 < 1 + x ^ 2 + y ^ 2 := by positivity
    have hx : HasDerivAt (fun t : ℝ => 1 + t ^ 2 + y ^ 2) (2 * x) x := by
      convert (((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).pow 2)).add
        (hasDerivAt_const x (y ^ 2))) using 1 <;> first | rfl | (simp only [id_eq] <;> ring)
    have hy : HasDerivAt (fun t : ℝ => 1 + x ^ 2 + t ^ 2) (2 * y) y := by
      convert ((hasDerivAt_const y (1 + x ^ 2)).add ((hasDerivAt_id y).pow 2))
        using 1 <;> first | rfl | (simp only [id_eq] <;> ring)
    have hQ := ((hasDerivAt_id x).div hx hpos.ne').deriv
    have hP := ((hasDerivAt_id y).neg.div hy hpos.ne').deriv
    change deriv (fun t : ℝ => t / (1 + t ^ 2 + y ^ 2)) x =
      (1 * (1 + x ^ 2 + y ^ 2) - x * (2 * x)) / (1 + x ^ 2 + y ^ 2) ^ 2 at hQ
    change deriv (fun t : ℝ => -t / (1 + x ^ 2 + t ^ 2)) y =
      (-1 * (1 + x ^ 2 + y ^ 2) - (-y) * (2 * y)) / (1 + x ^ 2 + y ^ 2) ^ 2 at hP
    rw [curl, hQ, hP]
    field_simp [hpos.ne', Real.pi_ne_zero] <;> ring
  · intro x y h
    let r : ℝ := x ^ 2 + y ^ 2
    have hr : 0 < r := h
    have hs : 0 < 1 + r := by positivity
    have hchart : 1 + (x / r) ^ 2 + (-y / r) ^ 2 = (1 + r) / r := by
      field_simp [hr.ne'] <;> dsimp [r] <;> ring
    have hden : 1 + x ^ 2 + y ^ 2 = 1 + r := by
      dsimp [r]
      ring
    rw [hden, hchart]
    field_simp [hr.ne', hs.ne', Real.pi_ne_zero] <;> ring
