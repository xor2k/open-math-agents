import OMAStatements.S_mo_137237

open OMA.S_mo_137237

/- In the hyperboloid model the bisector fixes the ratio of the first spatial
coordinate to the time coordinate. This gives a finite instance of the angular
obstruction in Benoît Kloeckner's answer to MathOverflow question 137237. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_137237.main) := by
  intro h
  have heq := h 1 (by norm_num)
  let q := expAtOrigin (1, Real.sqrt 3)
  have hq : q ∈ expAtOrigin '' {v : ℝ × ℝ | v.1 = 1} :=
    ⟨(1, Real.sqrt 3), rfl, rfl⟩
  rw [heq] at hq
  have hd := hq.2.2
  have hr : Real.sqrt ((1 : ℝ) ^ 2 + Real.sqrt 3 ^ 2) = 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      show (1 : ℝ) ^ 2 + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hqCoords :
      q = (Real.cosh 2, Real.sinh 2 / 2, (Real.sinh 2 / 2) * Real.sqrt 3) := by
    change (Real.cosh _, _, _) = _
    simp only [hr, mul_one]
  have hEndpoint : expAtOrigin (2 * 1, 0) = (Real.cosh 2, Real.sinh 2, 0) := by
    have hrEndpoint : Real.sqrt ((2 * 1 : ℝ) ^ 2 + 0 ^ 2) = 2 := by
      rw [show (2 * 1 : ℝ) ^ 2 + 0 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    unfold expAtOrigin
    dsimp only [Prod.fst, Prod.snd]
    rw [hrEndpoint]
    simp
  rw [hqCoords, hEndpoint] at hd
  simp only [hyperbolicDist, one_mul, zero_mul, sub_zero] at hd
  have hcosh : 1 < Real.cosh 2 := Real.one_lt_cosh.mpr (by norm_num)
  have hPairing :
      Real.cosh 2 < Real.cosh 2 * Real.cosh 2 - Real.sinh 2 * (Real.sinh 2 / 2) := by
    nlinarith [Real.cosh_sq_sub_sinh_sq 2, sq_pos_of_pos (sub_pos.mpr hcosh)]
  exact ((Real.arcosh_lt_arcosh (Real.cosh_pos 2)
    ((Real.cosh_pos 2).trans hPairing)).mpr hPairing).ne hd
