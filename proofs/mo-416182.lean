import OMAStatements.S_mo_416182

open OMA.S_mo_416182

lemma det_toReal_mo (u : Mat ℤ) : (toReal u).det = (u.det : ℝ) := by
  simp [toReal, Matrix.det_fin_two, Matrix.map_apply]

lemma det_smul_mo (t : ℝ) (a : Mat ℝ) : (t • a).det = t ^ 2 * a.det := by
  simp only [Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_416182.main := by
  intro N _
  constructor
  · intro a b ha hb
    constructor
    · rintro ⟨u, hu, hN, hab⟩
      exact ⟨1, u, one_ne_zero, Or.inl hu, hN, by simpa using hab⟩
    · rintro ⟨t, u, _, hu, hN, hab⟩
      have hd : 1 = t ^ 2 * (u.det : ℝ) := by
        calc
          1 = b.det := hb.symm
          _ = t ^ 2 * (u.det : ℝ) := by
            rw [hab, det_smul_mo, Matrix.det_mul, det_toReal_mo, ha, mul_one]
      have hu' : u.det = 1 := by
        rcases hu with hu | hu
        · exact hu
        · rw [hu] at hd
          norm_num at hd
          nlinarith [sq_nonneg t]
      have ht : t = 1 ∨ t = -1 := by
        rw [hu'] at hd
        norm_num at hd
        rcases mul_eq_zero.mp (show (t - 1) * (t + 1) = 0 by nlinarith) with h | h
        · left
          linarith
        · right
          linarith
      rcases ht with rfl | rfl
      · exact ⟨u, hu', hN, by simpa using hab⟩
      · refine ⟨-u, ?_, ?_, ?_⟩
        · simpa [Matrix.det_fin_two] using hu'
        · simpa using dvd_neg.mpr hN
        · have hm : toReal (-u) = -toReal u := by
            ext i j
            simp [toReal, Matrix.map_apply]
          simpa [hm] using hab
  · intro b hb
    let u : Mat ℤ := Matrix.diagonal ![if 0 < b.det then 1 else -1, 1]
    have hu : u.det = if 0 < b.det then 1 else -1 := by
      simp [u, Matrix.det_fin_two]
    have hN : (N : ℤ) ∣ u 1 0 := by
      simp [u]
    let v := toReal u
    have hv : v.det = if 0 < b.det then 1 else -1 := by
      rw [det_toReal_mo, hu]
      split <;> norm_num
    have hvv : v * v = 1 := by
      have hd : v = Matrix.diagonal ![if 0 < b.det then 1 else -1, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> by_cases h : 0 < b.det <;>
          simp [v, toReal, u, h]
      rw [hd, Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> by_cases h : 0 < b.det <;>
        simp [h]
    let c := v * b
    have hc : 0 < c.det := by
      change 0 < (v * b).det
      rw [Matrix.det_mul, hv]
      split_ifs with h
      · simpa using h
      · simpa using (lt_of_le_of_ne (le_of_not_gt h) hb)
    let t := Real.sqrt c.det
    have ht : 0 < t := Real.sqrt_pos.2 hc
    have ht2 : t ^ 2 = c.det := Real.sq_sqrt hc.le
    refine ⟨t⁻¹ • c, ?_, t, u, ht.ne', ?_, hN, ?_⟩
    · rw [det_smul_mo, inv_pow, ← ht2, inv_mul_cancel₀ (pow_ne_zero _ ht.ne')]
    · rw [hu]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    · change b = t • (v * (t⁻¹ • (v * b)))
      rw [mul_smul_comm, smul_smul, mul_inv_cancel₀ ht.ne', one_smul,
        ← Matrix.mul_assoc, hvv, Matrix.one_mul]
