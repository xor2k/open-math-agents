import OMAStatements.S_mo_328488

open Complex Matrix OMA.S_mo_328488

/-- In dimension two, the Fourier identities hold for anticommuting involutions,
including ones that fail to be self-adjoint. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328488.main) := by
  intro h
  let A : Square 2 := !![1, 0; 0, -1]
  let B : Square 2 := !![0, 2; 1 / 2, 0]
  let U : Fin 2 → Square 2 := ![B, A]
  have hphase : phase 2 = -1 := by
    rw [phase, show 2 * (Real.pi : ℂ) / (↑(2 : ℕ) : ℂ) = Real.pi by
      push_cast
      ring, Complex.exp_pi_mul_I]
  let c : ℂ := Complex.exp ((Real.pi : ℂ) / (↑(1 : ℝ) : ℂ) * I) /
    (Real.sqrt 2 : ℂ)
  have hc : c ^ 2 = 1 / 2 := by
    have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    simp [c, Complex.exp_pi_mul_I, div_pow, hs]
  have hU : ∀ k, U k ^ 2 = 1 := by
    intro k
    fin_cases k <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [U, A, B, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hplus : (B + A) ^ 2 = (2 : ℂ) • (1 : Square 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hminus : (B - A) ^ 2 = (2 : ℂ) • (1 : Square 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [A, B, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hFourier : ∀ l : Fin 2,
      (c • (∑ k : Fin 2, phase 2 ^ (k.val * l.val) • U k)) ^ 2 = 1 := by
    intro l
    rw [smul_pow, hc, Fin.sum_univ_two]
    fin_cases l
    · change (1 / 2 : ℂ) •
        ((phase 2 ^ (0 * 0) • B) + (phase 2 ^ (1 * 0) • A)) ^ 2 = 1
      norm_num [hplus, smul_smul]
    · change (1 / 2 : ℂ) •
        ((phase 2 ^ (0 * 1) • B) + (phase 2 ^ (1 * 1) • A)) ^ 2 = 1
      norm_num [hphase, ← sub_eq_add_neg, hminus, smul_smul]
  obtain ⟨P, _, _, _, hshift⟩ := h 2 (by decide) 1 U (by norm_num) hU hFourier
  let S : Square 2 := of (fun i j => if j.val = (i.val + 1) % 2 then 1 else 0)
  change B = P * S * Pᴴ at hshift
  have hS : Sᴴ = S := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [S, Matrix.conjTranspose_apply]
  have hB : Bᴴ = B := by
    calc
      Bᴴ = (P * S * Pᴴ)ᴴ := congrArg Matrix.conjTranspose hshift
      _ = P * S * Pᴴ := by simp [Matrix.conjTranspose_mul, hS, mul_assoc]
      _ = B := hshift.symm
  have hentry := congrArg (fun M : Square 2 => M 0 1) hB
  norm_num [B, Matrix.conjTranspose_apply] at hentry
