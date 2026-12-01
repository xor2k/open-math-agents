import OMAStatements.S_arxiv_2507_08970

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_08970.main := by
  intro l M hl hM
  let x := M 0 0
  let y := M 1 0
  have hg : 0 < x.gcd y := by
    apply Nat.pos_of_ne_zero
    intro h
    obtain ⟨hx, hy⟩ := Int.gcd_eq_zero_iff.mp h
    change M 0 0 = 0 at hx
    change M 1 0 = 0 at hy
    rw [Matrix.det_fin_two, hx, hy, zero_mul, mul_zero, sub_zero] at hM
    exact (ne_of_gt hl) hM.symm
  let a : ℤ := x.gcd y
  obtain ⟨p, q, hpq, hx, hy⟩ := Int.exists_gcd_one hg
  change x = p * a at hx
  change y = q * a at hy
  let u := p.gcdA q
  let v := p.gcdB q
  have hbezout : p * u + q * v = 1 := by
    simpa [hpq, u, v] using (Int.gcd_eq_gcd_ab p q).symm
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![u, v; -q, p]
  have hU : U.det = 1 := by
    dsimp only [U]
    rw [Matrix.det_fin_two_of]
    linear_combination hbezout
  let b := (U * M) 0 1
  let d := (U * M) 1 1
  have htri : U * M = !![a, b; 0, d] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      change u * x + v * y = a
      rw [hx, hy]
      linear_combination a * hbezout
    · rfl
    · simp only [Matrix.mul_apply, Fin.sum_univ_two]
      change -q * x + p * y = 0
      rw [hx, hy]
      ring
    · rfl
  refine ⟨U, hU, a, b, d, Int.natCast_pos.mpr hg, ?_, htri⟩
  have hdet := congrArg Matrix.det htri
  rw [Matrix.det_mul, hU, one_mul, hM, Matrix.det_fin_two_of, mul_zero, sub_zero] at hdet
  exact hdet.symm
