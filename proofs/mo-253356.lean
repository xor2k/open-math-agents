import OMAStatements.S_mo_253356

open OMA.S_mo_253356
open Matrix

lemma no_real_pair_mo253356 (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hX : ∀ i j, (X i j).im = 0) (hY : ∀ i j, (Y i j).im = 0)
    (hdX : X.det = 1) (hdY : Y.det = 1)
    (htX : X.trace = 0) (htY : Y.trace = 0) (htXY : (X * Y).trace = 0) :
    False := by
  have tX := congrArg Complex.re htX
  have tY := congrArg Complex.re htY
  have dX := congrArg Complex.re hdX
  have dY := congrArg Complex.re hdY
  have tXY := congrArg Complex.re htXY
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.mul_apply,
    Complex.mul_re, hX, hY] at tX tY dX dY tXY
  have qX : (X 0 1).re * (X 1 0).re = -1 - (X 0 0).re ^ 2 := by
    nlinarith only [dX, congrArg ((X 0 0).re * ·) tX]
  have qY : (Y 0 1).re * (Y 1 0).re = -1 - (Y 0 0).re ^ 2 := by
    nlinarith only [dY, congrArg ((Y 0 0).re * ·) tY]
  have qXY : (X 0 1).re * (Y 1 0).re = -2 * (X 0 0).re * (Y 0 0).re -
      (X 1 0).re * (Y 0 1).re := by
    have h : (X 1 1).re * (Y 1 1).re = (X 0 0).re * (Y 0 0).re := by
      rw [show (X 1 1).re = -(X 0 0).re by linarith only [tX],
        show (Y 1 1).re = -(Y 0 0).re by linarith only [tY], neg_mul_neg]
    linarith only [tXY, h]
  have hsq : (X 0 1).re ^ 2 + (Y 0 1).re ^ 2 +
      ((X 0 1).re * (Y 0 0).re - (X 0 0).re * (Y 0 1).re) ^ 2 = 0 := by
    linear_combination
      (X 0 1).re ^ 2 * qY + (Y 0 1).re ^ 2 * qX -
      (X 0 1).re * (Y 0 1).re * qXY
  have hzero : (X 0 1).re = 0 := by
    nlinarith only [hsq, sq_nonneg (Y 0 1).re,
      sq_nonneg ((X 0 1).re * (Y 0 0).re - (X 0 0).re * (Y 0 1).re)]
  rw [hzero, zero_mul] at qX
  nlinarith only [qX, sq_nonneg (X 0 0).re]

theorem OMA.solution : type_of% @OMA.S_mo_253356.main := by
  intro R hR
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  have hdA : A.det = 1 := by simp [A, Matrix.det_fin_two, Complex.I_mul_I]
  have hdB : B.det = 1 := by simp [B, Matrix.det_fin_two]
  have htA : A.trace = 0 := by simp [A, Matrix.trace, Fin.sum_univ_two]
  have htB : B.trace = 0 := by simp [B, Matrix.trace, Fin.sum_univ_two]
  have htAB : (A * B).trace = 0 := by
    simp [A, B, Matrix.trace, Fin.sum_univ_two]
  refine ⟨A, B, hdA, hdB, htA ▸ R.zero_mem, htB ▸ R.zero_mem, htAB ▸ R.zero_mem, ?_⟩
  rintro ⟨P, hPA, hPB⟩
  let U : Matrix (Fin 2) (Fin 2) ℂ := P
  let V : Matrix (Fin 2) (Fin 2) ℂ := ↑(P⁻¹ : GL (Fin 2) ℂ)
  have hVU : V * U = 1 :=
    congrArg (fun Q : GL (Fin 2) ℂ => (Q : Matrix (Fin 2) (Fin 2) ℂ)) (inv_mul_cancel P)
  have hdet (C : Matrix (Fin 2) (Fin 2) ℂ) : (U * C * V).det = C.det := by
    have h := congrArg Matrix.det hVU
    rw [Matrix.det_mul, Matrix.det_one] at h
    rw [Matrix.det_mul, Matrix.det_mul, mul_comm U.det, mul_assoc,
      mul_comm U.det, h, mul_one]
  have htrace (C : Matrix (Fin 2) (Fin 2) ℂ) : (U * C * V).trace = C.trace := by
    rw [Matrix.trace_mul_comm (U * C) V, ← Matrix.mul_assoc, hVU, one_mul]
  have hp : (U * A * V) * (U * B * V) = U * (A * B) * V := by
    calc
      _ = U * A * (V * U) * B * V := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVU, mul_one, Matrix.mul_assoc U A B]
  exact no_real_pair_mo253356 (U * A * V) (U * B * V)
    (fun i j => hR _ (hPA i j)) (fun i j => hR _ (hPB i j))
    ((hdet A).trans hdA) ((hdet B).trans hdB)
    ((htrace A).trans htA) ((htrace B).trans htB)
    ((congrArg Matrix.trace hp).trans ((htrace (A * B)).trans htAB))
