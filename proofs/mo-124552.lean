import OMAStatements.S_mo_124552

/-!
# Structural error bound for the randomized range finder used in truncated SVD

Source: https://mathoverflow.net/questions/124552
Credit: @Kay0k1
-/

open Matrix

private lemma frob_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ trace (Mᵀ * M) := by
  simp only [trace, diag_apply, mul_apply, transpose_apply]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _

private lemma frob_add {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) (h : trace (Xᵀ * Y) = 0) :
    trace ((X + Y)ᵀ * (X + Y)) = trace (Xᵀ * X) + trace (Yᵀ * Y) := by
  have h' : trace (Yᵀ * X) = 0 := by
    rw [← trace_transpose, transpose_mul, transpose_transpose]
    exact h
  rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [trace_add, h, h']
  ring

private lemma frob_right {a b c : ℕ} (X : Matrix (Fin a) (Fin b) ℝ) (V : Matrix (Fin c) (Fin b) ℝ)
    (hV : Vᵀ * V = 1) : trace ((X * Vᵀ)ᵀ * (X * Vᵀ)) = trace (Xᵀ * X) := by
  rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc, hV, Matrix.mul_one]

theorem OMA.solution : type_of% @OMA.S_mo_124552.main := by
  intro m n k r l A V1 V2 Om W P h1 h2 h21 hsum hW hPt hPP hP
  dsimp only
  set X : Matrix (Fin m) (Fin n) ℝ := A * Om * W * V1ᵀ with hX
  set T : Matrix (Fin m) (Fin k) ℝ := A * V2 * (V2ᵀ * Om) * W with hT
  have hPX : P * X = X := by
    rw [hX]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc P A Om, hP]
  have hOm : Om = V1 * (V1ᵀ * Om) + V2 * (V2ᵀ * Om) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.add_mul, hsum, Matrix.one_mul]
  have hXeq : X = A * V1 * V1ᵀ + T * V1ᵀ := by
    have h3 : A * Om * W = A * V1 + T := by
      conv_lhs => rw [hOm]
      rw [Matrix.mul_add, Matrix.add_mul, hT]
      congr 1
      · rw [← Matrix.mul_assoc A V1, Matrix.mul_assoc (A * V1), hW, Matrix.mul_one]
      · simp only [Matrix.mul_assoc]
    rw [hX, h3, Matrix.add_mul]
  have hA : A = A * V1 * V1ᵀ + A * V2 * V2ᵀ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_add, hsum, Matrix.mul_one]
  have hdiff : A - X = A * V2 * V2ᵀ + -(T * V1ᵀ) := by
    conv_lhs => arg 1; rw [hA]
    rw [hXeq]
    abel
  have horth : trace ((A * V2 * V2ᵀ)ᵀ * -(T * V1ᵀ)) = 0 := by
    rw [Matrix.mul_neg, trace_neg, neg_eq_zero, transpose_mul, transpose_transpose,
      Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
    have : V1ᵀ * V2 = 0 := by
      have := congrArg transpose h21
      simpa [transpose_mul] using this
    rw [this]
    simp
  have hAX : trace ((A - X)ᵀ * (A - X))
      = trace ((A * V2 * V2ᵀ)ᵀ * (A * V2 * V2ᵀ)) + trace ((T * V1ᵀ)ᵀ * (T * V1ᵀ)) := by
    rw [hdiff, frob_add _ _ horth]
    simp only [transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hsplit : A - X = (1 - P) * A + (P * A - X) := by
    rw [Matrix.sub_mul, Matrix.one_mul]
    abel
  have horth2 : trace (((1 - P) * A)ᵀ * (P * A - X)) = 0 := by
    have h4 : P * A - X = P * (A - X) := by rw [Matrix.mul_sub, hPX]
    have h5 : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPP, sub_self]
    have h6 : (1 - P)ᵀ = 1 - P := by rw [transpose_sub, transpose_one, hPt]
    rw [h4, transpose_mul, h6, Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P), h5,
      Matrix.zero_mul, Matrix.mul_zero, trace_zero]
  have hle : trace (((1 - P) * A)ᵀ * ((1 - P) * A)) ≤ trace ((A - X)ᵀ * (A - X)) := by
    have := frob_add _ _ horth2
    rw [← hsplit] at this
    rw [this]
    exact le_add_of_nonneg_right (frob_nonneg _)
  refine ⟨hAX ▸ hle, frob_right _ _ h2, frob_right _ _ h1, ?_⟩
  intro h0
  have hT0 : T = 0 := by rw [hT, h0, Matrix.zero_mul, Matrix.zero_mul]
  have hAeq : X = A := by
    rw [hXeq, hT0, Matrix.zero_mul, add_zero]
    conv_rhs => rw [hA, h0, Matrix.zero_mul, add_zero]
  rw [← hAeq, hPX]
