import OMAStatements.S_mo_299949

open Matrix

-- adapted from `diag_conj_apply` in proofs/mo-42902.R1.H1.lean
private theorem frame_diagonal {n r : ℕ} (W : Matrix (Fin n) (Fin r) ℂ)
    (lam : Fin r → ℝ) (i : Fin n) :
    (W * diagonal (fun j => (lam j : ℂ)) * Wᴴ) i i =
      ((∑ j, lam j * Complex.normSq (W i j) : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.ofReal_mul, ← Complex.mul_conj]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_299949.main := by
  intro n r B lam d hB _
  constructor
  · rintro ⟨W, hW, hproj, hd⟩
    let U := Bᴴ * W
    have hBU : B * U = W := by
      calc
        B * U = (B * Bᴴ) * W := (Matrix.mul_assoc _ _ _).symm
        _ = W := by rw [← hproj, Matrix.mul_assoc, hW, Matrix.mul_one]
    have hU : Uᴴ * U = 1 := by
      calc
        Uᴴ * U = Wᴴ * (B * U) := by
          simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
        _ = 1 := by rw [hBU, hW]
    have hU' : U * Uᴴ = 1 := by
      calc
        U * Uᴴ = Bᴴ * ((W * Wᴴ) * B) := by
          simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
        _ = 1 := by rw [hproj, Matrix.mul_assoc, hB, Matrix.mul_one, hB]
    refine ⟨U, hU, hU', fun i => Complex.ofReal_injective ?_⟩
    rw [hBU, ← frame_diagonal W lam i, hd i]
  · rintro ⟨U, hU, hU', hd⟩
    refine ⟨B * U, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ B,
        hB, Matrix.one_mul, hU]
    · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ,
        hU', Matrix.one_mul]
    · intro i
      rw [frame_diagonal, ← hd i]
