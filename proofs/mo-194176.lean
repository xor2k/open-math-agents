import OMAStatements.S_mo_194176
open OMA.S_mo_194176
open Matrix
open scoped Matrix
open scoped ComplexOrder

theorem OMA.solution : type_of% @OMA.S_mo_194176.main := by
  classical
  intro n g
  let A : Matrix (Fin n) (Fin n) ℂ := g
  have ha := Matrix.posSemidef_conjTranspose_mul_self A
  let r : Fin n → ℝ := ha.isHermitian.eigenvalues
  let Q : Matrix (Fin n) (Fin n) ℂ := ha.isHermitian.eigenvectorUnitary
  have hQ : Q ∈ Matrix.unitaryGroup (Fin n) ℂ := ha.isHermitian.eigenvectorUnitary.property
  have hQ₁ : Qᴴ * Q = 1 := (Matrix.mem_unitaryGroup_iff' (A := Q)).mp hQ
  have hQ₂ : Q * Qᴴ = 1 := (Matrix.mem_unitaryGroup_iff (A := Q)).mp hQ
  have hdiag : Qᴴ * (Aᴴ * A) * Q = Matrix.diagonal (fun i => (r i : ℂ)) := by
    change star Q * (Aᴴ * A) * Q = Matrix.diagonal (Complex.ofReal ∘ r)
    simpa [Q, r, Unitary.conjStarAlgAut_apply, mul_assoc] using
      ha.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  let X := A * Q
  have hX : Xᴴ * X = Matrix.diagonal (fun i => (r i : ℂ)) := by
    simpa [X, Matrix.conjTranspose_mul, mul_assoc] using hdiag
  have hQu : IsUnit Q := ⟨⟨Q, Qᴴ, hQ₂, hQ₁⟩, rfl⟩
  have hXu : IsUnit X := g.isUnit.mul hQu
  have hGram : IsUnit (Xᴴ * X) := hXu.star.mul hXu
  have hdet := (Matrix.isUnit_iff_isUnit_det (Xᴴ * X)).mp hGram
  rw [hX, Matrix.det_diagonal] at hdet
  have hr (i : Fin n) : 0 < r i := by
    refine lt_of_le_of_ne (ha.eigenvalues_nonneg i) ?_
    intro hi
    have hz : (r i : ℂ) = 0 := by simp [← hi]
    exact (isUnit_iff_ne_zero.mp hdet) (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  let s (i : Fin n) : ℝ := (Real.sqrt (r i))⁻¹
  let R : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (s i : ℂ))
  have hRd : R = Matrix.diagonal (fun i => (s i : ℂ)) := rfl
  have hR : Rᴴ = R := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [R, Matrix.conjTranspose_apply]
    · simp [R, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  let W := X * R
  have hWX : Wᴴ * X = Matrix.diagonal (fun i => (s i : ℂ) * (r i : ℂ)) := by
    change (X * R)ᴴ * X = _
    rw [Matrix.conjTranspose_mul, hR, mul_assoc, hX, hRd, Matrix.diagonal_mul_diagonal]
  have hW : Wᴴ * W = 1 := by
    change Wᴴ * (X * R) = 1
    rw [← mul_assoc, hWX, hRd, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    norm_cast
    have hs : Real.sqrt (r i) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hr i))
    dsimp [s]
    field_simp
    nlinarith [Real.sq_sqrt (hr i).le]
  refine ⟨Wᴴ, (Matrix.mem_unitaryGroup_iff (A := Wᴴ)).2 ?_, Q, hQ,
    fun i => (s i : ℂ) * (r i : ℂ), ?_⟩
  · change Wᴴ * (Wᴴ)ᴴ = 1
    rwa [Matrix.conjTranspose_conjTranspose]
  · simpa only [X, mul_assoc] using hWX
