import OMAStatements.S_mo_144011

open Matrix

private lemma abs_submatrix_eq_abs_adjugate {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (i j : Fin (n + 1)) :
    |(A.submatrix i.succAbove j.succAbove).det| = |A.adjugate j i| := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul]

private lemma adjugate_mulVec_ker {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (u : Fin (n + 1) → ℝ) (hu : A *ᵥ u = 0) (i i' j : Fin (n + 1)) :
    A.adjugate i j * u i' = u i * A.adjugate i' j := by
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := A.updateRow j (Pi.single i 1)
  have hBu : B *ᵥ u = u i • Pi.single j 1 := by
    ext p
    by_cases hp : p = j
    · subst hp
      simp [B, mulVec, dotProduct, Pi.single_apply]
    · have hp0 : (A *ᵥ u) p = 0 := congr_fun hu p
      simpa [B, mulVec, dotProduct, Matrix.updateRow_apply, Pi.single_apply, hp] using hp0
  have hBdet : B.det = A.adjugate i j := (Matrix.adjugate_apply A i j).symm
  have hBadj : B.adjugate i' j = A.adjugate i' j := by
    rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
    congr 1
    ext p q
    by_cases hp : p = j <;> simp [B, hp]
  have hcalc : (B.adjugate * B) *ᵥ u = B.adjugate *ᵥ (u i • Pi.single j 1) := by
    rw [← Matrix.mulVec_mulVec, hBu]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, hBdet] at hcalc
  have hpt := congr_fun hcalc i'
  have hrhs : (B.adjugate *ᵥ (u i • Pi.single j 1)) i' = u i * B.adjugate i' j := by
    simp [mulVec, dotProduct, Pi.single_apply, mul_comm]
  rw [hrhs, hBadj] at hpt
  simpa [mul_comm] using hpt

theorem OMA.solution : type_of% @OMA.S_mo_144011.main := by
  intro n A
  constructor
  · intro hminor
    have hab : ∀ i j k l : Fin (n + 1), |A.adjugate i j| = |A.adjugate k l| := by
      intro i j k l
      rw [← abs_submatrix_eq_abs_adjugate A j i, ← abs_submatrix_eq_abs_adjugate A l k]
      exact hminor j i l k
    by_cases hc0 : A.adjugate 0 0 = 0
    · refine Or.inl ?_
      ext i j
      have hi : |A.adjugate i j| = 0 := by
        rw [hab i j 0 0, hc0, abs_zero]
      exact abs_eq_zero.mp hi
    · have hcpos : 0 < |A.adjugate 0 0| := abs_pos.mpr hc0
      have hcne : |A.adjugate 0 0| ≠ 0 := ne_of_gt hcpos
      let S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
        Matrix.of fun i j => A.adjugate i j / |A.adjugate 0 0|
      have hSabs : ∀ i j, |S i j| = 1 := by
        intro i j
        simp only [S, Matrix.of_apply, abs_div, abs_abs]
        rw [hab i j 0 0, div_self hcne]
      have hAS : A * S = (A.det / |A.adjugate 0 0|) • 1 := by
        have hSeq : S = (|A.adjugate 0 0|)⁻¹ • A.adjugate := by
          ext i j; simp [S, div_eq_inv_mul]
        rw [hSeq, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, div_eq_mul_inv, mul_comm]
      by_cases hdet : A.det = 0
      · refine Or.inr (Or.inr ?_)
        have hSA : S * A = 0 := by
          have hSeq : S = (|A.adjugate 0 0|)⁻¹ • A.adjugate := by
            ext i j; simp [S, div_eq_inv_mul]
          rw [hSeq, Matrix.smul_mul, Matrix.adjugate_mul, hdet, zero_smul, smul_zero]
        rw [hdet, zero_div, zero_smul] at hAS
        refine ⟨fun i => S i 0, fun i => S 0 i, ?_, ?_, ?_, ?_⟩
        · intro i; exact hSabs i 0
        · intro i; exact hSabs 0 i
        · ext i
          have h0 := congr_fun (congr_fun hAS i) 0
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h0
        · ext i
          have h0 := congr_fun (congr_fun hSA 0) i
          simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using h0
      · refine Or.inr (Or.inl ⟨S, A.det / |A.adjugate 0 0|, div_ne_zero hdet hcne, hSabs, hAS⟩)
  · rintro (hadj | ⟨S, c, hc, hSabs, hAS⟩ | ⟨u, v, huabs, hvabs, hu, hv⟩)
    · intro i j k l
      rw [abs_submatrix_eq_abs_adjugate, abs_submatrix_eq_abs_adjugate, hadj]
      simp
    · have hSadj : A.adjugate = (A.det / c) • S := by
        have h1 : A.adjugate * (A * S) = A.adjugate * (c • 1) := congr_arg (A.adjugate * ·) hAS
        rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
          Matrix.mul_smul, Matrix.mul_one] at h1
        ext i j
        have h1ij := congr_fun (congr_fun h1 i) j
        simp only [Matrix.smul_apply, smul_eq_mul] at h1ij
        rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc]
        linarith
      intro i j k l
      rw [abs_submatrix_eq_abs_adjugate, abs_submatrix_eq_abs_adjugate, hSadj]
      simp [abs_mul, hSabs]
    · intro i j k l
      rw [abs_submatrix_eq_abs_adjugate, abs_submatrix_eq_abs_adjugate]
      have hcol : ∀ a a' b, |A.adjugate a b| = |A.adjugate a' b| := by
        intro a a' b
        have h1 := congr_arg abs (adjugate_mulVec_ker A u hu a a' b)
        simpa [abs_mul, huabs] using h1
      have hrow : ∀ a b b', |A.adjugate a b| = |A.adjugate a b'| := by
        intro a b b'
        have h1 := congr_arg abs (adjugate_mulVec_ker Aᵀ v hv b b' a)
        have htr : ∀ x y, Aᵀ.adjugate x y = A.adjugate y x := fun x y => by
          rw [← Matrix.adjugate_transpose, Matrix.transpose_apply]
        rw [htr b a, htr b' a] at h1
        simpa [abs_mul, hvabs] using h1
      calc
        |A.adjugate j i| = |A.adjugate l i| := hcol j l i
        _ = |A.adjugate l k| := hrow l i k
