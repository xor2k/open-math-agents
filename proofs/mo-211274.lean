import OMAStatements.S_mo_211274

open scoped ComplexOrder

noncomputable section

private def f_ex (A : Matrix (Fin 1) (Fin 1) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![↑((A 0 0).re + (A 0 0).im), 0; 0, 0]

theorem OMA.solution : type_of% @OMA.S_mo_211274.main := by
  refine ⟨1, 2, f_ex, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    have hHerm : (A 0 0).im = 0 := by
      have h := congr_fun (congr_fun hA.isHermitian.eq 0) 0
      simp [Complex.ext_iff] at h
      linarith
    have hNonneg : 0 ≤ (A 0 0).re := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 ![1]
      simp [dotProduct, Matrix.mulVec] at h
      exact h.1
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [f_ex]
    · intro x
      have hr : (0 : ℂ) ≤ ↑((A 0 0).re + (A 0 0).im) := by
        rw [hHerm, add_zero]
        exact Complex.zero_le_real.mpr hNonneg
      have hx : 0 ≤ star (x 0) * x 0 := star_mul_self_nonneg (x 0)
      have hmul : 0 ≤ ↑((A 0 0).re + (A 0 0).im) * (star (x 0) * x 0) := mul_nonneg hr hx
      simpa [f_ex, dotProduct, Matrix.mulVec, Fin.sum_univ_two, mul_assoc, mul_left_comm, mul_comm] using hmul
  · intro A _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f_ex]
  · intro h
    let u : Fin 2 × Fin 1 → ℂ := fun p => if p.1 = 0 then 1 else Complex.I
    let A : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ := fun p q => star (u p) * u q
    have hA : A.PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩
      · ext p q
        rw [Matrix.conjTranspose_apply]
        simp [A, mul_comm]
      · intro x
        have hsum : star x ⬝ᵥ Matrix.mulVec A x = star (∑ p, u p * x p) * (∑ p, u p * x p) := by
          simp only [dotProduct, Matrix.mulVec, A, Pi.star_apply, star_sum, star_mul',
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
        rw [hsum]
        exact star_mul_self_nonneg _
    have hamp := (h 2 A hA).isHermitian
    have heq := congr_fun (congr_fun hamp.eq (0, 0)) (1, 0)
    simp [OMA.S_mo_211274.amplify, f_ex, A, u] at heq
    norm_num at heq
  · rintro ⟨L, hL⟩
    have h1 := congr_fun (congr_fun (hL (Complex.I • 1)) 0) 0
    rw [map_smul, hL 1] at h1
    simp [f_ex] at h1
    have hre := congr_arg Complex.re h1
    norm_num at hre
  · refine ⟨1, fun c hc => ?_⟩
    have h0 := congr_fun (congr_fun hc 0) 0
    have h1 := congr_fun (congr_fun hc 1) 1
    simp [f_ex] at h0 h1
    exact one_ne_zero (h0.trans h1.symm)
