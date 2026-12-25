import OMAStatements.S_mo_405137
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_405137.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p A
    dsimp only
    let φ := Int.castRingHom (ZMod p)
    refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.trace, Fin.sum_univ_two]
    · simp [Matrix.det_fin_two]
    · exact Matrix.charpoly_map A φ
  · intro t₁ t₂ p hlt heq
    have hd : (p : ℤ) ∣ t₁ - t₂ := by
      have h0 : ((t₁ - t₂ : ℤ) : ZMod p) = 0 := by push_cast; exact sub_eq_zero.mpr heq
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (t₁ - t₂) p).mp h0
    have h0 : t₁ - t₂ = 0 := by
      by_contra hne
      have hle : (p : ℤ) ≤ |t₁ - t₂| := by
        rcases lt_or_gt_of_ne hne with h | h
        · rw [abs_of_neg h]; exact Int.le_of_dvd (by omega) (dvd_neg.mpr hd)
        · rw [abs_of_pos h]; exact Int.le_of_dvd h hd
      linarith
    linarith
  · intro K _ C h2 hsq hdet
    have htr : C.trace = 0 := by
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 0 0) hsq
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K ↦ M 1 1) hsq
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
      rw [Matrix.det_fin_two] at hdet
      have hsum : (C 0 0 + C 1 1) ^ 2 = 0 := by
        linear_combination h00 + h11 + 2 * hdet
      simpa [Matrix.trace, Fin.sum_univ_two] using sq_eq_zero_iff.mp hsum
    refine ⟨htr, ?_⟩
    have hch : C.charpoly =
        Polynomial.X ^ 2 - Polynomial.C C.trace * Polynomial.X + Polynomial.C C.det := by
      rw [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two]
      simp [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, Matrix.diagonal_apply,
        map_add, map_sub, map_mul]
      ring
    rw [hch, htr, hdet]
    simp; ring
