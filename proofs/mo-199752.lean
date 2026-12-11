import OMAStatements.S_mo_199752

open Polynomial

namespace OMA.Mo199752

private theorem ratIrreducible : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have hd : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by
      simpa only [C_1] using (natDegree_X_pow_add_C (n := 2) (r := (1 : ℚ)))
    simp [hd]
  · intro x hx
    have h : x ^ 2 + 1 = 0 := by simpa [IsRoot] using hx
    nlinarith [sq_nonneg x]

private theorem linearDecomposition (t w : ℂ) (ht : t ≠ 0) :
    (X + C w : ℂ[X]) =
      C t⁻¹ * (C t * X + C 0) + C (w * t⁻¹) * (C 0 * X + C t) := by
  have hins : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
  have hw : w * t⁻¹ * t = w := by rw [mul_assoc, hins, mul_one]
  simp only [map_zero, add_zero, zero_mul, zero_add, ← mul_assoc, ← C_mul,
    hins, hw, map_one, one_mul]

end OMA.Mo199752

open OMA.Mo199752 in
theorem OMA.solution : type_of% @OMA.S_mo_199752.main := by
  dsimp only
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  refine ⟨ratIrreducible, ?_, ?_⟩
  · have hI : (C Complex.I : ℂ[X]) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    rw [← sq_sub_sq, hI, sub_neg_eq_add]
  · intro H
    let n : ℤ := (H + 1 : ℕ)
    have hn : (n : ℂ) ≠ 0 := by
      change (((H + 1 : ℕ) : ℤ) : ℂ) ≠ 0
      exact_mod_cast Nat.succ_ne_zero H
    refine ⟨n, 0, 0, n, (n : ℂ)⁻¹, Complex.I * (n : ℂ)⁻¹, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show n.natAbs = H + 1 from Int.natAbs_natCast _]
      simp
    · rw [show n.natAbs = H + 1 from Int.natAbs_natCast _]
      simp
    · intro r s h
      rw [← mul_assoc, ← add_mul] at h
      have hz : (r : ℂ) + (s : ℂ) * Complex.I = 0 :=
        (mul_eq_zero.mp h).resolve_right (inv_ne_zero hn)
      constructor
      · have hr : (r : ℝ) = 0 := by
          simpa [Complex.mul_re] using congrArg Complex.re hz
        exact_mod_cast hr
      · have hs : (s : ℝ) = 0 := by
          simpa [Complex.mul_im] using congrArg Complex.im hz
        exact_mod_cast hs
    · simpa only [Int.cast_zero] using linearDecomposition (n : ℂ) Complex.I hn
    · simpa [sub_eq_add_neg, Complex.star_def] using
        linearDecomposition (n : ℂ) (-Complex.I) hn
