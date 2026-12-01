import OMAStatements.S_mo_441952

open Filter Topology Matrix
open scoped BigOperators Matrix

theorem OMA.solution : type_of% @OMA.S_mo_441952.main := by
  intro n _ _ A hA hnonneg c hc hbound x
  classical
  have hH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  let b := hH.eigenvectorBasis.toBasis.map (WithLp.linearEquiv 2 ℝ (n → ℝ))
  let lam := hH.eigenvalues
  have hAb (i : n) : A *ᵥ b i = lam i • b i := hH.mulVec_eigenvectorBasis i
  -- Unit eigenvector normalization, adapted from `posDef_of_stiefel_hadamard` in mo-100387.lean.
  have hnorm (i : n) : b i ⬝ᵥ b i = 1 := by
    calc
      b i ⬝ᵥ b i = ∑ j, (hH.eigenvectorBasis i j) ^ 2 := by simp [b, dotProduct, sq]
      _ = ‖hH.eigenvectorBasis i‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
      _ = 1 := by rw [hH.eigenvectorBasis.orthonormal.1 i, one_pow]
  have hquad (i : n) : b i ⬝ᵥ (A *ᵥ b i) = lam i := by
    rw [hAb, dotProduct_smul, hnorm, smul_eq_mul, mul_one]
  have hlam (i : n) : 0 ≤ lam i ∧ lam i ≤ c := by
    refine ⟨?_, ?_⟩
    · simpa only [hquad] using hnonneg (b i)
    · simpa only [hquad, hnorm, mul_one] using hbound (b i)
  let B : Matrix n n ℝ := 1 - (1 / c) • A
  let r (i : n) : ℝ := 1 - (1 / c) * lam i
  let w (i : n) : n → ℝ := b.repr x i • b i
  have hx : ∑ i, w i = x := b.sum_repr x
  have hAw (i : n) : A *ᵥ w i = lam i • w i := by
    dsimp only [w]
    rw [mulVec_smul, hAb, smul_comm (b.repr x i) (lam i)]
  have hBw (i : n) : B *ᵥ w i = r i • w i := by
    simp only [B, sub_mulVec, one_mulVec, smul_mulVec, hAw, smul_smul, r, sub_smul, one_smul]
  have hpow (k : ℕ) (i : n) : B ^ k *ᵥ w i = (r i) ^ k • w i := by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_mulVec, one_smul]
    | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hBw, smul_smul, pow_succ]
  let z (i : n) : n → ℝ := if lam i = 0 then w i else 0
  refine ⟨∑ i, z i, ?_, ?_⟩
  · rw [mulVec_sum]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : lam i = 0
    · simp [z, hi, hAw]
    · simp [z, hi]
  · have hiterate (k : ℕ) : B ^ k *ᵥ x = ∑ i, (r i) ^ k • w i := by
      rw [← hx, mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => hpow k i
    change Tendsto (fun k : ℕ => B ^ k *ᵥ x) atTop _
    simp_rw [hiterate]
    apply tendsto_finsetSum
    intro i _
    by_cases hi : lam i = 0
    · simp [r, z, hi]
    · have hdiv_pos : 0 < (1 / c) * lam i :=
        mul_pos (one_div_pos.mpr hc) (lt_of_le_of_ne (hlam i).1 (Ne.symm hi))
      have hdiv_le : (1 / c) * lam i ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul]
        exact (div_le_one hc).mpr (hlam i).2
      have hr : |r i| < 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr hdiv_le)]
        exact sub_lt_self 1 hdiv_pos
      simpa [z, hi] using
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).smul
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => w i) atTop (𝓝 (w i)))
