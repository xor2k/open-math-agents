import OMAStatements.S_mo_413518

open scoped InnerProductSpace
open OMA.S_mo_413518

theorem OMA.solution : type_of% @OMA.S_mo_413518.main := by
  intro H _ _ e he τ C hC tr n m
  let E := fun i j : ℕ => rankOne (e i) (e j)
  have prod (i j k l : ℕ) :
      E i j * E k l = if j = k then E i l else 0 := by
    ext x
    rw [ContinuousLinearMap.mul_apply]
    split <;> rename_i h
    · change ⟪e j, ⟪e l, x⟫_ℂ • e k⟫_ℂ • e i = ⟪e l, x⟫_ℂ • e i
      rw [inner_smul_right, orthonormal_iff_ite.mp he]
      simp [h]
    · change ⟪e j, ⟪e l, x⟫_ℂ • e k⟫_ℂ • e i = 0
      rw [inner_smul_right, orthonormal_iff_ite.mp he]
      simp [h]
  change τ (E n m) = 0
  by_cases h : m = n
  · subst m
    have diag (i : ℕ) : τ (E i i) = τ (E n n) := by
      simpa [prod] using tr (E i n) (E n i)
    by_contra hn
    have hp := norm_pos_iff.mpr hn
    obtain ⟨N, hN⟩ := exists_nat_gt (|C| / ‖τ (E n n)‖)
    let s := Finset.range N
    let P := ∑ i ∈ s, E i i
    have bound : ‖P‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      rw [one_mul]
      let a := fun i => ⟪e i, x⟫_ℂ
      have px : P x = ∑ i ∈ s, a i • e i := by
        dsimp only [P]
        rw [ContinuousLinearMap.sum_apply]
        rfl
      have eq : ⟪P x, P x⟫_ℂ = ⟪P x, x⟫_ℂ := by
        rw [px, sum_inner, sum_inner]
        apply Finset.sum_congr rfl
        intro i hi
        rw [inner_smul_left, inner_smul_left, he.inner_right_sum a hi]
      have hle := norm_inner_le_norm (𝕜 := ℂ) (P x) x
      rw [← eq, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_norm, sq] at hle
      by_cases hz : P x = 0
      · simp [hz]
      exact le_of_mul_le_mul_left hle (norm_pos_iff.mpr hz)
    have ht : ‖τ P‖ ≤ |C| := by
      exact (hC P).trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
        (norm_nonneg P)).trans (mul_le_of_le_one_right (abs_nonneg C) bound))
    simp only [P, map_sum, diag, Finset.sum_const, s, Finset.card_range,
      nsmul_eq_mul, norm_mul, Complex.norm_natCast] at ht
    exact (not_lt_of_ge ht) ((div_lt_iff₀ hp).mp hN)
  · simpa [prod, h] using tr (E n n) (E n m)
