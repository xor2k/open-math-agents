import OMAStatements.S_mo_201004

open OMA.S_mo_201004

theorem OMA.solution : type_of% @OMA.S_mo_201004.main := by
  classical
  intro n hn X _ _ φ hex
  obtain ⟨t₀, ht₀⟩ := hex
  let f : (Fin n → X) → ℝ := fun t => |(coll φ t).det|
  have hcoll : Continuous (coll φ) := by
    exact continuous_pi fun j => continuous_pi fun i =>
      (φ j).continuous.comp (continuous_apply i)
  have hf : Continuous f := hcoll.matrix_det.abs
  obtain ⟨t, _, hmax⟩ := isCompact_univ.exists_isMaxOn
    ⟨t₀, Set.mem_univ t₀⟩ hf.continuousOn
  have hle (u : Fin n → X) : f u ≤ f t := hmax (Set.mem_univ u)
  have ht : (coll φ t).det ≠ 0 := by
    have hpos : 0 < f t₀ := abs_pos.mpr ht₀
    exact abs_pos.mp (hpos.trans_le (hle t₀))
  refine ⟨t, ht, ?_⟩
  intro c x
  let A := coll φ t
  let v : Fin n → ℝ := fun j => φ j x
  let w := A.cramer v
  have hw (i : Fin n) : |w i| ≤ |A.det| := by
    have hu : A.updateCol i v = coll φ (Function.update t i x) := by
      ext j k
      by_cases h : k = i
      · subst k
        simp [A, v, coll, Matrix.updateCol]
      · simp [A, v, coll, Matrix.updateCol, h]
    rw [show w i = (A.updateCol i v).det from rfl, hu]
    exact hle (Function.update t i x)
  have hAw (j : Fin n) : (∑ i, A j i * w i) = A.det * v j := by
    simpa [w, Matrix.mulVec, dotProduct] using
      congrFun (Matrix.mulVec_cramer A v) j
  have hsum : (∑ i, spline φ c (t i) * w i) = A.det * spline φ c x := by
    simp only [spline, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    change (∑ j, c j * (∑ i, A j i * w i)) = A.det * ∑ j, c j * v j
    simp only [hAw, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hbound : |A.det| * |spline φ c x| ≤
      |A.det| * ((n : ℝ) * ‖fun i => spline φ c (t i)‖) := by
    rw [← abs_mul, ← hsum]
    calc
      |∑ i, spline φ c (t i) * w i| ≤ ∑ i, |spline φ c (t i) * w i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, ‖fun i => spline φ c (t i)‖ * |A.det| := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (by simpa only [Real.norm_eq_abs] using
          (norm_le_pi_norm (fun i => spline φ c (t i)) i)) (hw i)
          (abs_nonneg _) (norm_nonneg _)
      _ = _ := by simp [mul_left_comm, mul_comm]
  by_contra! h
  exact (not_lt_of_ge hbound) (mul_lt_mul_of_pos_left h (abs_pos.mpr ht))
