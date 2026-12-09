import OMAStatements.S_mo_17384
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_17384.main := by
  intro m n A
  have h0 : (0:Fin m → ℝ) ∈ convexHull ℝ (OMA.S_mo_17384.signedColumns A) :=
    subset_convexHull ℝ _ (Set.mem_insert _ _)
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : ∑ i, |x i| ≤ 1 := hx
    set s := ∑ i, |x i| with hs
    let p : Fin n → (Fin m → ℝ) := fun j => if 0 ≤ x j then (fun i => A i j) else (fun i => -A i j)
    have hp : ∀ j, p j ∈ convexHull ℝ (OMA.S_mo_17384.signedColumns A) := by
      intro j; apply subset_convexHull
      simp only [p, OMA.S_mo_17384.signedColumns]
      split_ifs
      · exact Set.mem_insert_of_mem _ (Or.inl ⟨j, rfl⟩)
      · exact Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)
    have key : A.mulVec x = ∑ j, |x j| • p j := by
      ext i
      simp only [p, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (not_le.mp h)]; ring
    rcases eq_or_lt_of_le (Finset.sum_nonneg (fun i _ => abs_nonneg (x i)) : 0 ≤ s) with h | h
    · have : ∀ j, |x j| = 0 := by
        intro j
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (x i))).1 h.symm j (Finset.mem_univ _)
      rw [key]; simp [this]; exact h0
    · have hs0 : s ≠ 0 := h.ne'
      have hy : ∑ j, (|x j|/s) • p j ∈ convexHull ℝ (OMA.S_mo_17384.signedColumns A) := by
        apply (convex_convexHull ℝ _).sum_mem
        · intro j _; positivity
        · rw [← Finset.sum_div, ← hs]; exact div_self h.ne'
        · intro j _; exact hp j
      have := (convex_convexHull ℝ (OMA.S_mo_17384.signedColumns A)) hy h0 (le_of_lt h) (sub_nonneg.2 hx') (by ring)
      rw [key]
      convert this using 1
      simp only [smul_zero, add_zero, Finset.smul_sum, smul_smul]
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      rw [← hs]
      field_simp
  · have hconv : Convex ℝ (OMA.S_mo_17384.unitL1Ball n) := by
      intro x hx y hy a b ha hb hab
      have hx' : ∑ i, |x i| ≤ 1 := hx
      have hy' : ∑ i, |y i| ≤ 1 := hy
      show ∑ i, |(a•x+b•y) i| ≤ 1
      calc ∑ i, |(a•x+b•y) i| ≤ ∑ i, (a*|x i| + b*|y i|) := by
            apply Finset.sum_le_sum
            intro i _
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            calc _ ≤ |a*x i|+|b*y i| := abs_add_le _ _
              _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ = a*∑ i, |x i| + b*∑ i, |y i| := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ ≤ 1 := by nlinarith
    apply convexHull_min _ (hconv.linear_image (Matrix.mulVecLin A))
    rintro z (rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨0, by simp [OMA.S_mo_17384.unitL1Ball], by simp⟩
    · refine ⟨Pi.single j 1, ?_, ?_⟩
      · show ∑ i, |(Pi.single j (1:ℝ) : Fin n → ℝ) i| ≤ 1
        simp [Pi.single_apply, apply_ite abs]
      · ext i; simp [Matrix.mulVec_single]
    · refine ⟨Pi.single j (-1), ?_, ?_⟩
      · show ∑ i, |(Pi.single j (-1:ℝ) : Fin n → ℝ) i| ≤ 1
        simp [Pi.single_apply, apply_ite abs]
      · ext i; simp [Matrix.mulVec_single]
