import OMAStatements.S_mo_235889

open Set MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_235889.main := by
  classical
  let U : Set ℝ := Ioo 0 1 ∪ Ioo 1 2
  let S : Finset ℝ := {0, 1, 2}
  have hOpen : IsOpen U := isOpen_Ioo.union isOpen_Ioo
  have hBounded : Bornology.IsBounded U :=
    Bornology.isBounded_union.mpr ⟨Metric.isBounded_Ioo _ _, Metric.isBounded_Ioo _ _⟩
  have hFrontier : frontier U = (S : Set ℝ) := by
    rw [frontier, hOpen.interior_eq]
    have hClosure : closure U = Icc 0 2 := by
      dsimp only [U]
      rw [closure_union, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1),
        closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]
      exact Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
    rw [hClosure]
    ext x
    simp only [U, S, mem_sdiff, mem_Icc, mem_union, mem_Ioo, Finset.mem_coe,
      Finset.mem_insert, Finset.mem_singleton]
    grind
  refine ⟨U, S, fun _ ↦ 1, hOpen, hBounded, hFrontier, inferInstance,
    S.finite_toSet.isClosed.closure_eq, contDiff_const, ?_⟩
  intro ν hν
  simp only [deriv_const, integral_zero, one_mul]
  obtain h₀ | h₀ := eq_or_eq_neg_of_abs_eq (hν 0 (by simp [S])) <;>
    obtain h₁ | h₁ := eq_or_eq_neg_of_abs_eq (hν 1 (by simp [S])) <;>
    obtain h₂ | h₂ := eq_or_eq_neg_of_abs_eq (hν 2 (by simp [S])) <;>
    norm_num [S, Finset.sum_insert, h₀, h₁, h₂]
