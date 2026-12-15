import OMAStatements.S_mo_305009

open OMA.S_mo_305009

theorem OMA.solution : type_of% @OMA.S_mo_305009.main := by
  intro A _
  refine ⟨(⊥ : StarSubalgebra ℂ A).toNonUnitalStarSubalgebra, ?_, ?_, pure 1,
    Filter.IsApproximateUnit.pure_one A, ?_⟩
  · have hEq : (((⊥ : StarSubalgebra ℂ A).toNonUnitalStarSubalgebra : NonUnitalStarSubalgebra ℂ A) : Set A) =
        (LinearMap.range (Algebra.linearMap ℂ A) : Set A) := by
      ext x
      simp [StarSubalgebra.mem_toNonUnitalStarSubalgebra, StarSubalgebra.mem_bot]
    rw [hEq]
    exact Submodule.closed_of_finiteDimensional _
  · intro x hx y hy
    rw [StarSubalgebra.mem_toNonUnitalStarSubalgebra, StarSubalgebra.mem_bot] at hx hy
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    rw [← map_mul, mul_comm, map_mul]
  · exact StarSubalgebra.one_mem_toNonUnitalStarSubalgebra ⊥
