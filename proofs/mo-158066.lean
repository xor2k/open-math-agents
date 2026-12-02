import OMAStatements.S_mo_158066

open OMA.S_mo_158066

namespace OMA.Mo158066

private abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ

private def diagonal : Mat :=
  Matrix.diagonal fun i => (i.val : ℚ)

private def commutator : Mat →ₗ[ℚ] Mat :=
  LinearMap.mulLeft ℚ diagonal - LinearMap.mulRight ℚ diagonal

private theorem commutator_apply (x : Mat) : commutator x = diagonal * x - x * diagonal :=
  rfl

private theorem commutator_entry (x : Mat) (i j : Fin 2) :
    commutator x i j = ((i.val : ℚ) - (j.val : ℚ)) * x i j := by
  rw [commutator_apply, Matrix.sub_apply, diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
    sub_mul, mul_comm (x i j)]

private def grade (d : ℤ) : Submodule ℚ Mat :=
  Module.End.eigenspace commutator (d : ℚ)

private theorem mem_grade_iff {d : ℤ} {x : Mat} :
    x ∈ grade d ↔ commutator x = (d : ℚ) • x :=
  Module.End.mem_eigenspace_iff

private theorem single_mem_grade (i j : Fin 2) (c : ℚ) :
    Matrix.single i j c ∈ grade ((i.val : ℤ) - (j.val : ℤ)) := by
  rw [mem_grade_iff]
  ext r s
  rw [commutator_entry, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  by_cases h : i = r ∧ j = s
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

private theorem grade_isInternal : DirectSum.IsInternal grade := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact (Module.End.eigenspaces_iSupIndep commutator).comp (Int.cast_injective (α := ℚ))
  · apply top_unique
    intro x _
    rw [Matrix.matrix_eq_sum_single x]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
      Submodule.mem_iSup_of_mem _ (single_mem_grade i j (x i j))

private instance : SetLike.GradedMonoid grade where
  one_mem := by
    rw [mem_grade_iff, commutator_apply]
    simp
  mul_mem := by
    intro i j x y hx hy
    rw [mem_grade_iff] at hx hy ⊢
    calc
      commutator (x * y) = commutator x * y + x * commutator y := by
        simp only [commutator_apply]
        noncomm_ring
      _ = ((i + j : ℤ) : ℚ) • (x * y) := by
        rw [hx, hy, smul_mul_assoc, mul_smul_comm, Int.cast_add, add_smul]

private noncomputable instance : GradedAlgebra grade :=
  grade_isInternal.gradedAlgebra

private theorem euler_eq_commutator : ∀ x, eulerDer grade x = commutator x := by
  refine DirectSum.Decomposition.inductionOn grade (by simp) ?_ ?_
  · intro d x
    simpa [eulerDer] using (mem_grade_iff.mp x.property).symm
  · intro x y hx hy
    simp [map_add, hx, hy]

private theorem euler_ne_zero : eulerDer grade ≠ 0 := by
  intro h
  have hx := DFunLike.congr_fun h (Matrix.single (1 : Fin 2) 0 (1 : ℚ))
  rw [euler_eq_commutator] at hx
  have hentry := congrArg (fun x : Mat => x 1 0) hx
  norm_num [commutator_entry] at hentry

end OMA.Mo158066

open OMA.Mo158066 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158066.main) := by
  intro h
  apply (h ℚ Mat grade).2.2 euler_ne_zero
  refine ⟨diagonal, ?_, fun x => (euler_eq_commutator x).trans (commutator_apply x)⟩
  rw [mem_grade_iff, commutator_apply]
  simp
