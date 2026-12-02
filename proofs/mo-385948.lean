import OMAStatements.S_mo_385948

open scoped BigOperators
open OMA.S_mo_385948 (mixedColumns)

/-- The submatrix sums in Remark 3 of Seva's MathOverflow question
(https://mathoverflow.net/questions/385948/bunch-of-matrices-with-vanishing-permanents)
are the mixed-column permanents, by grouping permutations by the image of the chosen columns.
The empty and full selections give the permanents of `B` and `A`, respectively. -/
private theorem permanent_diagonal_pencil {n : ℕ} {R : Type} [CommSemiring R]
    (A B : Matrix (Fin n) (Fin n) R) (l m : Fin n → R) :
    (A * Matrix.diagonal l + B * Matrix.diagonal m).permanent =
      ∑ s : Finset (Fin n),
        ((∏ j ∈ s, l j) * ∏ j ∈ sᶜ, m j) * (mixedColumns A B s).permanent := by
  simp_rw [Matrix.permanent, Matrix.add_apply, Matrix.mul_diagonal, Fintype.prod_add]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hprod :
      (∏ j, mixedColumns A B s (σ j) j) =
        (∏ j ∈ s, A (σ j) j) * ∏ j ∈ sᶜ, B (σ j) j := by
    simp only [mixedColumns, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.filter_notMem_eq_sdiff, Finset.compl_eq_univ_sdiff]
  rw [hprod]
  simp only [Finset.prod_mul_distrib]
  ac_rfl

theorem OMA.solution : type_of% @OMA.S_mo_385948.main := by
  intro p n _ _ A B _ _
  constructor
  · intro h s
    have hselect :
        A * Matrix.diagonal (fun j => if j ∈ s then 1 else 0) +
          B * Matrix.diagonal (fun j => if j ∈ s then 0 else 1) = mixedColumns A B s := by
      ext i j
      by_cases hj : j ∈ s <;> simp [Matrix.mul_diagonal, mixedColumns, hj]
    rw [← hselect]
    exact h _ _
  · intro h l m
    simp [permanent_diagonal_pencil, h]
