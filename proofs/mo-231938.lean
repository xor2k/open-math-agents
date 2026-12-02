import OMAStatements.S_mo_231938
import Mathlib.LinearAlgebra.Matrix.Swap

theorem OMA.solution : type_of% @OMA.S_mo_231938.main := by
  intro n A
  constructor
  · intro h
    -- Changing the sign of one coordinate forces the off-diagonal entries to vanish.
    have offDiag (i j : Fin n) (hij : i ≠ j) : A i j = 0 := by
      let d (k : Fin n) : ℂ := if k = i then -1 else 1
      have hd : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal', ← Matrix.diagonal_one]
        apply congrArg Matrix.diagonal
        funext k
        by_cases hk : k = i <;> simp [d, hk]
      have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) (h _ hd)
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, d, if_neg hij.symm,
        if_true, mul_one, neg_one_mul] at he
      exact CharZero.neg_eq_self_iff.mp he.symm
    -- Swapping two coordinates forces their diagonal entries to agree.
    have sameDiag (i j : Fin n) : A i i = A j j := by
      have hs : Matrix.swap ℂ i j ∈ Matrix.unitaryGroup (Fin n) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_swap, Matrix.swap_mul_self]
      have he := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) (h _ hs)
      simpa only [Matrix.mul_swap_apply_right, Matrix.swap_mul_apply_left] using he
    cases n with
    | zero => exact ⟨0, Subsingleton.elim _ _⟩
    | succ n =>
      refine ⟨A 0 0, Matrix.ext fun i j => ?_⟩
      rw [Matrix.scalar_apply]
      by_cases hij : i = j
      · subst j
        rw [Matrix.diagonal_apply_eq]
        exact sameDiag i 0
      · rw [Matrix.diagonal_apply_ne _ hij]
        exact offDiag i j hij
  · rintro ⟨c, rfl⟩ U _
    exact Matrix.scalar_comm c (Commute.all c) U
