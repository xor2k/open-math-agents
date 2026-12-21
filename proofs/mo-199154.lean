import OMAStatements.S_mo_199154

open OMA.S_mo_199154

theorem OMA.solution : type_of% @OMA.S_mo_199154.main := by
  constructor
  · intro K X _ _ _ _ g n W
    let s := Finset.univ.filter fun x => g x = x
    have h₁ (A : Matrix (Fin n) (Fin n) K) :
        first g A = (s.card : K) * A.trace := by
      simp [first, ← Finset.sum_filter, s]
    have h₂ : second g n K = (s.card : K) * n := by
      unfold second Matrix.trace
      rw [Fintype.sum_prod_type]
      simp only [Matrix.diag_apply, Matrix.of_apply, Prod.mk.injEq, and_true]
      simp [← Finset.sum_filter, s, @eq_comm X]
    have hs : (s.card : K) = 0 ↔ ∀ x, g x ≠ x := by
      simp [s, Finset.filter_eq_empty_iff]
    rw [h₁, h₁, h₂, mul_eq_mul_left_iff]
    simp [hs, or_comm]
  · intro K _ _
    refine ⟨-1, ?_⟩
    norm_num [first, second, Matrix.trace, Fintype.sum_prod_type]
