import OMAStatements.S_mo_106899
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_106899.main := by
  intro R _ n A B
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [OMA.S_mo_106899.liftA]
    rcases h with h | ⟨h1, h2⟩
    · have : i ≠ j := ne_of_gt h
      have h2 : ¬ (i = 0 ∧ j = 1) := by
        rintro ⟨rfl, rfl⟩; simp at h
      simp [this, h2]
    · subst h1
      have : ¬ a = b := ne_of_gt h2
      simp [this]
  · rintro ⟨i, a⟩
    simp [OMA.S_mo_106899.liftA]
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [OMA.S_mo_106899.liftB]
    rcases h with h | ⟨h1, h2⟩
    · have : i ≠ j := ne_of_gt h
      have h2 : ¬ (i = 1 ∧ j = 2) := by
        rintro ⟨rfl, rfl⟩; simp at h
      simp [this, h2]
    · subst h1
      have : ¬ a = b := ne_of_gt h2
      simp [this]
  · rintro ⟨i, a⟩
    simp [OMA.S_mo_106899.liftB]
  · funext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, OMA.S_mo_106899.liftA,
      OMA.S_mo_106899.liftB, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.one_apply, Finset.sum_ite_eq,
      Finset.sum_add_distrib, Finset.sum_ite, mul_comm]
