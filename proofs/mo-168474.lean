import OMAStatements.S_mo_168474
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_168474.main := by
  intro n hn
  refine ⟨fun j => if j.val = 0 then 1 else if j.val = 1 then -1 else 0, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h ⟨0, by omega⟩
    simp at this
  · intro i; simp only; split_ifs <;> simp
  · intro i
    simp only [one_mul]
    have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n)),
      ← Finset.sum_erase_add _ _ (show (⟨1, by omega⟩ : Fin n) ∈ Finset.univ.erase ⟨0, by omega⟩ by simp [Fin.ext_iff])]
    rw [Finset.sum_eq_zero]
    · simp
    · intro j hj
      simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, Fin.ext_iff, and_true] at hj
      simp [hj.1, hj.2]
