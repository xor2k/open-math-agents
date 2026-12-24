import OMAStatements.S_mo_439500
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439500.main := by
  intro F hF hunc
  have h : ∃ n, ¬ (F n).Countable := by
    by_contra hcon
    push Not at hcon
    exact hunc (Set.countable_iUnion hcon)
  obtain ⟨n, hn⟩ := h
  obtain ⟨P, hP, hne, hsub⟩ := exists_perfect_nonempty_of_isClosed_of_not_countable (hF n) hn
  exact ⟨P, hP, hne, hsub.trans (Set.subset_iUnion F n)⟩
