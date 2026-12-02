import OMAStatements.S_mo_176749
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176749.main) := by
  intro h
  obtain ⟨F, O, G, h1, h2, h3⟩ := h Unit Bool (fun b => if b then Set.univ else ∅)
    (by intro i; split_ifs <;> simp) (by ext x; simp) 2 (by norm_num) (by simp)
  have hf : () ∈ F false := by
    by_contra hn
    have hs : {i | () ∈ F i} ⊆ {true} := by
      intro i hi
      cases i
      · exact absurd hi hn
      · rfl
    have h6 := Set.ncard_le_ncard hs (Set.toFinite _)
    have h4 := h3 ()
    rw [Set.ncard_singleton] at h6
    omega
  have := (h1 false).2.2.2.2.2 ((h1 false).2.2.2.2.1 ((h1 false).2.2.2.1 hf))
  simp at this
