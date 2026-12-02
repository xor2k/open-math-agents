import OMAStatements.S_mo_408532
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408532.main) := by
  intro h
  obtain ⟨e, he, -⟩ := h PUnit (fun a => ⟨continuous_const, continuous_const⟩) (by
    intro I _ hI
    have : I ⊆ {0} := by
      intro x hx; exact Subsingleton.elim _ _
    calc I.encard ≤ ({0} : Set PUnit).encard := Set.encard_le_encard this
      _ = 1 := Set.encard_singleton _
      _ ≤ 2 := by norm_num)
  exact he (Subsingleton.elim _ _)
