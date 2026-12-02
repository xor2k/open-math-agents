import OMAStatements.S_mo_460930
import Mathlib

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460930.main) := by
  rintro ⟨G, ⟨e⟩⟩
  have h : (CategoryTheory.ofTypeFunctor Multiset).obj PEmpty := (0 : Multiset PEmpty)
  exact (G.ε.app PEmpty (e.inv.app PEmpty h)).elim
