import OMAStatements.S_mo_513908
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_513908.main := by
  intro E _ _ _ n T hT hn
  exact ⟨hT.eigenvectorBasis hn, fun i => hT.eigenvalues hn i, fun i => hT.apply_eigenvectorBasis hn i⟩
