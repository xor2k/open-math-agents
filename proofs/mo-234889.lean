import OMAStatements.S_mo_234889
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234889.main := by
  intro P _
  have h1 : OMA.S_mo_234889.delta P = OMA.S_mo_234889.colSum P 0 - OMA.S_mo_234889.rowSum P 0 := by
    simp only [OMA.S_mo_234889.delta, OMA.S_mo_234889.colSum, OMA.S_mo_234889.rowSum]; ring
  have h2 : OMA.S_mo_234889.delta P = OMA.S_mo_234889.rowSum P 1 - OMA.S_mo_234889.colSum P 1 := by
    simp only [OMA.S_mo_234889.delta, OMA.S_mo_234889.colSum, OMA.S_mo_234889.rowSum]; ring
  refine ⟨h1, h2, ?_⟩
  rw [← h1, ← h2, min_self]
