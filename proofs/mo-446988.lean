import OMAStatements.S_mo_446988

theorem OMA.solution : type_of% @OMA.S_mo_446988.main := by
  intro G _ _ _ P
  have translate (a b : G) :
      (fun y => a + y) '' connectedComponent b = connectedComponent (a + b) :=
    vadd_connectedComponent a b
  have atZero : (fun y => P + y) '' connectedComponent (0 : G) = connectedComponent P := by
    simpa using translate P 0
  have fixesZero :
      (fun y => P + y) '' connectedComponent (0 : G) = connectedComponent 0 ↔
        P ∈ connectedComponent (0 : G) := by
    rw [atZero, connectedComponent_eq_iff_mem]
  refine ⟨atZero, fixesZero, fun h => fixesZero.mp (h 0), ?_⟩
  intro h x
  rw [translate, add_comm P x, ← translate x P, (connectedComponent_eq h).symm,
    translate, add_zero]
