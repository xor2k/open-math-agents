import OMAStatements.S_mo_430184

theorem OMA.solution : type_of% @OMA.S_mo_430184.main := by
  intro M N _ _
  rintro ⟨h⟩
  let stabilize (X : Type) [TopologicalSpace X] :
      ContinuousMap.HomotopyEquiv X (X × ℝ) :=
    { toFun := ⟨fun x => (x, 0), by fun_prop⟩
      invFun := ⟨Prod.fst, continuous_fst⟩
      left_inv := ContinuousMap.Homotopic.refl (ContinuousMap.id X)
      right_inv := ⟨{
        toFun := fun p => (p.2.1, (p.1 : ℝ) * p.2.2)
        continuous_toFun := by fun_prop
        map_zero_left := by
          intro p
          change (p.1, (0 : ℝ) * p.2) = (p.1, 0)
          rw [zero_mul]
        map_one_left := by
          intro p
          change (p.1, (1 : ℝ) * p.2) = p
          rw [one_mul]
      }⟩ }
  exact ⟨((stabilize M).trans h.toHomotopyEquiv).trans (stabilize N).symm⟩
