import OMAStatements.S_mo_259760

theorem OMA.solution : type_of% @OMA.S_mo_259760.main := by
  intro V W _ _ _ _ P hW hV
  refine ⟨fun x => ?_, fun x h => ?_, fun S hS x y => ?_⟩
  · simp [OMA.S_mo_259760.omega]
  · refine Prod.ext (hV _ fun w => ?_) (hW _ fun v => ?_)
    · have := h (0, w)
      simpa [OMA.S_mo_259760.omega] using this
    · have := h (v, 0)
      simpa [OMA.S_mo_259760.omega] using this
  · simp only [OMA.S_mo_259760.omega, map_add, LinearMap.add_apply]
    rw [hS x.1 y.1]
    ring
