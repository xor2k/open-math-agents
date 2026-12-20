import OMAStatements.S_mo_511317

theorem OMA.solution : type_of% @OMA.S_mo_511317.main := by
  intro n Xn Xnm1 Cn Cnm1 _ _ _ _ D _
  obtain ⟨sec, hs⟩ := D.splitEpi
  have cancel (f : Cn →+ Cnm1) : (f.comp D.p).comp sec = f := by
    change f.comp (D.p.comp sec) = f
    rw [hs]
    rfl
  constructor
  · refine ⟨sec, hs, ?_⟩
    rw [← D.key, cancel]
  · intro δ h
    exact (cancel δ).symm.trans ((congrArg (fun f : Xn →+ Cnm1 => f.comp sec)
      (h.trans D.key.symm)).trans (cancel D.filtDiff))
