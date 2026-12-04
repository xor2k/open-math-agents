import OMAStatements.S_mo_386795
open OMA.S_mo_386795

theorem OMA.solution : type_of% @OMA.S_mo_386795.main := by
  intro X _
  constructor
  · intro h P ι Q hPQ
    exact isCompact_iff_finite_subcover.mp
      ((TopologicalSpace.noetherianSpace_iff_opens X).mp h P)
      (fun i => (Q i : Set X)) (fun i => (Q i).isOpen) hPQ
  · intro h
    apply (TopologicalSpace.noetherianSpace_iff_opens X).mpr
    intro P
    apply isCompact_iff_finite_subcover.mpr
    intro ι U hU hPU
    exact h P ι (fun i => ⟨U i, hU i⟩) hPU
