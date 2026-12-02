import OMAStatements.S_mo_221415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_221415.main := by
  open OMA.S_mo_221415 in
  refine ⟨⟨continuous_induced_dom, fun τ hτ => ?_⟩, fun U => ?_, fun γ δ => ?_⟩
  · exact continuous_iff_le_induced.mp hτ
  · exact isOpen_induced_iff
  · let _ := lengthTopology
    have hi : Topology.IsInducing arclength := ⟨rfl⟩
    rw [← hi.inseparable_iff, inseparable_iff_eq]
