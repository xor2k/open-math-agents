import OMAStatements.S_mo_412755
import Mathlib.GroupTheory.GroupAction.Blocks

theorem OMA.solution : type_of% @OMA.S_mo_412755.main := by
  intro G X _ _
  refine ⟨MulAction.mem_orbit_self, ?_, MulAction.orbit.eq_or_disjoint⟩
  exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x, MulAction.mem_orbit_self x⟩
