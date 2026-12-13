import OMAStatements.S_mo_321002
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Algebra.Group.Subgroup.Ker

theorem OMA.solution : type_of% @OMA.S_mo_321002.main := by
  intro K E L _ _ _ _ _ _ _ _ _
  constructor
  · refine ⟨(Units.map (Algebra.norm K : L →* K)).range, fun k => ?_⟩
    rw [MonoidHom.mem_range]
    exact exists_congr fun x => ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩
  · intro x
    refine ⟨Units.map (Algebra.norm E : L →* E) x, ?_⟩
    change Algebra.norm K (Algebra.norm E (x : L)) = _
    rw [Algebra.norm_norm]
