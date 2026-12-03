import OMAStatements.S_mo_175738

open OMA.S_mo_175738

theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  have hdouble : ∀ x : ZMod 4 × ZMod 2, x + x = 0 ∨ x + x = (2, 0) := by
    decide
  have hone : ((1, 0) : ZMod 4 × ZMod 2) + (1, 0) = (2, 0) := by
    decide
  have hne : ((2, 0) : ZMod 4 × ZMod 2) ≠ 0 := by
    decide
  have hmap : f (2, 0) = f (1, 0) + f (1, 0) := by
    calc
      f (2, 0) = f ((1, 0) + (1, 0)) := congrArg (fun x => f x) hone.symm
      _ = f (1, 0) + f (1, 0) := f.map_add _ _
  rcases hdouble (f (1, 0)) with hzero | htwo
  · have hfzero : f (2, 0) = f 0 := (hmap.trans hzero).trans f.map_zero.symm
    exact (hne (f.injective hfzero)).elim
  · exact hmap.trans htwo
