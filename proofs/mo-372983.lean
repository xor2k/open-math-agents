import OMAStatements.S_mo_372983

open OMA.S_mo_372983

/-- The lowering sequence of colors `0, 1, 0` stops at the third crystal step.
The corresponding commutators send `E₁₃` to `E₂₃`, then to `E₃₃ - E₂₂`,
and finally to `E₂₁`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372983.main) := by
  intro h
  let w : List Letter := [(0, false), (1, false), (0, false)]
  have hCrystal : crystalWord w = none := rfl
  have hEntry : lieWord w 1 0 = 1 := by
    have castZero : (0 : Color).castSucc = (0 : Ix) := rfl
    have castOne : (1 : Color).castSucc = (1 : Ix) := rfl
    have succZero : (0 : Color).succ = (1 : Ix) := rfl
    have succOne : (1 : Color).succ = (2 : Ix) := rfl
    norm_num [w, lieWord, lieStep, castZero, castOne, succZero, succOne,
      unitMat, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_three]
    norm_num [Fin.ext_iff]
  have hZero : lieWord w 1 0 = 0 :=
    congrArg (fun M : Mat => M 1 0) (h w hCrystal)
  exact one_ne_zero (hEntry.symm.trans hZero)
