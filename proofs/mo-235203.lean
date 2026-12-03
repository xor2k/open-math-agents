import OMAStatements.S_mo_235203

open OMA.S_mo_235203

theorem OMA.solution : type_of% @OMA.S_mo_235203.main := by
  constructor
  · intro a
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hre := congrArg Complex.re h
    simpa [Complex.add_re, Complex.mul_re] using hre
  · intro z
    constructor
    · intro h
      by_contra hz
      have hu : IsUnit (-z) := isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hz)
      exact (isUnit_iff_ne_zero.mp (h 1 (-z) hu)) (by simp)
    · rintro rfl a u hu
      simpa using hu
