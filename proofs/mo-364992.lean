import OMAStatements.S_mo_364992

open OMA.S_mo_364992

theorem OMA.solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hpos : 0 < 1 - d ^ 2 / 4 := by
    have hprod : 0 < (2 - d) * (2 + d) :=
      mul_pos (sub_pos.mpr hd') (by linarith)
    nlinarith only [hprod]
  have hsquare : (Real.sqrt (1 - d ^ 2 / 4)) ^ 2 = 1 - d ^ 2 / 4 :=
    Real.sq_sqrt hpos.le
  refine ⟨Real.sqrt_pos.2 hpos, ?_⟩
  constructor
  · rintro ⟨h₁, h₂⟩
    have hprod : d * (2 * x - d) = 0 := by
      nlinarith only [h₁, h₂]
    have hx : x = d / 2 := by
      have hzero := (mul_eq_zero.mp hprod).resolve_left hd.ne'
      linarith only [hzero]
    refine ⟨hx, ?_⟩
    rw [hx] at h₁
    have hyprod :
        (y - Real.sqrt (1 - d ^ 2 / 4)) * (y + Real.sqrt (1 - d ^ 2 / 4)) = 0 := by
      nlinarith only [h₁, hsquare]
    rcases mul_eq_zero.mp hyprod with hy | hy
    · left
      linarith only [hy]
    · right
      linarith only [hy]
  · rintro ⟨rfl, rfl | rfl⟩ <;> constructor <;> nlinarith only [hsquare]
