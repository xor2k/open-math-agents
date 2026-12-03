import OMAStatements.S_mo_235798

open OMA.S_mo_235798

theorem OMA.solution : type_of% @OMA.S_mo_235798.main := by
  intro κ hκ
  have htwo : (2 : Cardinal) ≤ κ :=
    Cardinal.ofNat_le_aleph0.trans hκ
  have htwo_ne : (2 : Cardinal) ≠ 0 :=
    Cardinal.one_le_iff_ne_zero.mp Cardinal.one_lt_two.le
  refine ⟨?_, Cardinal.one_lt_two.ne⟩
  calc
    (1 : Cardinal) * κ = κ := one_mul κ
    _ = 2 * κ := (Cardinal.mul_eq_right hκ htwo htwo_ne).symm
