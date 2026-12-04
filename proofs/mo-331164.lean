import OMAStatements.S_mo_331164
open OMA.S_mo_331164

theorem OMA.solution : type_of% @OMA.S_mo_331164.main := by
  intro V inst D br hbr hb hdb x y z F
  have hskew (a b c) : R D br a b c = -R D br b a c := by
    simp only [R, OMA.S_mo_331164.comm, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, hbr, map_sub]
    abel
  have hsubLeft (a b c) : R D br (a - b) c = R D br a c - R D br b c := by
    ext t
    simp only [R, OMA.S_mo_331164.comm, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, hbr, map_sub]
    abel
  have hsubRight (a b c) : R D br a (b - c) = R D br a b - R D br a c := by
    ext t
    simp only [R, OMA.S_mo_331164.comm, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, hbr, map_sub]
    abel
  have hd : dR D br y x z - dR D br x y z = dR D br z x y := by
    calc
      _ = dR D br z x y -
          (dR D br x y z - dR D br y x z + dR D br z x y) := by abel
      _ = _ := by rw [hdb x y z, sub_zero]
  apply Prod.ext
  · change
      D x (D y z - F y) - (OMA.S_mo_331164.comm (D y) F - R D br y z) x -
        (D y (D x z - F x) - (OMA.S_mo_331164.comm (D x) F - R D br x z) y) -
        (D (br x y) z - F (br x y)) = 0
    calc
      _ = R D br x y z + R D br y z x - R D br x z y := by
        unfold R
        simp only [OMA.S_mo_331164.comm, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, hbr, map_sub]
        abel
      _ = 0 := by rw [hskew x z y, sub_neg_eq_add, hb x y z]
  · change
      OMA.S_mo_331164.comm (D x) (OMA.S_mo_331164.comm (D y) F - R D br y z) - R D br x (D y z - F y) -
        (OMA.S_mo_331164.comm (D y) (OMA.S_mo_331164.comm (D x) F - R D br x z) - R D br y (D x z - F x)) -
        (OMA.S_mo_331164.comm (D (br x y)) F - R D br (br x y) z) =
      dR D br z x y + OMA.S_mo_331164.comm (R D br x y) F + R D br x (F y) - R D br y (F x)
    rw [← hd, show R D br x y = OMA.S_mo_331164.comm (D x) (D y) - D (br x y) from rfl]
    rw [hbr x y]
    ext t
    simp only [dR, hsubLeft, hsubRight, OMA.S_mo_331164.comm, AddMonoidHom.add_apply,
      AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, map_sub]
    abel
