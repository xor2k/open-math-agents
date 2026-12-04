import OMAStatements.S_mo_325948

open OMA.S_mo_325948

theorem OMA.solution : type_of% @OMA.S_mo_325948.main := by
  intro S V _ _ g C δ br D E hg hC hDt hEt hDg hEg
  let A := E - D
  have hA (x y : V) : A x y = E x y - D x y := by
    simp only [A, AddMonoidHom.sub_apply]
  have hAs (x y : V) : A x y = A y x := by
    rw [hA, hA]
    calc
      E x y - D x y =
          (E x y - E y x) - (D x y - D y x) + (E y x - D y x) := by abel
      _ = E y x - D y x := by rw [hEt, hDt, sub_self, zero_add]
  have hmetric (x y z : V) :
      g (endDeriv D C x y) z = g (C (A x y)) z + g (C (A x z)) y := by
    calc
      g (endDeriv D C x y) z =
          g z (D x (C y)) - g z (C (D x y)) := by
        simp only [endDeriv, map_sub, AddMonoidHom.sub_apply]
        rw [hg (D x (C y)) z, hg (C (D x y)) z]
      _ = (g (D x z) (C y) + g z (D x (C y))) -
          g (D x z) (C y) - g z (C (D x y)) := by abel
      _ = _ := by
        rw [← hDg, hEg]
        simp only [hA, map_sub, AddMonoidHom.sub_apply]
        rw [hg (C (E x y)) z, hg (C (D x y)) z, hC (E x z) y, hC (D x z) y]
        abel
  constructor
  · intro x y z
    change 2 * g (C (A x y)) z = _
    rw [hmetric x y z, hmetric y x z, hmetric z x y,
      hAs y x, hAs z x, hAs z y, two_mul]
    abel
  · have hE : E = D + A := by
      dsimp only [A]
      abel
    intro x y z w
    have hcurv :
        curvature E br x y z = curvature D br x y z +
          (D x (A y z) - A y (D x z) - A (D x y) z -
            (D y (A x z) - A x (D y z) - A (D y x) z) +
            (A x (A y z) - A y (A x z))) := by
      rw [hE]
      simp only [curvature, AddMonoidHom.add_apply, map_add, ← hDt x y, map_sub,
        AddMonoidHom.sub_apply]
      abel
    change g (curvature E br x y z) (C w) - g (curvature D br x y z) w =
      g (curvature D br x y z) (C w - w) +
        g (D x (A y z) - A y (D x z) - A (D x y) z -
          (D y (A x z) - A x (D y z) - A (D y x) z) +
          (A x (A y z) - A y (A x z))) (C w)
    rw [hcurv]
    simp only [AddMonoidHom.add_apply, map_add, map_sub]
    abel
