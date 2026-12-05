import OMAStatements.S_mo_319665

/-- The nonzero indicator is multiplicative and distinguishes `X` from `0`,
although both evaluate to zero. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319665.main) := by
  classical
  intro h
  let F : Polynomial (ZMod 2) →* ZMod 2 :=
    { toFun := fun p => if p = 0 then 0 else 1
      map_one' := by simp
      map_mul' := by
        intro p q
        by_cases hp : p = 0 <;> by_cases hq : q = 0 <;> simp [mul_eq_zero, hp, hq] }
  have sendsUnits (p : Polynomial (ZMod 2)) (hp : IsUnit (Polynomial.eval 0 p)) :
      IsUnit (F p) := by
    have hp' : p ≠ 0 := by
      intro hzero
      exact hp.ne_zero (by simp [hzero])
    simp [F, hp']
  obtain ⟨G, hG⟩ := h (ZMod 2) (ZMod 2) F sendsUnits
  have hX := DFunLike.congr_fun hG (Polynomial.X : Polynomial (ZMod 2))
  have hzero := DFunLike.congr_fun hG (0 : Polynomial (ZMod 2))
  have hX' : G 0 = 1 := by
    simpa [F] using hX
  have hzero' : G 0 = 0 := by
    simpa [F] using hzero
  exact one_ne_zero (hX'.symm.trans hzero')
