import OMAStatements.S_mo_301594

open OMA.S_mo_301594

theorem OMA.solution : type_of% @OMA.S_mo_301594.main := by
  let D : Operator :=
    { toFun := fun p => Polynomial.X * p
      map_add' := fun p q => mul_add _ p q
      map_smul' := by
        intro a p
        change Polynomial.X * (a • p) = a • (Polynomial.X * p)
        simp only [Algebra.smul_def]
        ring }
  refine ⟨Polynomial.X, D, ?_, ?_, ?_, ?_⟩
  · intro p
    rfl
  · intro a p q _ hp
    change (Polynomial.X * p).eval a / q.eval a = 0
    simp [Polynomial.eval_mul, hp]
  · intro a h hah p q _
    have hh : h = 0 := add_left_cancel (hah.trans (add_zero a).symm)
    subst h
    simp [OMA.S_mo_301594.translate]
  · intro hinv
    have h := hinv (1 : ℂ) (1 : CoordinateRing)
    change Polynomial.X * OMA.S_mo_301594.translate 1 1 =
      OMA.S_mo_301594.translate 1 (Polynomial.X * 1) at h
    have he := congrArg (Polynomial.eval (0 : ℂ)) h
    simpa [OMA.S_mo_301594.translate] using he
