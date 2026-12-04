import OMAStatements.S_mo_371427

open OMA.S_mo_371427

abbrev Poly371427 := MvPolynomial ℕ ℚ

theorem OMA.solution : type_of% @OMA.S_mo_371427.main := by
  constructor
  · intro D E h
    apply Derivation.ext
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p k hp => simp [Derivation.leibniz, hp, congrFun h k]
  · intro f
    let F : Poly371427 →ₐ[ℚ] TrivSqZeroExt Poly371427 Poly371427 :=
      MvPolynomial.aeval (fun k => ⟨MvPolynomial.X k, f k⟩)
    have hk (k : ℕ) :
        F (MvPolynomial.X k) = (⟨MvPolynomial.X k, f k⟩ : TrivSqZeroExt Poly371427 Poly371427) := by
      exact MvPolynomial.aeval_X _ _
    have hkfst (k : ℕ) : (F (MvPolynomial.X k)).fst = MvPolynomial.X k := by
      rw [hk]
      rfl
    have hF (p : Poly371427) : (F p).fst = p := by
      induction p using MvPolynomial.induction_on with
      | C r =>
        simp [F]
        rfl
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p k hp =>
        rw [map_mul, TrivSqZeroExt.fst_mul, hp, hkfst]
    let D : Derivation ℚ Poly371427 Poly371427 :=
      { toLinearMap :=
          { toFun := fun p => (F p).snd
            map_add' := by
              intro p q
              change (F (p + q)).snd = (F p).snd + (F q).snd
              rw [map_add]
              rfl
            map_smul' := by
              intro r p
              change (F (r • p)).snd = r • (F p).snd
              rw [map_smul]
              rfl }
        map_one_eq_zero' := by
          change (F 1).snd = 0
          rw [map_one]
          rfl
        leibniz' := by
          intro p q
          change (F (p * q)).snd = p • (F q).snd + q • (F p).snd
          rw [map_mul]
          simp [TrivSqZeroExt.snd_mul, hF, smul_eq_mul, mul_comm, add_comm] }
    refine ⟨D, ?_⟩
    funext k
    change (F (MvPolynomial.X k)).snd = f k
    rw [hk]
    rfl
