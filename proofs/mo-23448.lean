import OMAStatements.S_mo_23448

open CategoryTheory HomologicalComplex TensorProduct OMA.S_mo_23448

theorem OMA.solution : type_of% @OMA.S_mo_23448.main := by
  intro k _ _
  constructor
  · intro S T h h' φ n
    have comm : connection h n ≫ homologyMap φ.τ₁ (n+1) =
        homologyMap φ.τ₃ n ≫ connection h' n :=
      HomologySequence.δ_naturality φ h h' n (n+1) rfl
    refine ⟨comm, ?_⟩
    intro x y hxy hx
    subst y
    change (homologyMap φ.τ₃ n ≫ connection h' n) x = 0
    rw [← comm, ModuleCat.comp_apply, hx, map_zero]
  · intro A L _ _ _ _ _ _ _ _
    have : Algebra.FormallyEtale A L :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors A)
    refine ⟨KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A L, ?_⟩
    intro a
    rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
