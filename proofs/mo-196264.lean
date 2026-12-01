import OMAStatements.S_mo_196264

open OMA.S_mo_196264 (coordinate)

theorem OMA.solution : type_of% @OMA.S_mo_196264.main := by
  intro G _ T _ Γ _ _ _ hT
  have carry (y z : T) : coordinate hT y z • y = z :=
    (Classical.choose_spec (hT y z)).1
  have unique (y z : T) (g : G) (hg : g • y = z) : g = coordinate hT y z :=
    (hT y z).unique hg (carry y z)
  have diagonal (y : T) : coordinate hT y y = 1 :=
    (unique y y 1 (one_smul G y)).symm
  have independent (y z : T) (σ : Γ) :
      coordinate hT y (σ • y) = coordinate hT z (σ • z) := by
    obtain ⟨g, hg, _⟩ := hT y z
    subst z
    apply unique
    calc
      coordinate hT y (σ • y) • (g • y) = g • (coordinate hT y (σ • y) • y) :=
        smul_comm _ _ _
      _ = g • (σ • y) := congrArg (fun t => g • t) (carry y (σ • y))
      _ = σ • (g • y) := (smul_comm σ g y).symm
  refine ⟨?_, independent, ?_⟩
  · intro y σ
    simp only [diagonal, inv_one, mul_one]
  · intro y
    refine ⟨{ toFun := fun σ => coordinate hT y (σ • y)
              map_one' := by rw [one_smul, diagonal]
              map_mul' := ?_ }, fun _ => rfl⟩
    intro σ τ
    symm
    apply unique
    calc
      (coordinate hT y (σ • y) * coordinate hT y (τ • y)) • y =
          coordinate hT y (σ • y) • (τ • y) := by rw [mul_smul, carry]
      _ = coordinate hT (τ • y) (σ • (τ • y)) • (τ • y) := by
        rw [independent y (τ • y) σ]
      _ = σ • (τ • y) := carry _ _
      _ = (σ * τ) • y := (mul_smul σ τ y).symm
