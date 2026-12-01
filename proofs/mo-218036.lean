import OMAStatements.S_mo_218036

open CategoryTheory OMA.S_mo_218036

/-- The retract criterion from HJRW's comment on MathOverflow 218036. -/
theorem OMA.solution : type_of% @OMA.S_mo_218036.main := by
  intro G₁ G₂ _ _ ι ρ h n
  have hsplit : rationalMap ι n ≫ rationalMap ρ n = 𝟙 _ := by
    calc
      rationalMap ι n ≫ rationalMap ρ n = rationalMap (ρ.comp ι) n := by
        exact
          (groupHomology.map_comp (A := Rep.trivial ℚ G₁ ℚ)
            (B := Rep.trivial ℚ G₂ ℚ) (C := Rep.trivial ℚ G₁ ℚ)
            ι ρ (𝟙 _) (𝟙 _) n).symm
      _ = 𝟙 _ := by
        rw [h]
        exact groupHomology.map_id n
  have hleft : Function.LeftInverse (rationalMap ρ n) (rationalMap ι n) := by
    intro x
    simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using
      congrArg (fun f => f x) hsplit
  exact ⟨hsplit, hleft.injective⟩
