import OMAStatements.S_mo_116080

open OMA.S_mo_116080

/-- At `q = 2`, the prescribed actions of `B` and `C` do not commute on `e 0`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_116080.main) := by
  intro h
  obtain ⟨A, B, C, D, actions, relations⟩ :=
    h (2 : ℂ) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, _, hB₀, hB₁, _, _, hC₀, _, hC₂, _⟩ := actions
  obtain ⟨_, _, _, _, hBC, _⟩ := relations
  have hVec : B (C (e 0)) = C (B (e 0)) :=
    congrArg (fun T : Module.End ℂ V => T (e 0)) hBC
  rw [hC₀, hB₀, map_smul, map_smul, hB₁, hC₂] at hVec
  have hCoord := congrArg (fun v : V => v 3) hVec
  norm_num [Pi.smul_apply, smul_eq_mul, e] at hCoord
