import OMAStatements.S_wpc_bloch_kato_l_values

open OMA.S_wpc_bloch_kato_l_values

theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_bloch_kato_l_values.main) := by
  intro h
  let M₀ : Motive ℚ := ⟨fun _ => 1, fun _ => 0, fun _ => 0, fun _ => 1, fun _ => 1, fun _ => 1⟩
  let M₁ : Motive ℚ := ⟨fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 1, fun _ => 1⟩
  have h₀ : orderOfVanishing (fun _ => 1) (↑(0 : ℤ) : ℂ) = 0 := by
    simpa [M₀] using (h ℚ M₀ 0).1
  have h₁ : orderOfVanishing (fun _ => 1) (↑(0 : ℤ) : ℂ) = 1 := by
    simpa [M₁] using (h ℚ M₁ 0).1
  exact zero_ne_one (h₀.symm.trans h₁)
