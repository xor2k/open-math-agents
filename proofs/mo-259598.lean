import OMAStatements.S_mo_259598
open OMA.S_mo_259598

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259598.main) := by
  intro h
  let p : Fin 2 → ℝ := fun _ => 1 / 2
  let T : Fin 2 → ℝ := fun x => if x = 0 then 0 else 1
  have hp : IsProbabilityMass p := by
    norm_num [IsProbabilityMass, p, Fin.sum_univ_two]
  have hpos : ∀ x, 0 < p x := by
    intro x
    norm_num [p]
  have hmono : LikelihoodRatioMonotone p p T := by
    intro x y hxy
    exact le_rfl
  obtain ⟨c, habove, hbelow⟩ := h (Fin 2) p p T 1 hp hp hpos hmono
  have h₁ : 1 ≤ T 1 := by norm_num [T]
  have h₀ : T 0 < 1 := by norm_num [T]
  exact (not_lt_of_ge (habove 1 h₁)) (hbelow 0 h₀)
