import OMAStatements.S_mo_133561

open OMA.S_mo_133561

/-- With no vertices and no parts, pairwise goodness is vacuous and the strict
error bound requires `0 < 0`. -/
theorem OMA.solution : type_of% @OMA.S_mo_133561.main := by
  intro ε _ guarantee
  obtain ⟨recover, hRecover⟩ := guarantee Empty 0 1
  let e : Fin 0 × Fin 1 ≃ Empty := Equiv.equivOfIsEmpty _ _
  let W : Empty → Empty → ℝ := fun _ _ => 0
  have hWeights : ∀ u v, 0 ≤ W u v ∧ W u v = W v u := by
    intro u
    exact u.elim
  have hGood : pairwiseGood ε W e := by
    intro i
    exact Fin.elim0 i
  have hBound := hRecover W e hWeights hGood
  simp [errors] at hBound
