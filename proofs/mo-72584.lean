import OMAStatements.S_mo_72584

/-!
The mixed Jacobi identity in amine's MathOverflow answer is obtained by
subtracting the Jacobi identities for the two brackets from that for their sum.
https://mathoverflow.net/questions/72584/hamiltonians-of-compatible-poisson-tensors
-/

open OMA.S_mo_72584 in
theorem OMA.solution : type_of% @OMA.S_mo_72584.main := by
  intro E _ _ _ G _ _ _ _ _ _ P Q hP hQ hPQ f g h
  have jacobiP := DFunLike.congr_fun (hP.2 f g) h
  have jacobiQ := DFunLike.congr_fun (hQ.2 f g) h
  have jacobiPQ := DFunLike.congr_fun (hPQ.2 f g) h
  simp only [Derivation.commutator_apply, LinearMap.add_apply, Derivation.add_apply, map_add]
    at jacobiP jacobiQ jacobiPQ
  refine ⟨?_, ?_, ?_⟩
  · unfold tensorLieDerivative
    linear_combination (norm := abel) jacobiPQ - jacobiP - jacobiQ
  · rw [Derivation.commutator_apply]
    unfold tensorLieDerivative
    abel
  · rw [Derivation.commutator_apply]
    unfold tensorLieDerivative
    abel
