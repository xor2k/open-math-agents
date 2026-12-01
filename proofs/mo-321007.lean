import OMAStatements.S_mo_321007

open OMA.S_mo_321007

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321007.main) := by
  intro h
  obtain ⟨e⟩ := h 4 (by decide)
  -- The standard representation is the kernel of a nonzero coordinate sum.
  have standardDim : Module.finrank ℚ (Standard 4) = 3 := by
    let coordinateSum : (Fin 4 → ℚ) →ₗ[ℚ] ℚ := ∑ i : Fin 4, LinearMap.proj i
    have nonzero : coordinateSum ≠ 0 := by
      intro hz
      have heval := LinearMap.congr_fun hz (fun _ => 1)
      norm_num [coordinateSum, LinearMap.sum_apply] at heval
    have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero nonzero
    change Module.finrank ℚ (Standard 4) + 1 = Module.finrank ℚ (Fin 4 → ℚ) at hdim
    simpa [Module.finrank_pi] using hdim
  -- The wedge coordinates are indexed by the three increasing pairs in Fin 3.
  have wedgeDim : Module.finrank ℚ (WedgeCoords 4) = 3 := by
    rw [Module.finrank_pi]
    decide
  have hdim := e.finrank_eq
  norm_num [Module.finrank_tensorProduct, Module.finrank_prod, standardDim, wedgeDim,
    CommSemiring.finrank_self] at hdim
