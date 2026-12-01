import OMAStatements.S_mo_428756

/-- The two transports compose to the stabilizer element `g * σ`
(DCM, MathOverflow 428756). -/
theorem OMA.solution : type_of% @OMA.S_mo_428756.main := by
  intro G A _ _ σ hσ y g hg
  refine ⟨⟨g * σ, MulAction.mem_stabilizer_iff.mpr ?_⟩, ?_⟩
  · rw [mul_smul, hg]
  · intro h
    change g * (h : G) * g⁻¹ = (g * σ) * (h : G) * (g * σ)⁻¹
    rw [mul_inv_rev, mul_assoc g σ (h : G), hσ (h : G)]
    simp [mul_assoc]
