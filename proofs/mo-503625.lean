import OMAStatements.S_mo_503625

open OMA.S_mo_503625

private theorem alpha_heisBracket (x f g df2 dg1 : Int) :
    alphaForm x (heisBracket x f g df2 dg1) = f * g := by
  simp [alphaForm, heisBracket, add3, smul3, X1, X2, X3]
  rw [Int.mul_comm (f * dg1) x] <;> omega

theorem OMA.solution : type_of% @OMA.S_mo_503625.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro x c
    cases c with
    | mk cx cy cz =>
      simp [stdToFrame, frameToStd, add3, smul3, X1, X2, X3]
      rw [Int.mul_comm cy x] <;> omega
  · intro x v
    cases v with
    | mk vx vy vz =>
      simp [stdToFrame, frameToStd, add3, smul3, X1, X2, X3]
      rw [Int.mul_comm vy x] <;> omega
  · intro x
    simp [alphaForm, X1, X2, X3]
  · exact alpha_heisBracket
  · intro x f g df2 dg1 hf hg h
    have hz := congrArg (alphaForm x) h
    rw [alpha_heisBracket] at hz
    exact Int.mul_ne_zero hf hg (by simpa [alphaForm] using hz)
  · intro x y z
    simp [prodChart, prodChartInv]
  · intro u v w
    simp [prodChart, prodChartInv]
  · intro u v w
    simp [dProdChartInv, X1, Y2, X3, prodChartInv]
