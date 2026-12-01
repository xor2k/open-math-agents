import OMAStatements.S_mo_297639

theorem OMA.solution : type_of% @OMA.S_mo_297639.main := by
  intro E _ _ _ R center r P S hSemigroup
  have hZero : S 0 = P := by
    simp only [S, P, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  have hFixed (t : ℝ) (ht : 0 ≤ t) (x : E) : P (S t x) = S t x := by
    have h : S t = P.comp (S t) := by
      simpa only [zero_add, hZero] using hSemigroup 0 t le_rfl ht
    exact congrArg (fun T : E →L[ℂ] E => T x) h.symm
  have hRange : ∀ x ∈ Set.range P, S 0 x = x := by
    rintro _ ⟨y, rfl⟩
    simpa only [hZero] using hFixed 0 le_rfl y
  refine ⟨hZero, fun t ht x => ⟨S t x, hFixed t ht x⟩, hRange, ?_⟩
  constructor
  · intro hId
    rw [← hZero, hId]
    exact fun x => ⟨x, rfl⟩
  · intro hSurjective
    apply ContinuousLinearMap.ext
    intro x
    exact hRange x (hSurjective x)
