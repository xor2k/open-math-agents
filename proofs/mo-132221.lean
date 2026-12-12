import OMAStatements.S_mo_132221

open MeasureTheory OMA.S_mo_132221

theorem OMA.solution : type_of% @OMA.S_mo_132221.main := by
  intro G X m P hP act
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c x
    simp [transferOp, integral_const, Measure.real]
  · intro f hf x
    unfold transferOp
    exact integral_nonneg (fun g => hf (act g x))
  · intro f C _ hf x
    have h : ∀ᵐ g ∂P, ‖f (act g x)‖ ≤ C :=
      Filter.Eventually.of_forall fun g => by
        simpa only [Real.norm_eq_abs] using hf (act g x)
    simpa [transferOp, Real.norm_eq_abs, Measure.real] using
      norm_integral_le_of_norm_le_const h
  · intro f₁ f₂ a b x h₁ h₂
    unfold transferOp
    rw [integral_add (h₁.const_mul a) (h₂.const_mul b),
      integral_const_mul, integral_const_mul]
