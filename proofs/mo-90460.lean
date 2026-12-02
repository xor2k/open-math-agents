import OMAStatements.S_mo_90460

open MeasureTheory OMA.S_mo_90460 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90460.main) := by
  classical
  rintro ⟨X, _, ⟨x⟩, h⟩
  let δ : SignedMeasure X := VectorMeasure.dirac x (1 : ℝ)
  let p : O X := SymmetricAlgebra.ι ℝ (SignedMeasure X) δ
  have h_eval (U : {s : Set X // MeasurableSet s}) : e X U p = δ U.1 :=
    SymmetricAlgebra.lift_ι_apply (evalLin X U.1) δ
  have h_values (U : {s : Set X // MeasurableSet s}) : e X U p = 0 ∨ e X U p = 1 := by
    rw [h_eval]
    by_cases hx : x ∈ U.1
    · exact Or.inr (VectorMeasure.dirac_apply_of_mem U.2 hx)
    · exact Or.inl (VectorMeasure.dirac_apply_of_notMem hx)
  -- Martin Brandenburg's construction lifts a sum of evaluations, here twice evaluation at `univ`.
  let f : O X →+* ℝ := (SymmetricAlgebra.lift ((2 : ℝ) • evalLin X Set.univ)).toRingHom
  have hf : f p = 2 := by
    change SymmetricAlgebra.lift ((2 : ℝ) • evalLin X Set.univ)
      (SymmetricAlgebra.ι ℝ (SignedMeasure X) δ) = 2
    rw [SymmetricAlgebra.lift_ι_apply]
    change (2 : ℝ) * VectorMeasure.dirac x (1 : ℝ) Set.univ = 2
    rw [VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ x), mul_one]
  rcases h with h_surj | h_sep
  · obtain ⟨U, hU⟩ := h_surj f
    have h_two : e X U p = 2 := (DFunLike.congr_fun hU p).trans hf
    have h_zero_or_one := h_values U
    norm_num [h_two] at h_zero_or_one
  · have h_idempotent : p * p = p := by
      apply h_sep
      intro U
      rw [map_mul]
      rcases h_values U with h_zero | h_one
      · simp [h_zero]
      · simp [h_one]
    have h_four_eq_two := congrArg (fun q => f q) h_idempotent
    norm_num [hf] at h_four_eq_two
