import OMAStatements.S_mo_403513

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_403513.main := by
  constructor
  · intro Y X _ _ _ _ κ
    constructor
    · intro hκ
      let _ := hκ
      obtain ⟨f, hf, hlaw⟩ := κ.exists_measurable_map_eq_unitInterval
      exact ⟨f, measurable_pi_iff.mpr (fun _ => hf.of_uncurry_right), hf, hlaw⟩
    · rintro ⟨f, -, hf, hlaw⟩
      constructor
      intro y
      constructor
      rw [← hlaw y, Measure.map_apply hf.of_uncurry_left MeasurableSet.univ,
        preimage_univ, measure_univ]
  · let p : I := ⟨1 / 2, by constructor <;> norm_num⟩
    have hp : unitInterval.symm p = p := by
      apply Subtype.ext
      change (1 : ℝ) - 1 / 2 = 1 / 2
      norm_num
    let μ : Measure Bool := bernoulliMeasure true false p
    let _ : IsProbabilityMeasure μ := by
      dsimp [μ]
      infer_instance
    let f : Bool → Bool → ℝ := fun _ x => if x then 1 else 0
    let g : Bool → Bool → ℝ := fun y x => f y (if y then !x else x)
    refine ⟨μ, f, g, inferInstance, measurable_of_finite _, measurable_of_finite _, ?_, ?_⟩
    · intro y
      cases y
      · rfl
      · change (bernoulliMeasure true false p).map (f true) =
          (bernoulliMeasure true false p).map (g true)
        rw [map_bernoulliMeasure, map_bernoulliMeasure]
        change bernoulliMeasure (1 : ℝ) 0 p = bernoulliMeasure 0 1 p
        simp only [bernoulliMeasure_def, hp]
        exact add_comm _ _
    · let D : Set (ℝ × ℝ) := {z | z.1 = z.2}
      have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
      have hfD : (fun x => (f false x, f true x)) ⁻¹' D = univ := by
        ext x
        simp [D, f]
      have hgD : (fun x => (g false x, g true x)) ⁻¹' D = ∅ := by
        ext x
        cases x <;> norm_num [D, f, g]
      intro heq
      have h := congrArg (fun m : Measure (ℝ × ℝ) => m D) heq
      rw [Measure.map_apply (measurable_of_finite _) hD,
        Measure.map_apply (measurable_of_finite _) hD, hfD, hgD, measure_univ, measure_empty] at h
      exact one_ne_zero h
