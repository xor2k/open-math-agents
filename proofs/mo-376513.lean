import OMAStatements.S_mo_376513

open OMA.S_mo_376513
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_376513.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ _
    constructor
    · intro h
      let f : C(ℝ, {z : ℂ // z ≠ 0}) :=
        ⟨fun t => ⟨charFun μ t, h t⟩, (continuous_charFun (μ := μ)).subtype_mk h⟩
      let p (z : ℂ) : {w : ℂ // w ≠ 0} := ⟨Complex.exp z, Complex.exp_ne_zero z⟩
      have hp : IsCoveringMap p := Complex.isCoveringMap_exp
      have hf : p 0 = f 0 := by
        apply Subtype.ext
        change Complex.exp 0 = charFun μ 0
        simp [charFun_zero, Measure.real]
      have lift_iff (χ : C(ℝ, ℂ)) :
          p ∘ (χ : ℝ → ℂ) = (f : ℝ → {z : ℂ // z ≠ 0}) ↔
            Complex.exp ∘ (χ : ℝ → ℂ) = charFun μ := by
        constructor
        · intro e
          funext t
          exact congrArg Subtype.val (congrFun e t)
        · intro e
          funext t
          exact Subtype.ext (congrFun e t)
      obtain ⟨ψ, hψ, huniq⟩ := hp.existsUnique_continuousMap_lifts f 0 0 hf
      exact ⟨ψ, ⟨hψ.1, (lift_iff ψ).1 hψ.2⟩,
        fun χ e => huniq χ ⟨e.1, (lift_iff χ).2 e.2⟩⟩
    · rintro ⟨ψ, ⟨_, hψ⟩, _⟩ t
      rw [← hψ]
      exact Complex.exp_ne_zero _
  · intro μ _ ψ hψ
    constructor
    · intro he
      exact ⟨ψ, ⟨⟨hψ, he⟩, rfl⟩, fun _ h => h.2⟩
    · rintro ⟨χ, ⟨⟨_, hχ⟩, rfl⟩, _⟩
      exact hχ
  · let μ : Measure ℝ :=
      (2 : ENNReal)⁻¹ • (Measure.dirac 0 + Measure.dirac Real.pi)
    refine ⟨μ, ⟨?_⟩, 1, ?_⟩
    · change ((2 : ENNReal)⁻¹ • (Measure.dirac (0 : ℝ) + Measure.dirac Real.pi)) Set.univ = 1
      simp only [Measure.smul_apply, Measure.add_apply, Measure.dirac_apply_of_mem,
        Set.mem_univ, smul_eq_mul, one_add_one_eq_two]
      exact ENNReal.inv_mul_cancel (by norm_num) (by simp)
    · rw [charFun_apply]
      change (∫ x : ℝ, Complex.exp (↑(inner ℝ x (1 : ℝ)) * Complex.I)
          ∂((2 : ENNReal)⁻¹ • (Measure.dirac 0 + Measure.dirac Real.pi))) = 0
      rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
        (integrable_dirac (by simp)), integral_dirac, integral_dirac]
      simp [Complex.exp_pi_mul_I]
