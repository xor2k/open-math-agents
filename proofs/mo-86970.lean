import OMAStatements.S_mo_86970

open MeasureTheory Set OMA.S_mo_86970

/-- Coordinate projection makes every moment insensitive to the second coordinate. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86970.main) := by
  intro reconstruct
  let g : (Fin 2 → ℝ) → ℝ := fun x => x 0
  have hconvex : Convex ℝ (positiveOrthant 2) := by
    rw [show positiveOrthant 2 = univ.pi (fun _ : Fin 2 => Ioi (0 : ℝ)) by
      ext x
      simp [positiveOrthant]]
    exact convex_pi (fun _ _ => convex_Ioi _)
  have hconcave : ConcaveOn ℝ (positiveOrthant 2) g :=
    (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).concaveOn hconvex
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) g (positiveOrthant 2) :=
    contDiffOn_apply ℝ ℝ 0 _
  let x : positiveOrthant 2 := ⟨![1, 1], by
    intro i
    fin_cases i <;> norm_num⟩
  let y : positiveOrthant 2 := ⟨![1, 2], by
    intro i
    fin_cases i <;> norm_num⟩
  have hxy : x ≠ y := by
    intro h
    have h₁ := congrArg (fun z : positiveOrthant 2 => z.val 1) h
    change (1 : ℝ) = 2 at h₁
    norm_num at h₁
  have heq := reconstruct 2 (by decide) g (fun z hz => hz 0) (fun _ _ _ _ => rfl)
    hconcave hsmooth (Measure.dirac x) (Measure.dirac y) (by
      intro k p
      simp only [moment, integral_dirac]
      rfl)
  exact dirac_ne_dirac hxy heq
