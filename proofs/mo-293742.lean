import OMAStatements.S_mo_293742

open OMA.S_mo_293742

private abbrev Hyperboloid := {x : Fin 3 → ℝ // form 1 x x = 1}

private def qsRotation (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![0, -x 2, x 1]

private lemma qsRotation_continuous : Continuous (fun p : Hyperboloid => qsRotation p.1) := by
  apply continuous_pi
  intro i
  fin_cases i
  · simpa [qsRotation] using (continuous_const : Continuous (fun _ : Hyperboloid => (0 : ℝ)))
  · change Continuous (fun p : Hyperboloid => -p.1 2)
    exact ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val).neg
  · simpa [qsRotation, Function.comp_def] using
      (continuous_apply (1 : Fin 3)).comp continuous_subtype_val

private lemma qsRotation_tangent (x : Fin 3 → ℝ) : form 1 x (qsRotation x) = 0 := by
  norm_num [form, Fin.sum_univ_three, qsRotation]
  simp
  ring

private lemma qsRotation_ne_zero (p : Hyperboloid) : qsRotation p.1 ≠ 0 := by
  intro hz
  have h₁ : p.1 1 = 0 := by
    simpa [qsRotation] using congrFun hz (2 : Fin 3)
  have h₂ : p.1 2 = 0 := by
    simpa [qsRotation] using congrFun hz (1 : Fin 3)
  have h := p.2
  norm_num [form, Fin.sum_univ_three, h₁, h₂] at h
  nlinarith [sq_nonneg (p.1 0)]

theorem OMA.solution : type_of% @OMA.S_mo_293742.main := by
  intro h
  have hρ : rho 3 = 1 := by
    simp [rho, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
  have hn := h 3 1 (by decide)
  apply hn
  rw [hρ]
  refine ⟨fun _ => ⟨fun p : Hyperboloid => qsRotation p.1, qsRotation_continuous⟩, ?_, ?_⟩
  · intro p i
    exact qsRotation_tangent p.1
  · intro p
    have hp := qsRotation_ne_zero p
    exact linearIndependent_unique_iff.mpr hp
