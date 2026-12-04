import OMAStatements.S_mo_45115
open OMA.S_mo_45115
open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_45115.main := by
  intro k hk d hd
  constructor
  · intro q hq ε hε μ
    exact MeasureTheory.measure_mono Set.inter_subset_right
  · let i : Fin k := ⟨0, hk⟩
    let p : MvPolynomial (Fin k × Fin 2) ℝ :=
      X (i, 0) ^ 2 + X (i, 1) ^ 2 - 1
    refine ⟨p, ?_, ?_, ?_⟩
    · intro hp
      have h := congrArg (eval (fun _ : Fin k × Fin 2 => (0 : ℝ))) hp
      norm_num [p] at h
    · have h₀ : (X (R := ℝ) (i, (0 : Fin 2)) ^ 2).totalDegree ≤ 2 := by
        calc
          _ ≤ 2 * (X (R := ℝ) (i, (0 : Fin 2))).totalDegree :=
            totalDegree_pow _ _
          _ = 2 := by simp
      have h₁ : (X (R := ℝ) (i, (1 : Fin 2)) ^ 2).totalDegree ≤ 2 := by
        calc
          _ ≤ 2 * (X (R := ℝ) (i, (1 : Fin 2))).totalDegree :=
            totalDegree_pow _ _
          _ = 2 := by simp
      apply le_trans _ hd
      unfold p
      apply le_trans (totalDegree_sub _ _)
      apply max_le
      · exact le_trans (totalDegree_add _ _) (max_le h₀ h₁)
      · simp
    · intro ε hε
      have hs : torus k ⊆ {x : Ambient k | eval (fun j => x j) p = 0} := by
        intro x hx
        change ∀ j : Fin k, x (j, 0) ^ 2 + x (j, 1) ^ 2 = 1 at hx
        change eval (fun j => x j) p = 0
        simp [p, hx i]
      have he :
          Metric.thickening ε {x : Ambient k | eval (fun j => x j) p = 0}
            ∩ torus k = torus k := by
        apply Set.Subset.antisymm Set.inter_subset_right
        intro x hx
        exact ⟨(Metric.self_subset_thickening hε _) (hs hx), hx⟩
      exact ⟨he, fun μ => congrArg (fun s => μ s) he⟩
