import OMAStatements.S_mo_362200

open MeasureTheory OMA.S_mo_362200

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362200.main) := by
  intro h
  let v : ℝ → ℝ := fun _ => 1
  let f : ℝ → ℝ := fun _ => -1
  have hdist : Integrable (fun x => weightedDistance v 1 x 0)
      (Measure.dirac (0 : ℝ)) :=
    integrable_dirac (by simp)
  have hf : Integrable f (Measure.dirac (0 : ℝ)) := integrable_const _
  have hLip : lipSeminorm (weightedDistance v 1) f = 0 := by
    unfold lipSeminorm
    have hset :
        {s : ℝ | ∃ x y : ℝ, x ≠ y ∧ s = |f x - f y| / weightedDistance v 1 x y}
          = {0} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, y, _, rfl⟩
        simp [f]
      · rintro rfl
        exact ⟨0, 1, zero_ne_one, by simp [f]⟩
    rw [hset, csSup_singleton]
  have hDeriv : derivSeminorm v 1 f = 0 := by
    unfold derivSeminorm
    have hset : {s : ℝ | ∃ x : ℝ, s = ‖fderiv ℝ f x‖ / v x ^ (1 : ℝ)} = {0} := by
      ext s
      simp [f]
    rw [hset, csSup_singleton]
  have heq := h ℝ v 1 (Measure.dirac (0 : ℝ)) f continuous_const
    ⟨1, zero_lt_one, fun _ => le_rfl⟩ zero_lt_one le_rfl hdist hf
    (differentiable_const _) ⟨0, le_rfl, fun _ _ => by simp [f]⟩
  rw [hLip, hDeriv, integral_dirac] at heq
  norm_num [f] at heq
