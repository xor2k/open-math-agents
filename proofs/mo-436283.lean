import OMAStatements.S_mo_436283

open OMA.S_mo_436283

theorem OMA.solution : type_of% @OMA.S_mo_436283.main := by
  intro D _
  -- A transverse diagonal stress has zero traction on the cross-section.
  let t : Stress := fun _ => Matrix.single 1 1 (1 : ℝ)
  have htraction : traction 0 = traction t := by
    funext p i
    change (0 : ℝ) = Matrix.single (1 : Fin 3) (1 : Fin 3) (1 : ℝ) i 0
    rw [Matrix.single_apply_of_col_ne _ _ (by decide : (1 : Fin 3) ≠ 0)]
  refine ⟨0, t, ?_, ?_, ?_, ?_, ?_⟩
  · intro p i j
    rfl
  · intro p i j
    simp only [t, Matrix.single_apply, and_comm]
  · intro p h
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) h
    simp [t] at hentry
  · unfold forceResultant
    rw [htraction]
  · unfold momentResultant moment
    rw [htraction]
