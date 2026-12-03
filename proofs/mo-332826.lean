import OMAStatements.S_mo_332826

open OMA.S_mo_332826

theorem OMA.solution : type_of% @OMA.S_mo_332826.main := by
  intro f
  refine ⟨fun _ => f 0 + 1, ?_, ?_⟩
  · intro h
    have h₀ : f 0 + 1 = f 0 :=
      congrFun h (0 : EuclideanSpace ℝ (Fin 3))
    linarith
  · have hg : gradient (fun _ : EuclideanSpace ℝ (Fin 3) => f 0 + 1) = 0 := by
      funext x
      exact gradient_fun_const x (f 0 + 1)
    intro x
    rw [hg]
    simp [VectorField.lieBracket_zero_right]
