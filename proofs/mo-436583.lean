import OMAStatements.S_mo_436583

open OMA.S_mo_436583

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_436583.main := by
  intro p _ G _ _ h
  obtain ⟨S, F, hF⟩ := h
  let X : Rep p G := ⟨1⟩
  let u : SL₂ p := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let a : X ⟶ X := ⟨1, fun g => by simp [X]⟩
  let b : X ⟶ X := ⟨u, fun g => by simp [X]⟩
  have hab : a = b := F.map_injective (Subsingleton.elim _ _)
  have h1 := congrArg (fun f : X ⟶ X => ((f.val : Matrix (Fin 2) (Fin 2) ℚ_[p]) 0 1)) hab
  simp [a, b, u] at h1
