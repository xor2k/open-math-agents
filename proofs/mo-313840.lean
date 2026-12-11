import OMAStatements.S_mo_313840

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313840.main) := by
  intro h
  have h0 := h (fun _ => 1) contDiff_const 1 1 0 one_pos one_pos
  obtain ⟨T, hT, u, P, V, hh⟩ := h0
  simp only at hh
  obtain ⟨h1, h2, h3, -⟩ := hh
  have hT0 : (0:ℝ) ∈ Set.Icc (0:ℝ) T := ⟨le_refl _, hT.le⟩
  have hX1 : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one, le_refl _⟩
  obtain ⟨-, -, -, -, he, -⟩ := h1 1 hX1 0 hT0
  have e1 : derivWithin (u 1) (Set.Icc 0 T) 0 = 0 := by
    rw [derivWithin_congr (f := fun _ => (0:ℝ)) (fun t ht => (h3 t ht).2.2.1) (h3 0 hT0).2.2.1]
    simp
  have e2 : derivWithin (fun y => P y 0) (Set.Icc 0 1) 1 = 0 := by
    rw [derivWithin_congr (f := fun _ => (0:ℝ)) (fun x hx => (h2 x hx).2) (h2 1 hX1).2]
    simp
  rw [e1, e2] at he
  norm_num at he
