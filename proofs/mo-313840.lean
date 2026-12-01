import OMAStatements.S_mo_313840

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313840.main) := by
  intro solvable
  obtain ⟨T, hT, u, P, V, pde, initial, boundary, _⟩ :=
    solvable (fun _ => 1) contDiff_const 1 1 0 zero_lt_one zero_lt_one
  have hx : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have ht : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT.le⟩
  have hu : Set.EqOn (u 1) (fun _ => 0) (Set.Icc (0 : ℝ) T) :=
    fun t ht' => (boundary t ht').2.2.1
  have hP : Set.EqOn (fun x => P x 0) (fun _ => 0) (Set.Icc (0 : ℝ) 1) :=
    fun x hx' => (initial x hx').2
  have hut : derivWithin (u 1) (Set.Icc (0 : ℝ) T) 0 = 0 := by
    rw [derivWithin_congr hu (hu ht)]
    simp
  have hPx : derivWithin (fun x => P x 0) (Set.Icc (0 : ℝ) 1) 1 = 0 := by
    rw [derivWithin_congr hP (hP hx)]
    simp
  have corner := (pde 1 hx 0 ht).2.2.2.2.1
  change derivWithin (u 1) (Set.Icc (0 : ℝ) T) 0 +
    derivWithin (fun x => P x 0) (Set.Icc (0 : ℝ) 1) 1 = 1 * 1 at corner
  simp [hut, hPx] at corner
