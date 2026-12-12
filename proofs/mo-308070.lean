import OMAStatements.S_mo_308070

open OMA.S_mo_308070 MeasureTheory TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_308070.main := by
  letI : TopologicalSpace FullMeasureSet := fullMeasureTopology
  constructor
  · constructor
    intro x y h
    apply Subtype.ext
    apply Set.ext
    intro r
    have ho : IsOpen {z : FullMeasureSet | r ∈ z.1} :=
      isOpen_generateFrom_of_mem (g := Set.range fun t : ℝ =>
        {z : FullMeasureSet | t ∈ z.1}) ⟨r, rfl⟩
    exact h.mem_open_iff ho
  · intro h
    let y : FullMeasureSet := ⟨Set.univ, by simp⟩
    let x : FullMeasureSet := ⟨({0} : Set ℝ)ᶜ, by simp⟩
    have hxy : x ≠ y := by
      intro he
      have hz : (0 : ℝ) ∈ x.1 := he.symm ▸ (show (0 : ℝ) ∈ y.1 from Set.mem_univ _)
      simp [x] at hz
    have hall (U : Set FullMeasureSet) (ho : IsOpen U) : x ∈ U → y ∈ U := by
      change GenerateOpen (Set.range fun r : ℝ => {z : FullMeasureSet | r ∈ z.1}) U at ho
      induction ho with
      | basic s hs =>
        obtain ⟨r, rfl⟩ := hs
        exact fun _ => Set.mem_univ r
      | univ => exact fun _ => Set.mem_univ _
      | inter s t _ _ ihs iht => exact fun hx => ⟨ihs hx.1, iht hx.2⟩
      | sUnion S _ ih =>
        intro hx
        obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
        exact Set.mem_sUnion.mpr ⟨s, hs, ih s hs hxs⟩
    exact (hall {y}ᶜ isClosed_singleton.isOpen_compl hxy) rfl
