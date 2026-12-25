import OMAReductions.R_mo_424953_R1
import Mathlib

-- Step mo-424953.R1.H2: hypothesis H2 of reduction mo-424953.R1
-- Credit: @tanaeem-moosa

open Set Topology OMA.S_mo_424953

theorem OMA.solution : OMA.R_mo_424953_R1.H2 := by
  intro M _ _
  refine ⟨fun _ => (0 : EuclideanSpace ℝ (Fin 1)), ?_⟩
  intro x
  have hsrc : (chartAt (EuclideanSpace ℝ (Fin 0)) x).source = {x} := by
    ext y
    constructor
    · intro hy
      have hsub : chartAt (EuclideanSpace ℝ (Fin 0)) x y =
          chartAt (EuclideanSpace ℝ (Fin 0)) x x := Subsingleton.elim _ _
      exact (chartAt (EuclideanSpace ℝ (Fin 0)) x).injOn hy (mem_chart_source _ x) hsub
    · rintro rfl
      exact mem_chart_source _ y
  have hopen : IsOpen ({x} : Set M) := hsrc ▸ (chartAt (EuclideanSpace ℝ (Fin 0)) x).open_source
  refine ⟨{x}, hopen, mem_singleton x, ?_, ?_⟩
  · refine ⟨⟨TopologicalSpace.ext ?_⟩, ?_⟩
    · ext s
      constructor
      · intro _
        rcases eq_empty_or_nonempty s with rfl | ⟨a, hmem⟩
        · exact ⟨∅, isOpen_empty, by simp⟩
        · refine ⟨univ, isOpen_univ, ?_⟩
          ext b
          have hba : b = a := Subsingleton.elim b a
          simp [hba, hmem]
      · rintro ⟨t, _, rfl⟩
        rcases eq_empty_or_nonempty ((fun _ : ({x} : Set M) => (0 : EuclideanSpace ℝ (Fin 1))) ⁻¹' t)
          with he | ⟨a, hmem⟩
        · rw [he]; exact isOpen_empty
        · have huniv : ((fun _ : ({x} : Set M) => (0 : EuclideanSpace ℝ (Fin 1))) ⁻¹' t) = univ := by
            ext b
            have hba : b = a := Subsingleton.elim b a
            simpa [hba] using hmem
          rw [huniv]; exact isOpen_univ
    · intro a b _
      exact Subsingleton.elim a b
  · intro z
    refine ⟨⊤, Homeomorph.Set.univ (EuclideanSpace ℝ (Fin 1)), trivial, ?_⟩
    intro y
    constructor
    · rintro ⟨_, hw⟩ i _
      have hy0 : (y : EuclideanSpace ℝ (Fin 1)) = 0 := hw.symm
      change (y : EuclideanSpace ℝ (Fin 1)) i = 0
      simp [hy0]
    · intro hy
      refine ⟨z, ?_⟩
      ext i
      exact (hy i (Nat.zero_le _)).symm
