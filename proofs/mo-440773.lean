import OMAStatements.S_mo_440773
import Mathlib

open OMA.S_mo_440773

theorem OMA.solution : type_of% @OMA.S_mo_440773.main := by
  intro X _ _ f hf
  have ⟨c, hc_spec⟩ : ∃ c : Set.range f → X, ∀ r, f (c r) = r.1 :=
    ⟨fun r => Classical.choose (Set.mem_range.mp r.2),
     fun r => Classical.choose_spec (Set.mem_range.mp r.2)⟩
  let g : Set.range f → ConnectedComponents X := fun r => (c r : ConnectedComponents X)
  have hg : Function.Injective g := by
    intro r₁ r₂ h
    have hcc : connectedComponent (c r₁) = connectedComponent (c r₂) := by
      simpa [g] using h
    apply Subtype.ext
    rw [← hc_spec r₁, ← hc_spec r₂]
    apply hf
    rw [← hcc]
    simp only [mem_connectedComponent]
  have : Finite (Set.range f) := Finite.of_injective g hg
  exact Set.toFinite (Set.range f)
