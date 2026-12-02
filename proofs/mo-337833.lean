import OMAStatements.S_mo_337833
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337833.main := by
  intro K U V W _ _ _ _ _ _ _ Z₁ Z₂ i f g _ hspan _ y
  have hy : y ∈ Submodule.span K (Set.range (Z₂.mkQ ∘ f ∘ i)) := by
    rw [hspan]
    trivial
  have hrange : Set.range (Z₂.mkQ ∘ f ∘ i) = ((Z₂.mkQ.comp (f.comp i)).range : Set (W ⧸ Z₂)) := rfl
  rw [hrange, Submodule.span_eq] at hy
  rcases hy with ⟨u, hu⟩
  exact ⟨i u, hu⟩
