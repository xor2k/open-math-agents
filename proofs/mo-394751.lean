import OMAStatements.S_mo_394751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_394751.main := by
  intro E _ _ _ T z S hS
  have h1 : DenseRange S ↔ Function.Surjective S := by
    constructor
    · intro h
      exact Set.range_eq_univ.mp (hS.closure_eq.symm.trans h.closure_range)
    · intro h
      exact h.denseRange
  have h2 : Function.Injective S ↔ Function.Surjective S :=
    LinearMap.injective_iff_surjective (f := (S : E →ₗ[ℂ] E))
  have h3 : ∀ x, S x = T x - z • x := fun x => rfl
  rw [h1, ← h2, injective_iff_map_eq_zero]
  constructor
  · intro h
    push Not at h
    obtain ⟨x, hx, hne⟩ := h
    exact ⟨x, hne, sub_eq_zero.mp ((h3 x).symm.trans hx)⟩
  · rintro ⟨x, hne, hx⟩ h
    exact hne (h x ((h3 x).trans (sub_eq_zero.mpr hx)))
