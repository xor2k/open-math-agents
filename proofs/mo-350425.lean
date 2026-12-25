import OMAStatements.S_mo_350425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_350425.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G K V₁ V₂ _ _ _ _ _ _ _ _ ρ₁ ρ₂ e hinter g
    have hconj : ρ₂ g = e.toLinearMap.comp ((ρ₁ g).comp e.symm.toLinearMap) := by
      ext w
      change ρ₂ g w = e (ρ₁ g (e.symm w))
      rw [hinter g (e.symm w), e.apply_symm_apply]
    constructor
    · rw [hconj]
      exact (LinearMap.trace_conj' (ρ₁ g) e).symm
    · rw [hconj]
      exact (LinearMap.det_conj (ρ₁ g) e).symm
  · intro K V₁ V₂ _ _ _ _ _ _ _ f g
    exact LinearMap.trace_tensorProduct' f g
  · intro G H ι _ _ P _ r ψ₁ ψ₂
    have hiff : (∀ i : ι, (r i).comp ψ₁ = (r i).comp ψ₂) ↔
        (∀ g : G, ψ₁ g * (ψ₂ g)⁻¹ ∈ ⋂ i : ι, ((r i).ker : Set H)) := by
      constructor
      · intro h g
        rw [Set.mem_iInter]
        intro i
        change r i (ψ₁ g * (ψ₂ g)⁻¹) = 1
        rw [map_mul, map_inv]
        have hi : r i (ψ₁ g) = r i (ψ₂ g) := congrArg (fun φ : G →* P i ↦ φ g) (h i)
        rw [hi, mul_inv_cancel]
      · intro h i
        ext g
        have hmem := Set.mem_iInter.mp (h g) i
        change r i (ψ₁ g * (ψ₂ g)⁻¹) = 1 at hmem
        rw [map_mul, map_inv] at hmem
        exact eq_of_mul_inv_eq_one hmem
    refine ⟨hiff, fun htriv hcomp ↦ ?_⟩
    ext g
    have hmem : ψ₁ g * (ψ₂ g)⁻¹ ∈ ({1} : Set H) := by
      rw [← htriv]
      exact hiff.mp hcomp g
    exact eq_of_mul_inv_eq_one (Set.mem_singleton_iff.mp hmem)
