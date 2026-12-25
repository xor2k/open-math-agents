import OMAStatements.S_mo_412254
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412254.main := by
  intro A C₀ C₀' H H' _ _ _ _ _ ρ ρ' cl cl' e hρ hρ' hcl hcl' hcomm
  have hker : RingHom.ker ρ = RingHom.ker ρ' := by
    ext a; change ρ a = 0 ↔ ρ' a = 0
    constructor
    · intro ha
      apply hcl'
      rw [← hcomm a, ha, map_zero, map_zero, map_zero]
    · intro ha
      apply hcl
      apply e.injective
      rw [hcomm a, ha, map_zero, map_zero, map_zero]
  let e1 : (A ⧸ RingHom.ker ρ) ≃+* C₀ := RingHom.quotientKerEquivOfSurjective hρ
  let e2 : (A ⧸ RingHom.ker ρ') ≃+* C₀' := RingHom.quotientKerEquivOfSurjective hρ'
  let φ : C₀ ≃+* C₀' := e1.symm.trans ((Ideal.quotEquivOfEq hker).trans e2)
  have hφρ : ∀ a : A, φ (ρ a) = ρ' a := fun a ↦ by
    have h1 : e1 (Ideal.Quotient.mk (RingHom.ker ρ) a) = ρ a := rfl
    have h2 : e1.symm (ρ a) = Ideal.Quotient.mk (RingHom.ker ρ) a :=
      e1.symm_apply_eq.mpr h1.symm
    change e2 (Ideal.quotEquivOfEq hker (e1.symm (ρ a))) = ρ' a
    rw [h2]; rfl
  have hφcl : ∀ x : C₀, cl' (φ x) = e (cl x) := fun x ↦ by
    obtain ⟨a, rfl⟩ := hρ x
    rw [hφρ a, hcomm a]
  refine ⟨hker, φ, ⟨hφρ, hφcl⟩, fun ψ ⟨hψρ, _⟩ ↦ ?_⟩
  ext x
  obtain ⟨a, rfl⟩ := hρ x
  rw [hψρ a, hφρ a]
