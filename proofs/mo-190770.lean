import OMAStatements.S_mo_190770
import Mathlib

namespace OMA.S_mo_190770.Aux

theorem comm_sign (g h : Equiv.Perm (Fin 3)) :
    Equiv.Perm.sign (g * h * g⁻¹ * h⁻¹) = 1 := by
  have key : ∀ a b : ℤˣ, a * b * a⁻¹ * b⁻¹ = 1 := by decide
  simpa using key (Equiv.Perm.sign g) (Equiv.Perm.sign h)

theorem even_sq (c : Equiv.Perm (Fin 3)) : Equiv.Perm.sign c = 1 → c ^ 2 = 1 → c = 1 := by
  revert c
  decide

theorem even_comm (c : Equiv.Perm (Fin 3)) (h : Equiv.Perm.sign c = 1) :
    ∃ g h : Equiv.Perm (Fin 3), c = g * h * g⁻¹ * h⁻¹ := by
  revert c
  decide

end OMA.S_mo_190770.Aux

theorem OMA.solution : type_of% @OMA.S_mo_190770.main := by
  refine ⟨?_, ?_⟩
  · intro g h h2
    have h1 : (g * h * g⁻¹ * h⁻¹) ^ 2 = 1 := by
      rw [← h2]; exact pow_orderOf_eq_one _
    have h3 := OMA.S_mo_190770.Aux.even_sq _ (OMA.S_mo_190770.Aux.comm_sign g h) h1
    rw [h3] at h2
    simp at h2
  · intro σ
    constructor
    · rintro ⟨g, h, rfl⟩
      exact OMA.S_mo_190770.Aux.comm_sign g h
    · exact OMA.S_mo_190770.Aux.even_comm σ
