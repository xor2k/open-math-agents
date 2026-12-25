import OMAStatements.S_mo_132941
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_132941.main := by
  refine ⟨fun b1 b2 h10 h01 pg c1sq hsym hb1 hnoet h0 ↦ ?_, fun G _ hcomm A _ φ ↦ ?_⟩
  · omega
  · ext g
    have hg : g ∈ commutator G := by rw [hcomm]; trivial
    have hker : commutator G ≤ φ.ker := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      change φ (a * b * a⁻¹ * b⁻¹) = 1
      simp only [map_mul, map_inv]
      rw [mul_comm (φ a) (φ b), mul_assoc (φ b), mul_inv_cancel, mul_one, mul_inv_cancel]
    exact hker hg
