import OMAStatements.S_mo_469345
import Mathlib.Algebra.Group.Basic

theorem OMA.solution : type_of% @OMA.S_mo_469345.main := by
  intro G _ H
  let φ : G × G ≃* G × G :=
    { toFun := fun p => (p.1, p.1⁻¹ * p.2)
      invFun := fun p => (p.1, p.1 * p.2)
      left_inv := fun p => Prod.ext rfl (mul_inv_cancel_left p.1 p.2)
      right_inv := fun p => Prod.ext rfl (inv_mul_cancel_left p.1 p.2)
      map_mul' := by
        intro p q
        refine Prod.ext rfl ?_
        change (p.1 * q.1)⁻¹ * (p.2 * q.2) = (p.1⁻¹ * p.2) * (q.1⁻¹ * q.2)
        rw [mul_inv_rev, mul_comm q.1⁻¹ p.1⁻¹, mul_mul_mul_comm] }
  refine ⟨φ, fun _ _ => rfl, ?_⟩
  intro h g g'
  refine Prod.ext rfl ?_
  change ((h : G) * g)⁻¹ * ((h : G) * g') = g⁻¹ * g'
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
