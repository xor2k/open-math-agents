import OMAStatements.S_mo_127232
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

open OMA.S_mo_127232

theorem OMA.solution : type_of% @OMA.S_mo_127232.main := by
  intro n
  have comm (a b : Heis n) :
      a * b * a⁻¹ * b⁻¹ =
        ⟨0, 0, ∑ i, (a.x i * b.y i - a.y i * b.x i)⟩ := by
    rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, mul_assoc]
    change Heis.mk (a.x + b.x) (a.y + b.y) (a.z + b.z + ∑ i, a.x i * b.y i) =
      Heis.mk (0 + (b.x + a.x)) (0 + (b.y + a.y))
        ((∑ i, (a.x i * b.y i - a.y i * b.x i)) +
          (b.z + a.z + ∑ i, b.x i * a.y i) +
          ∑ i, (0 : Fin n → ℝ) i * (b.y + a.y) i)
    congr 1
    · rw [zero_add, add_comm]
    · rw [zero_add, add_comm]
    · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, Finset.sum_sub_distrib]
      simp_rw [show ∀ i, b.x i * a.y i = a.y i * b.x i from fun i => mul_comm _ _]
      ring
  have center (a : Heis n) : (∀ b : Heis n, a * b = b * a) ↔ a.x = 0 ∧ a.y = 0 := by
    constructor
    · intro h
      have hz (b : Heis n) : (∑ i, a.x i * b.y i) = ∑ i, b.x i * a.y i := by
        have e := congrArg Heis.z (h b)
        change a.z + b.z + (∑ i, a.x i * b.y i) =
          b.z + a.z + (∑ i, b.x i * a.y i) at e
        rw [add_comm b.z a.z] at e
        exact add_left_cancel e
      constructor
      · funext i
        simpa [mul_ite] using hz ⟨0, fun j => if j = i then 1 else 0, 0⟩
      · funext i
        simpa [ite_mul] using (hz ⟨fun j => if j = i then 1 else 0, 0, 0⟩).symm
    · rintro ⟨hx, hy⟩ b
      change Heis.mk (a.x + b.x) (a.y + b.y) (a.z + b.z + ∑ i, a.x i * b.y i) =
        Heis.mk (b.x + a.x) (b.y + a.y) (b.z + a.z + ∑ i, b.x i * a.y i)
      simp [hx, hy, add_comm]
  refine ⟨comm, center, ?_⟩
  intro a b c
  rw [comm]
  exact (center _).2 ⟨rfl, rfl⟩ c
