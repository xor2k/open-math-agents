import OMAStatements.S_mo_393722
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_393722.main := by
  intro X Y _ _ m v d w
  have key : (∑ x, v x * w x) = ∑ y, (d y)^2 := by
    simp only [w, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h : (d y)^2 = (∑ x, m x y * v x) * d y := by
      rw [pow_two]
    rw [h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by ring
  refine ⟨key, fun h y => ?_, fun h x => ?_⟩
  · have h0 : ∑ y, (d y)^2 = 0 := by
      rw [← key]
      exact Finset.sum_eq_zero fun x _ => by rw [h x, mul_zero]
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => sq_nonneg (d y))).1 h0 y (Finset.mem_univ y)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 h1
  · exact Finset.sum_eq_zero fun y _ => by rw [h y, mul_zero]
