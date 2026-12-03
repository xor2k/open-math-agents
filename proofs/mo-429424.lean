import OMAStatements.S_mo_429424
import Mathlib

open OMA.S_mo_429424

theorem OMA.solution : type_of% @OMA.S_mo_429424.main := by
  refine ⟨
    { toFun := fun p => ⟨(p.val.1, p.val.1 * p.val.2 + 1), ?_⟩
      invFun := fun q => ⟨(q.val.1, (q.val.2 - 1) / q.val.1), ?_⟩
      left_inv := ?_
      right_inv := ?_ },
    ?_⟩
  · rcases p with ⟨⟨x, y⟩, hx, hy, hxy⟩
    change x ≠ 0 at hx
    change y ≠ 0 at hy
    change x * y + 1 ≠ 0 at hxy
    change x ≠ 0 ∧ x * y + 1 ≠ 0 ∧ x * y + 1 ≠ 1
    refine ⟨hx, hxy, ?_⟩
    intro h
    apply hy
    have h1 : y * (x * x⁻¹) = y := by
      rw [mul_inv_cancel₀ hx]
      ring
    calc y = y * (x * x⁻¹) := h1.symm
      _ = ((x * y + 1) - 1) * x⁻¹ := by ring
      _ = (1 - 1) * x⁻¹ := by rw [h]
      _ = 0 := by ring
  · rcases q with ⟨⟨u, v⟩, hu, hv, hv1⟩
    change u ≠ 0 at hu
    change v ≠ 0 at hv
    change v ≠ 1 at hv1
    change u ≠ 0 ∧ (v - 1) / u ≠ 0 ∧ u * ((v - 1) / u) + 1 ≠ 0
    have hcancel : u * ((v - 1) / u) + 1 = v :=
      calc u * ((v - 1) / u) + 1
          = (v - 1) * (u * u⁻¹) + 1 := by rw [div_eq_mul_inv]; ring
        _ = (v - 1) * 1 + 1 := by rw [mul_inv_cancel₀ hu]
        _ = v := by ring
    refine ⟨hu, ?_, ?_⟩
    · intro h0
      apply hv1
      calc v = u * ((v - 1) / u) + 1 := hcancel.symm
        _ = u * 0 + 1 := by rw [h0]
        _ = 1 := by ring
    · rw [hcancel]
      exact hv
  · rintro ⟨⟨x, y⟩, hx, hy, hxy⟩
    change x ≠ 0 at hx
    apply Subtype.ext
    change (x, (x * y + 1 - 1) / x) = (x, y)
    have h1 : (x * y + 1 - 1) / x = y :=
      calc (x * y + 1 - 1) / x
          = y * (x * x⁻¹) := by rw [div_eq_mul_inv]; ring
        _ = y * 1 := by rw [mul_inv_cancel₀ hx]
        _ = y := by ring
    rw [h1]
  · rintro ⟨⟨u, v⟩, hu, hv, hv1⟩
    change u ≠ 0 at hu
    apply Subtype.ext
    change (u, u * ((v - 1) / u) + 1) = (u, v)
    have h1 : u * ((v - 1) / u) + 1 = v :=
      calc u * ((v - 1) / u) + 1
          = (v - 1) * (u * u⁻¹) + 1 := by rw [div_eq_mul_inv]; ring
        _ = (v - 1) * 1 + 1 := by rw [mul_inv_cancel₀ hu]
        _ = v := by ring
    rw [h1]
  · intro p
    rfl
