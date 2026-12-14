import OMAStatements.S_mo_245071
import Mathlib

open OMA.S_mo_245071

theorem OMA.solution : type_of% @OMA.S_mo_245071.main := by
  intro K _ _ _
  letI : Fact (∀ r : K, r ^ 2 ≠ -1 + 0 * r) :=
    ⟨fun r => by nlinarith [sq_nonneg r]⟩
  let e : PairExt K ≃ QuadraticAlgebra K (-1) 0 :=
    { toFun := fun z => ⟨z.re, z.im⟩
      invFun := fun z => ⟨z.re, z.im⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Field (PairExt K) := e.field
  have hm (z w : PairExt K) :
      z * w = ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩ := by
    change PairExt.mk (z.re * w.re + (-1) * z.im * w.im)
      (z.re * w.im + z.im * w.re + 0 * z.im * w.im) = _
    simp [sub_eq_add_neg]
  refine ⟨inferInstance, fun z w => ⟨rfl, hm z w⟩, ?_, ?_⟩
  · rw [hm]
    change PairExt.mk (0 * 0 - 1 * 1 : K) (0 * 1 + 1 * 0) = ⟨-1, -0⟩
    simp
  intro hs z
  obtain ⟨a, b⟩ := z
  obtain ⟨r, hr⟩ := hs (a ^ 2 + b ^ 2) (by positivity)
  have ha : -|r| ≤ a ∧ a ≤ |r| :=
    abs_le.mp (sq_le_sq.mp (by nlinarith [sq_nonneg b] : a ^ 2 ≤ r ^ 2))
  obtain ⟨x, hx⟩ := hs ((|r| + a) / 2) (by linarith [ha.1])
  obtain ⟨y, hy⟩ := hs ((|r| - a) / 2) (by linarith [ha.2])
  have h₁ : x * x - y * y = a := by linarith
  have h₂ : (x * y + y * x) * (x * y + y * x) = b * b := by
    calc
      _ = 4 * (x * x) * (y * y) := by ring
      _ = |r| ^ 2 - a ^ 2 := by rw [hx, hy]; ring
      _ = b * b := by rw [sq_abs]; nlinarith
  rcases mul_self_eq_mul_self_iff.mp h₂ with h | h
  · exact ⟨⟨x, y⟩, by rw [hm]; exact congrArg₂ PairExt.mk h₁ h⟩
  · refine ⟨⟨x, -y⟩, ?_⟩
    rw [hm]
    exact congrArg₂ PairExt.mk (by simpa using h₁ : x * x - -y * -y = a)
      (by linear_combination -h : x * -y + -y * x = b)
