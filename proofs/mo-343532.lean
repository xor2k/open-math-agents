import OMAStatements.S_mo_343532
import Mathlib

namespace MO343532H
open OMA.S_mo_343532 MeasureTheory Set Filter
theorem l1 (a x : ℝ) : ∫ y in Set.Iic x, p a x y = 1 := by
  have h1 : ∫ y in Set.Iic x, p a x y = ∫ y in Set.Iic x, Real.exp (a - y - Real.exp (a - y) + Real.exp (a - x)) := by
    refine setIntegral_congr_fun measurableSet_Iic (fun y hy => ?_)
    simp [p, (show y ≤ x from hy)]
  have hc := integral_comp_neg_Ioi (-x) (fun y => Real.exp (a - y - Real.exp (a - y) + Real.exp (a - x)))
  rw [neg_neg] at hc
  rw [h1, ← hc]
  have := integral_Ioi_of_hasDerivAt_of_nonneg' (a := -x) (l := 0)
    (g := fun y => -Real.exp (Real.exp (a - x) - Real.exp (a + y)))
    (g' := fun y => Real.exp (a - -y - Real.exp (a - -y) + Real.exp (a - x))) ?_ ?_ ?_
  · rw [this]; simp [← sub_eq_add_neg]
  · intro y _
    have h0 : HasDerivAt (fun y : ℝ => a + y) 1 y := by simpa using (hasDerivAt_id y).const_add a
    refine ((h0.exp.const_sub (Real.exp (a - x))).exp).fun_neg.congr_deriv ?_
    simp only [mul_one, mul_neg, neg_neg, sub_neg_eq_add]
    rw [← Real.exp_add]; ring_nf
  · intro y _; positivity
  · have h : Tendsto (fun y : ℝ => Real.exp (a + y)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
    have := (Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ (Real.exp (a - x)) (tendsto_neg_atTop_atBot.comp h)))
    simpa [sub_eq_add_neg] using this.neg
theorem l2 (α₁ α₂ a b : ℝ) (h : α₁ - α₂ = 1) (y : ℝ) : ∫ x in Set.Ioi y, f12 α₁ α₂ a b x * p a x y = f21 α₁ α₂ a b y := by
  set c := α₂ * (a - b) + a - y - Real.exp (a - y)
  have h1 : ∫ x in Set.Ioi y, f12 α₁ α₂ a b x * p a x y = ∫ x in Set.Ioi y, Real.exp c * (Real.exp (x - b) * Real.exp (- Real.exp (x - b))) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx' : y ≤ x := le_of_lt hx
    simp only [f12, p, if_pos hx', c, ← Real.exp_add]
    congr 1
    have : α₁ = α₂ + 1 := by linarith
    subst this; ring
  rw [h1]
  have := integral_Ioi_of_hasDerivAt_of_nonneg' (a := y) (l := 0)
    (g := fun x => - (Real.exp c * Real.exp (- Real.exp (x - b))))
    (g' := fun x => Real.exp c * (Real.exp (x - b) * Real.exp (- Real.exp (x - b)))) ?_ ?_ ?_
  · rw [this, f21]; simp only [c, ← Real.exp_add, zero_sub, neg_neg]
    congr 1
    have : α₁ = α₂ + 1 := by linarith
    subst this; ring
  · intro x _
    have h0 : HasDerivAt (fun x : ℝ => x - b) 1 x := by simpa using (hasDerivAt_id x).sub_const b
    refine (((h0.exp.fun_neg).exp.const_mul (Real.exp c)).fun_neg).congr_deriv ?_
    simp only [mul_one, mul_neg, neg_neg]; ring
  · intro x _; positivity
  · have h : Tendsto (fun x : ℝ => Real.exp (x - b)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    have h2 := ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)).const_mul (Real.exp c)).neg
    simp only [mul_zero, neg_zero] at h2
    exact h2
end MO343532H

open OMA.S_mo_343532 in
theorem OMA.solution : type_of% @OMA.S_mo_343532.main := by
  intro α₁ α₂ a b _ _ h
  refine ⟨fun x y => ?_, fun x => MO343532H.l1 a x, fun y => MO343532H.l2 α₁ α₂ a b h y⟩
  unfold p; split_ifs <;> positivity
