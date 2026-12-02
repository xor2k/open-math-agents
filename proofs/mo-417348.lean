import OMAStatements.S_mo_417348
import Mathlib

namespace H417348
open MeasureTheory OMA.S_mo_417348

noncomputable def h (s : Space) : ℝ := (1 + ‖s‖) ^ (-(4:ℝ)) * Real.exp (-‖s‖)

lemma h_pos (s : Space) : 0 < h s := by
  unfold h; positivity

lemma integ (c : ℝ) (hc : |c| ≤ 1) : Integrable (fun s : Space => h s * Real.exp (c * s 0)) := by
  have hi : Integrable (fun s : Space => (1 + ‖s‖) ^ (-(4:ℝ))) :=
    integrable_one_add_norm (by simp; norm_num)
  refine hi.mono' ?_ ?_
  · unfold h; fun_prop
  · refine Filter.Eventually.of_forall (fun s => ?_)
    have h0 : ‖s 0‖ ≤ ‖s‖ := norm_le_pi_norm s 0
    have h1 : c * s 0 ≤ ‖s‖ := by
      have := abs_mul c (s 0)
      have : |c * s 0| ≤ ‖s‖ := by
        rw [abs_mul]; rw [Real.norm_eq_abs] at h0
        nlinarith [abs_nonneg c, abs_nonneg (s 0)]
      linarith [le_abs_self (c * s 0)]
    unfold h
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [mul_assoc, ← Real.exp_add]
    have : Real.exp (-‖s‖ + c * s 0) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hp : 0 < (1 + ‖s‖) ^ (-(4:ℝ)) := by positivity
    nlinarith

lemma dir_eq (c : ℝ) (y : Space) :
    direction (fun _ => Pi.single 0 1) (fun y => Real.exp (c * y 0)) y = c * Real.exp (c * y 0) := by
  unfold direction
  have : HasDerivAt (fun s : ℝ => Real.exp (c * (y + s • (Pi.single 0 1 : Space)) 0)) (Real.exp (c * y 0) * c) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => c * (y 0 + s)) c 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).const_add (y 0)).const_mul c
    have := h2.exp
    simp only [add_zero] at this
    convert this using 2
    simp
  rw [this.deriv]; ring

end H417348

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417348.main) := by
  open MeasureTheory OMA.S_mo_417348 H417348 in
  intro H
  obtain ⟨F, hF⟩ := H (fun x t => h (x - t)) (fun _ => Pi.single 0 1) (fun x t => h_pos _)
  have key : ∀ c : ℝ, |c| ≤ 1 → (∀ x, transform (fun x t => h (x - t)) (fun y => Real.exp (c * y 0)) x
      = ∫ s, h s * Real.exp (c * s 0)) ∧
      (F (transform (fun x t => h (x - t)) (fun y => Real.exp (c * y 0))) = fun x =>
        c * ∫ s, h s * Real.exp (c * s 0)) := by
    intro c hc
    have ht : ∀ x, transform (fun x t => h (x - t)) (fun y => Real.exp (c * y 0)) x
        = ∫ s, h s * Real.exp (c * s 0) := by
      intro x
      exact integral_sub_left_eq_self (fun s => h s * Real.exp (c * s 0)) volume x
    refine ⟨ht, ?_⟩
    have hd : direction (fun _ => Pi.single 0 1) (fun y => Real.exp (c * y 0)) =
        fun y => c * Real.exp (c * y 0) := funext (dir_eq c)
    rw [hF _ (by fun_prop) (fun x => Real.exp_pos _) (fun x => (integ c hc).comp_sub_left x)
      (fun x => by rw [hd]; simpa [mul_left_comm] using ((integ c hc).const_mul c).comp_sub_left x)]
    funext x
    rw [hd]
    unfold transform
    rw [← integral_const_mul]
    simpa [mul_left_comm] using integral_sub_left_eq_self (fun s => c * (h s * Real.exp (c * s 0))) volume x
  obtain ⟨a1, b1⟩ := key 1 (by norm_num)
  obtain ⟨a2, b2⟩ := key (-1) (by norm_num)
  have hI : ∫ s, h s * Real.exp ((-1) * s 0) = ∫ s, h s * Real.exp (1 * s 0) := by
    rw [← integral_neg_eq_self]
    congr 1; funext s; unfold h; simp
  have heq : transform (fun x t => h (x - t)) (fun y => Real.exp (1 * y 0)) =
      transform (fun x t => h (x - t)) (fun y => Real.exp ((-1) * y 0)) := by
    funext x; rw [a1, a2, hI]
  have := congrFun b1 0
  rw [heq, b2] at this
  rw [hI] at this
  have pos : 0 < ∫ s, h s * Real.exp (1 * s 0) := by
    rw [integral_pos_iff_support_of_nonneg (fun s => (mul_pos (h_pos s) (Real.exp_pos _)).le)
      (integ 1 (by norm_num))]
    have : Function.support (fun s : Space => h s * Real.exp (1 * s 0)) = Set.univ := by
      ext s; simp [(h_pos s).ne']
    rw [this]; simp
  linarith
