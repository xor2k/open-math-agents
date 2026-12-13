import OMAStatements.S_mo_476071

namespace Rotation

private noncomputable abbrev H := lp (fun _ : ℤ => ℂ) 2

private theorem hp : 0 < (2 : ENNReal).toReal := by simp

private noncomputable def act (e : ℤ ≃ ℤ) (w : ℤ → ℂ)
    (hw : ∀ i, ‖w i‖ = 1) (x : H) : H :=
  ⟨fun i => w i * x (e i), by
    apply memℓp_gen
    simp only [norm_mul, hw, one_mul]
    exact e.summable_iff.mpr ((memℓp_gen_iff hp).mp (lp.memℓp x))⟩

private noncomputable def unitary (e : ℤ ≃ ℤ) (w : ℤ → ℂ)
    (hw : ∀ i, ‖w i‖ = 1) : H ≃ₗᵢ[ℂ] H where
  toFun := act e w hw
  invFun := act e.symm (fun i => (w (e.symm i))⁻¹) (by intro i; simp [hw])
  left_inv x := by
    apply lp.ext
    funext i
    change (w (e.symm i))⁻¹ * (w (e.symm i) * x (e (e.symm i))) = x i
    rw [inv_mul_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero)),
      e.apply_symm_apply]
  right_inv x := by
    apply lp.ext
    funext i
    change w i * ((w (e.symm (e i)))⁻¹ * x (e.symm (e i))) = x i
    rw [e.symm_apply_apply, mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hw]; exact one_ne_zero))]
  map_add' x y := by
    apply lp.ext
    funext i
    exact mul_add (w i) (x (e i)) (y (e i))
  map_smul' c x := by
    apply lp.ext
    funext i
    exact mul_left_comm (w i) c (x (e i))
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp]
    congr 1
    change (∑' i, ‖w i * x (e i)‖ ^ (2 : ENNReal).toReal) = _
    simp only [norm_mul, hw, one_mul]
    exact e.tsum_eq (fun i => ‖x i‖ ^ (2 : ENNReal).toReal)

end Rotation

open Rotation in
theorem OMA.solution : type_of% @OMA.S_mo_476071.main := by
  intro θ
  let z := Complex.exp (2 * Real.pi * Complex.I * θ)
  have hz : ‖z‖ = 1 := by simp [z, Complex.norm_exp]
  have hn : z ≠ 0 := Complex.exp_ne_zero _
  refine ⟨unitary (Equiv.addRight 1) (fun _ => 1) (by simp),
    unitary (Equiv.refl _) (fun i => z ^ i) (by intro i; simp [norm_zpow, hz]), ?_⟩
  intro x
  apply lp.ext
  funext i
  change 1 * (z ^ (i + 1) * x (i + 1)) = z * (z ^ i * (1 * x (i + 1)))
  rw [zpow_add₀ hn, zpow_one, one_mul, one_mul, mul_comm _ z, mul_assoc]
