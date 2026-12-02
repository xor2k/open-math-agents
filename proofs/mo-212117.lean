import OMAStatements.S_mo_212117
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212117.main := by
  intro R _ _ _ X Y A B t hX hY hu
  obtain ⟨u, hu⟩ := hu
  have hI : HasFDerivAt (Ring.inverse : R → R)
      (-ContinuousLinearMap.mulLeftRight ℝ R ↑u⁻¹ ↑u⁻¹) (Y t) := by
    rw [← hu]; exact hasFDerivAt_ringInverse u
  have hYi := hI.comp_hasDerivAt t hY
  have hm := hX.mul hYi
  have hinv : Ring.inverse (Y t) = ↑u⁻¹ := by rw [← hu]; exact Ring.inverse_unit u
  refine HasDerivAt.congr_deriv (f := fun s => X s * Ring.inverse (Y s)) hm ?_
  have h1 : (↑u⁻¹ : R) * ↑u = 1 := u.inv_mul
  have h2 : (↑u : R) = Y t := hu
  simp only [Function.comp_apply, ContinuousLinearMap.mulLeftRight_apply, neg_apply, hinv]
  rw [← h2]
  noncomm_ring
  simp [mul_assoc, h1]
