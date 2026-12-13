import OMAStatements.S_mo_312910
import Mathlib.Analysis.Normed.Module.Normalize

open OMA.S_mo_312910

theorem OMA.solution : type_of% @OMA.S_mo_312910.main := by
  intro n
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let X := {v : E // v ≠ 0}
  let S := {v : E // ‖v‖ = 1}
  letI : Setoid X := posRaySetoid n
  let f : X → S := fun x => ⟨‖x.val‖⁻¹ • x.val, by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr x.property)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.property)]⟩
  have hf : Continuous f := by
    exact Continuous.subtype_mk ((continuous_subtype_val.norm.inv₀
      (fun x : X => norm_ne_zero_iff.mpr x.property)).smul continuous_subtype_val) _
  have hrel : ∀ a b : X, a ≈ b → f a = f b := by
    rintro a b ⟨r, hr, h⟩
    apply Subtype.ext
    change NormedSpace.normalize a.val = NormedSpace.normalize b.val
    rw [h, NormedSpace.normalize_smul_of_pos hr]
  let g : S → X := fun y => ⟨y.val, norm_ne_zero_iff.mp (by rw [y.property]; exact one_ne_zero)⟩
  have hg : Continuous g := continuous_subtype_val.subtype_mk _
  refine ⟨{
    toFun := Quotient.lift f hrel
    invFun := fun y => Quotient.mk' (g y)
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := hf.quotient_lift hrel
    continuous_invFun := continuous_quotient_mk'.comp hg
  }⟩
  · intro q
    refine Quotient.inductionOn q fun x => ?_
    exact Quotient.sound (show g (f x) ≈ x from
      ⟨‖x.val‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr x.property), rfl⟩)
  · intro y
    apply Subtype.ext
    change ‖y.val‖⁻¹ • y.val = y.val
    rw [y.property, inv_one, one_smul]
