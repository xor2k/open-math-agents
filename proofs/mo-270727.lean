import OMAStatements.S_mo_270727

open MeasureTheory OMA.S_mo_270727
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_270727.main := by
  intro d δ hδ b S Q f t a J
  have hr : 0 < Real.sqrt δ := Real.sqrt_pos.2 hδ
  have image_volume (U : Set (Space d)) : volume (a '' U) = J * volume U := by
    change volume ((fun x : Space d => b + Real.sqrt δ • x) '' U) = _
    rw [← Set.image_image (b + ·) (Real.sqrt δ • ·) U]
    change volume ((b + ·) '' (Real.sqrt δ • U)) = _
    rw [Set.image_add_left, measure_preimage_add, Measure.addHaar_smul_of_nonneg volume hr.le,
      Module.finrank_fin_fun]
  refine ⟨image_volume S, ?_, ?_⟩
  · change volume ((Real.sqrt δ • ·) ⁻¹' ((b + ·) ⁻¹' S)) = _
    rw [Measure.addHaar_preimage_smul volume hr.ne', measure_preimage_add,
      Module.finrank_fin_fun, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))]
  · change volume (a '' Q ∩ {y | t < ‖f y‖}) =
      J * volume (Q ∩ a ⁻¹' {y | t < ‖f y‖})
    rw [← Set.image_inter_preimage, image_volume]
