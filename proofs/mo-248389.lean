import OMAStatements.S_mo_248389

open MeasureTheory
open scoped ENNReal

/-- Measurable singletons separate points, so the identity from the standard Borel real line
to the countably generated sub-σ-algebra is a measurable embedding. -/
private theorem eq_borel_of_countablyGenerated (F : MeasurableSpace ℝ) (hF : F ≤ borel ℝ)
    (hFc : @MeasurableSpace.CountablyGenerated ℝ F)
    (hFs : @MeasurableSingletonClass ℝ F) : F = borel ℝ := by
  have hsep := @MeasurableSpace.countablySeparated_of_separatesPoints ℝ F hFc
    (@MeasurableSpace.separatesPoints_of_measurableSingletonClass ℝ F hFs)
  have hstandard : @StandardBorelSpace ℝ (borel ℝ) := by
    let : MeasurableSpace ℝ := borel ℝ
    infer_instance
  have he := @Measurable.measurableEmbedding ℝ ℝ F id hsep (borel ℝ) hstandard
    (measurable_id'' hF) Function.injective_id
  refine le_antisymm hF fun s hs ↦ ?_
  simpa only [Set.image_id] using he.measurableSet_image.mpr hs

theorem OMA.solution : type_of% @OMA.S_mo_248389.main := by
  intro F G hF hG hFc hGc hFs hGs f hf hfint
  have hFeq := eq_borel_of_countablyGenerated F hF hFc hFs
  have hGeq := eq_borel_of_countablyGenerated G hG hGc hGs
  subst F G
  refine ⟨rfl, rfl, ?_⟩
  have hfinite : ∀ᵐ x ∂(volume : Measure ℝ), f x < ∞ := ae_lt_top hf (by simp [hfint])
  change Integrable (-(fun x ↦ Real.log (f x).toReal)) (volume.withDensity f) ↔ _
  rw [integrable_neg_iff]
  -- adapted from `OMA.solution` in proofs/mo-393508.lean
  simpa only [smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul' hf hfinite
      (g := fun x ↦ Real.log (f x).toReal))
