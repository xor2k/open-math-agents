import OMAStatements.S_mo_248389

open MeasureTheory
open scoped ENNReal

namespace OMA.Mo248389

private theorem real_embedding {g : ℝ → ℕ → Bool} (hg : Measurable g)
    (hinj : Function.Injective g) : MeasurableEmbedding g :=
  hg.measurableEmbedding hinj

private theorem eq_borel (F : MeasurableSpace ℝ) (hle : F ≤ borel ℝ)
    (hgen : @MeasurableSpace.CountablyGenerated ℝ F)
    (hsingle : @MeasurableSingletonClass ℝ F) : F = borel ℝ := by
  obtain ⟨s, ⟨e⟩⟩ : ∃ s : Set (ℕ → Bool), Nonempty (@MeasurableEquiv ℝ s F _) := by
    exact @MeasurableSpace.measurableEquiv_nat_bool_of_countablyGenerated ℝ F hgen
      (@MeasurableSpace.separatesPoints_of_measurableSingletonClass ℝ F hsingle)
  let g : ℝ → ℕ → Bool := fun x => (e x).val
  have hg : @Measurable ℝ (ℕ → Bool) F _ g :=
    measurable_subtype_coe.comp e.measurable
  have hinj : Function.Injective g := Subtype.val_injective.comp e.injective
  have hbor : @Measurable ℝ (ℕ → Bool) (borel ℝ) _ g := hg.mono hle le_rfl
  have hemb : @MeasurableEmbedding ℝ (ℕ → Bool) (borel ℝ) _ g :=
    real_embedding hbor hinj
  refine le_antisymm hle ?_
  intro U hU
  have himage := hemb.measurableSet_image.mpr hU
  simpa only [Set.preimage_image_eq _ hinj] using hg himage

private theorem entropy_iff (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hprob : (∫⁻ x, f x ∂volume) = 1) :
    Integrable (fun x ↦ -Real.log (f x).toReal) (volume.withDensity f) ↔
      Integrable (fun x ↦ (f x).toReal * Real.log (f x).toReal) volume := by
  have hfinite : ∀ᵐ x ∂volume, f x < ∞ :=
    ae_lt_top hf (by rw [hprob]; exact ENNReal.one_ne_top)
  rw [integrable_withDensity_iff_integrable_smul' hf hfinite]
  rw [show (fun x : ℝ => (f x).toReal • -Real.log (f x).toReal) =
      -(fun x : ℝ => (f x).toReal * Real.log (f x).toReal) by
        funext x
        simp only [smul_eq_mul, mul_neg, Pi.neg_apply]]
  exact integrable_neg_iff

end OMA.Mo248389

theorem OMA.solution : type_of% @OMA.S_mo_248389.main := by
  intro F G hF hG hFc hGc hFs hGs f hf hprob
  simpa only [OMA.Mo248389.eq_borel F hF hFc hFs, OMA.Mo248389.eq_borel G hG hGc hGs,
    true_and] using OMA.Mo248389.entropy_iff f hf hprob
