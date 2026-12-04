import OMAStatements.S_mo_446152

open OMA.S_mo_446152
open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_446152

lemma abs_clip_le (y m : ℝ) (hm : 0 ≤ m) :
    |max (-m) (min y m)| ≤ m := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

lemma abs_sub_clip_add (y m : ℝ) (hm : 0 ≤ m)
    (hy : 0 < |y - max (-m) (min y m)|) :
    |y - max (-m) (min y m)| + m = |y| := by
  by_cases hl : y < -m
  · have hym : y ≤ m := by linarith
    have hy0 : y ≤ 0 := by linarith
    have hd : y - -m ≤ 0 := by linarith
    rw [min_eq_left hym, max_eq_left hl.le, abs_of_nonpos hd, abs_of_nonpos hy0]
    ring
  by_cases hu : m < y
  · have hn : -m ≤ m := by linarith
    have hy0 : 0 ≤ y := hm.trans hu.le
    rw [min_eq_right hu.le, max_eq_right hn, abs_of_nonneg (sub_nonneg.mpr hu.le),
      abs_of_nonneg hy0]
    ring
  · have hn : -m ≤ y := le_of_not_gt hl
    have hym : y ≤ m := le_of_not_gt hu
    simp [min_eq_left hym, max_eq_right hn] at hy

lemma ae_ofReal_abs_le_eLpNorm {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) :
    ∀ᵐ x ∂μ, ENNReal.ofReal |g x| ≤ eLpNorm g ⊤ μ := by
  simpa only [Real.enorm_eq_ofReal_abs, eLpNorm_exponent_top, eLpNormEssSup]
    using (ae_le_essSup (μ := μ) (f := fun x => ‖g x‖ₑ))

lemma eLpNorm_le_ofReal_abs_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ) (M : ℝ≥0∞)
    (h : ∀ᵐ x ∂μ, ENNReal.ofReal |g x| ≤ M) :
    eLpNorm g ⊤ μ ≤ M := by
  rw [eLpNorm_exponent_top, eLpNormEssSup]
  apply essSup_le_of_ae_le M
  change ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ M
  simpa only [Real.enorm_eq_ofReal_abs] using h

lemma distribution_shift_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) (s : ℝ≥0∞) :
    distribution μ f (s + eLpNorm g ⊤ μ) ≤ distribution μ (f - g) s := by
  unfold distribution
  apply measure_mono_ae
  filter_upwards [ae_ofReal_abs_le_eLpNorm μ g] with x hg hx
  change s + eLpNorm g ⊤ μ < ENNReal.ofReal |f x| at hx
  change s < ENNReal.ofReal |f x - g x|
  have h : |f x| ≤ |f x - g x| + |g x| := by
    simpa only [sub_add_cancel] using abs_add_le (f x - g x) (g x)
  have he : ENNReal.ofReal |f x| ≤ ENNReal.ofReal |f x - g x| + eLpNorm g ⊤ μ := by
    calc
      ENNReal.ofReal |f x| ≤ ENNReal.ofReal (|f x - g x| + |g x|) :=
        ENNReal.ofReal_le_ofReal h
      _ = ENNReal.ofReal |f x - g x| + ENNReal.ofReal |g x| :=
        ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ ENNReal.ofReal |f x - g x| + eLpNorm g ⊤ μ := add_le_add_right hg _
  exact lt_of_not_ge (fun hs => (not_lt_of_ge (add_le_add_left hs _)) (hx.trans_le he))

lemma distribution_clip_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (s : ℝ≥0∞) (m : ℝ) (hm : 0 ≤ m) :
    distribution μ (f - fun x => max (-m) (min (f x) m)) s ≤
      distribution μ f (s + ENNReal.ofReal m) := by
  unfold distribution
  apply measure_mono
  intro x hx
  change s < ENNReal.ofReal |f x - max (-m) (min (f x) m)| at hx
  change s + ENNReal.ofReal m < ENNReal.ofReal |f x|
  have hp : 0 < |f x - max (-m) (min (f x) m)| := by
    by_contra! h
    simp [ENNReal.ofReal_eq_zero.mpr h] at hx
  rw [← abs_sub_clip_add (f x) m hm hp, ENNReal.ofReal_add (abs_nonneg _) hm]
  exact ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hx

end OMA.S_mo_446152

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_446152.main := by
  intro α _ μ t ht f hf
  let D : ℝ≥0∞ → ℝ≥0∞ := fun M =>
    ⨆ s : ℝ≥0∞, ⨆ (_ : 0 < s), s * distribution μ f (s + M)
  let F : {g : α → ℝ // AEMeasurable g μ} → ℝ≥0∞ := fun g =>
    weakL1Norm μ (f - g.1) + t * eLpNorm g.1 ⊤ μ
  change (⨅ g, F g) = ⨅ M, t * M + D M
  apply le_antisymm
  · refine le_iInf fun M => ?_
    by_cases hM : M = ⊤
    · simp [hM, ENNReal.mul_top, ht.ne']
    let m := M.toReal
    have hm : 0 ≤ m := ENNReal.toReal_nonneg
    have hrep : ENNReal.ofReal m = M := ENNReal.ofReal_toReal hM
    let g : α → ℝ := fun x => max (-m) (min (f x) m)
    have hg : AEMeasurable g μ := aemeasurable_const.max (hf.min aemeasurable_const)
    have hnorm : eLpNorm g ⊤ μ ≤ M := by
      apply eLpNorm_le_ofReal_abs_bound
      filter_upwards [] with x
      rw [← hrep]
      exact ENNReal.ofReal_le_ofReal (abs_clip_le (f x) m hm)
    have hweak : weakL1Norm μ (f - g) ≤ D M := by
      unfold weakL1Norm
      refine iSup_le fun s => iSup_le fun hs => ?_
      calc
        s * distribution μ (f - g) s ≤ s * distribution μ f (s + M) := by
          gcongr
          rw [← hrep]
          exact distribution_clip_le μ f s m hm
        _ ≤ D M := le_iSup_of_le s (le_iSup_of_le hs le_rfl)
    calc
      _ ≤ F ⟨g, hg⟩ := iInf_le F _
      _ ≤ t * M + D M := by
        change weakL1Norm μ (f - g) + t * eLpNorm g ⊤ μ ≤ t * M + D M
        rw [add_comm (t * M)]
        gcongr
  · refine le_iInf fun g => ?_
    refine (iInf_le (fun M => t * M + D M) (eLpNorm g.1 ⊤ μ)).trans ?_
    change t * eLpNorm g.1 ⊤ μ + D (eLpNorm g.1 ⊤ μ) ≤
      weakL1Norm μ (f - g.1) + t * eLpNorm g.1 ⊤ μ
    rw [add_comm (weakL1Norm μ (f - g.1))]
    apply add_le_add_right
    unfold D weakL1Norm
    refine iSup_le fun s => iSup_le fun hs => ?_
    calc
      s * distribution μ f (s + eLpNorm g.1 ⊤ μ) ≤
          s * distribution μ (f - g.1) s := by
        gcongr
        exact distribution_shift_le μ f g.1 s
      _ ≤ _ := le_iSup_of_le s
        (le_iSup (fun _ : 0 < s => s * distribution μ (f - g.1) s) hs)
