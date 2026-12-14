import OMAStatements.S_mo_221597

namespace OMA.SolutionHelpers

open MeasureTheory Set Real OMA.S_mo_221597

private lemma segment_bound (x : ℝ) :
    1 ≤ segmentComplement (arcsin x) := by
  unfold segmentComplement
  linarith [pi_gt_three, arcsin_le_pi_div_two x, neg_one_le_sin (2 * arcsin x)]

private lemma segment_lt {x : ℝ} (hx : x < 0) :
    segmentComplement (arcsin |x|) < segmentComplement (arcsin x) := by
  rw [abs_of_neg hx, arcsin_neg]
  unfold segmentComplement
  rw [mul_neg, sin_neg]
  have h := sin_lt (show 0 < -(2 * arcsin x) by linarith [arcsin_lt_zero.mpr hx])
  rw [sin_neg] at h
  linarith

private lemma kernel_eq {p : ℝ × ℝ} (ht : 0 ≤ p.2) (hs : 0 ≤ sin p.1) :
    kernel false p = kernel true p := by
  have hd : 0 ≤ separation p.1 p.2 := sqrt_nonneg _
  have hu := div_nonneg (mul_nonneg ht hs) hd
  have hv := div_nonneg hs hd
  simp [kernel, abs_of_nonneg hu, abs_of_nonneg hv]

lemma acute_eq :
    (∫ p in acuteRegion, kernel false p) = (∫ p in acuteRegion, kernel true p) := by
  have hm : MeasurableSet acuteRegion := by
    have h₁ : MeasurableSet {p : ℝ × ℝ | 2 * cos p.1 < p.2} :=
      measurableSet_lt (by fun_prop) measurable_snd
    have h₂ : MeasurableSet {p : ℝ × ℝ | p.2 < (2 * cos p.1)⁻¹} :=
      measurableSet_lt measurable_snd (by fun_prop)
    exact (measurableSet_Ioo.preimage measurable_fst).inter (h₁.inter h₂)
  apply setIntegral_congr_fun hm
  intro p hp
  rcases hp with ⟨⟨hl, hr⟩, ht, _⟩
  have hc : 0 < cos p.1 := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hr⟩
  exact kernel_eq (by linarith) (sin_nonneg_of_nonneg_of_le_pi
    (by linarith [pi_pos]) (by linarith [pi_pos]))

private lemma kernel_lt {p : ℝ × ℝ} (hp : p ∈ wideRegion) (hs : sin p.1 < 0) :
    kernel false p < kernel true p := by
  have ht : 0 < p.2 := hp.2
  have hc : cos p.1 < 0 :=
    cos_neg_of_pi_div_two_lt_of_lt hp.1.1 (by linarith [hp.1.2])
  have hd : 0 < separation p.1 p.2 := by
    apply Real.sqrt_pos.mpr
    exact sub_pos.mpr ((mul_neg_of_pos_of_neg (by positivity) hc).trans (by positivity))
  let u := p.2 * sin p.1 / separation p.1 p.2
  let v := sin p.1 / separation p.1 p.2
  have hu : u < 0 := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht hs) hd
  have hv : v < 0 := div_neg_of_neg_of_pos hs hd
  have hpos : 0 < segmentComplement (arcsin |u|) +
      p.2 ^ 2 * segmentComplement (arcsin |v|) :=
    add_pos (zero_lt_one.trans_le (segment_bound _))
      (mul_pos (sq_pos_of_pos ht) (zero_lt_one.trans_le (segment_bound _)))
  have hlt := add_lt_add (segment_lt hu)
    (mul_lt_mul_of_pos_left (segment_lt hv) (sq_pos_of_pos ht))
  simp only [kernel, Bool.false_eq_true, ↓reduceIte]
  exact div_lt_div_of_pos_left ht (sq_pos_of_pos hpos)
    (pow_lt_pow_left₀ hlt hpos.le (by norm_num))

private lemma bound {t : ℝ} (ht : 0 < t) (u v : ℝ) :
    ‖t / (segmentComplement (arcsin u) + t ^ 2 * segmentComplement (arcsin v)) ^ 2‖ ≤
      (1 + t ^ 2)⁻¹ := by
  have hd : 1 + t ^ 2 ≤ segmentComplement (arcsin u) +
      t ^ 2 * segmentComplement (arcsin v) :=
    add_le_add (segment_bound u) (le_mul_of_one_le_right (sq_nonneg t) (segment_bound v))
  have ht' : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (1 + t ^ 2) / (1 + t ^ 2) ^ 2 :=
      div_le_div₀ (by positivity) ht' (by positivity) (pow_le_pow_left₀ (by positivity) hd 2)
    _ = _ := by
      have h : 0 < 1 + t ^ 2 := by positivity
      field_simp

private lemma wide_meas : MeasurableSet wideRegion :=
  measurableSet_Ioo.prod measurableSet_Ioi

private lemma wide_int (b : Bool) : IntegrableOn (kernel b) wideRegion := by
  have hm : Measurable (kernel b) := by
    unfold kernel separation segmentComplement
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hi : IntegrableOn (fun p : ℝ × ℝ => (1 + p.2 ^ 2)⁻¹) wideRegion := by
    rw [IntegrableOn, wideRegion, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have h : IntegrableOn (fun t : ℝ => (1 + t ^ 2)⁻¹) (Ioi 0) :=
      integrable_inv_one_add_sq.integrableOn
    exact h.integrable.comp_snd _
  refine hi.integrable.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem wide_meas] with p hp
  exact bound (show 0 < p.2 from hp.2) _ _

lemma wide_lt :
    (∫ p in wideRegion, kernel false p) < (∫ p in wideRegion, kernel true p) := by
  let f := fun p => kernel true p - kernel false p
  have hn : 0 ≤ᵐ[volume.restrict wideRegion] f := by
    filter_upwards [ae_restrict_mem wide_meas] with p hp
    apply sub_nonneg.mpr
    rcases lt_or_ge (sin p.1) 0 with hs | hs
    · exact (kernel_lt hp hs).le
    · exact (kernel_eq (p := p) (le_of_lt hp.2) hs).le
  have hi : Integrable f (volume.restrict wideRegion) :=
    (wide_int true).integrable.sub (wide_int false).integrable
  rw [← sub_pos, ← integral_sub (wide_int true).integrable (wide_int false).integrable]
  apply (integral_pos_iff_support_of_nonneg_ae hn hi).mpr
  rw [Measure.restrict_apply' wide_meas]
  let U : Set (ℝ × ℝ) := Ioo π (3 * π / 2) ×ˢ Ioi 0
  have ho : IsOpen U := isOpen_Ioo.prod isOpen_Ioi
  have hu : U.Nonempty :=
    (nonempty_Ioo.mpr (by linarith [pi_pos])).prod nonempty_Ioi
  refine (ho.measure_pos volume hu).trans_le (measure_mono ?_)
  intro p hp
  have hw : p ∈ wideRegion :=
    ⟨⟨lt_trans (by linarith [pi_pos]) hp.1.1, hp.1.2⟩, hp.2⟩
  have hs : 0 < sin (p.1 - π) :=
    sin_pos_of_pos_of_lt_pi (sub_pos.mpr hp.1.1) (by linarith [hp.1.2, pi_pos])
  rw [sin_sub_pi, neg_pos] at hs
  exact ⟨sub_ne_zero.mpr (kernel_lt hw hs).ne', hw⟩

end OMA.SolutionHelpers

open OMA.SolutionHelpers OMA.S_mo_221597

theorem OMA.solution : type_of% @OMA.S_mo_221597.main := by
  refine ⟨acute_eq, ?_, ?_⟩
  · unfold twoPoint
    rw [acute_eq]
    exact add_lt_add_left (mul_lt_mul_of_pos_left wide_lt Real.pi_pos) _
  · intro a b c d ha hb hc hd
    rw [abs_le] at ha hb hc hd
    linarith
