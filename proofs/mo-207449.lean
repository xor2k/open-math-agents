import OMAStatements.S_mo_207449

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace OMA.HausdorffDiameter

open S_mo_207449

private noncomputable abbrev unitMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

private theorem measure_univ_unit : unitMeasure univ = 1 := by
  simp [unitMeasure, Real.volume_Ioc]

private theorem norm_const_one {p : ℝ≥0∞} (hp : p ≠ 0) :
    eLpNorm (fun _ : ℝ => (1 : ℝ)) p unitMeasure = 1 := by
  have hμ : unitMeasure ≠ 0 := by
    intro h
    simpa [h] using measure_univ_unit
  rw [eLpNorm_const _ hp hμ, measure_univ_unit]
  simp

private theorem norm_sub_le_one {p : ℝ≥0∞} (hp : p ≠ 0) (f g : Profile) :
    eLpNorm (fun x => f.val x - g.val x) p unitMeasure ≤ 1 := by
  rw [← norm_const_one hp]
  apply eLpNorm_mono
  intro x
  have hf := f.property.2 x
  have hg := g.property.2 x
  rw [mem_Icc] at hf hg
  rw [Real.norm_eq_abs, norm_one, abs_le]
  constructor <;> linarith

private def zeroProfile : Profile :=
  ⟨fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩

private theorem ae_eq_zero_of_moment_zero (f : Profile) (hf : moment f 0 = 0) :
    f.val =ᵐ[unitMeasure] 0 := by
  have hfi : Integrable f.val unitMeasure :=
    Integrable.of_bound f.property.1.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x =>
        (Real.norm_of_nonneg (f.property.2 x).1).trans_le (f.property.2 x).2)
  apply (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun x => (f.property.2 x).1) hfi).mp
  simpa [moment, intervalIntegral.integral_of_le zero_le_one] using hf

private theorem diameter_zero (n : ℕ) (p : ℝ≥0∞) :
    diameter n p (fun i => moment zeroProfile i) = 0 := by
  apply le_antisymm _ bot_le
  unfold diameter
  refine iSup_le fun f => iSup_le fun g => ?_
  have hf : f.val.val =ᵐ[unitMeasure] 0 :=
    ae_eq_zero_of_moment_zero f.val (by simpa [moment, zeroProfile] using f.property 0)
  have hg : g.val.val =ᵐ[unitMeasure] 0 :=
    ae_eq_zero_of_moment_zero g.val (by simpa [moment, zeroProfile] using g.property 0)
  have heq : (fun x => f.val.val x - g.val.val x) =ᵐ[unitMeasure] (0 : ℝ → ℝ) := by
    filter_upwards [hf, hg] with x hfx hgx
    simp [hfx, hgx]
  rw [eLpNorm_congr_ae heq, eLpNorm_zero]
  exact le_rfl

/-- Each successive sign function joins the previous function to its negated translate. -/
private noncomputable def dyadicSign : ℕ → ℝ → ℝ
  | 0, _ => 1
  | m + 1, x => if x ≤ (2 : ℝ) ^ m then dyadicSign m x
      else -dyadicSign m (x - (2 : ℝ) ^ m)

private theorem measurable_dyadicSign (m : ℕ) : Measurable (dyadicSign m) := by
  induction m with
  | zero => exact measurable_const
  | succ m ih =>
    exact Measurable.ite measurableSet_Iic ih
      (ih.comp (measurable_id.sub_const _)).neg

private theorem abs_dyadicSign (m : ℕ) (x : ℝ) : |dyadicSign m x| = 1 := by
  induction m generalizing x with
  | zero => simp [dyadicSign]
  | succ m ih =>
    by_cases hx : x ≤ (2 : ℝ) ^ m <;> simp [dyadicSign, hx, ih]

private theorem intervalIntegrable_of_bounded {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  apply IntegrableOn.of_bound _ hf.aestronglyMeasurable
  · exact Filter.Eventually.of_forall hC
  · exact (measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top

private theorem intervalIntegrable_mul_dyadicSign (m : ℕ) {q : ℝ → ℝ} (hq : Continuous q)
    (a b : ℝ) : IntervalIntegrable (fun x => q x * dyadicSign m x) volume a b := by
  have hsign := intervalIntegrable_of_bounded (measurable_dyadicSign m)
    (fun x => by rw [Real.norm_eq_abs, abs_dyadicSign]) a b
  simpa only [mul_comm] using hsign.mul_continuousOn hq.continuousOn

/-- The sign function annihilates all powers of degree less than its dyadic order. -/
-- adapted from `prouhet` in proofs/mse-2722327.lean
private theorem integral_pow_mul_dyadicSign (m j : ℕ) (hj : j < m) :
    (∫ x in (0 : ℝ)..(2 : ℝ)^m, x ^ j * dyadicSign m x) = 0 := by
  induction m generalizing j with
  | zero => omega
  | succ m ih =>
    let d : ℝ := (2 : ℝ) ^ m
    have hd : 0 < d := by dsimp [d]; positivity
    have hsplit : (2 : ℝ) ^ (m + 1) = d + d := by rw [pow_succ]; dsimp [d]; ring
    have hInt (a b : ℝ) :
        IntervalIntegrable (fun x => x ^ j * dyadicSign (m + 1) x) volume a b :=
      intervalIntegrable_mul_dyadicSign (m + 1) (continuous_id.pow j) a b
    rw [hsplit, ← intervalIntegral.integral_add_adjacent_intervals (hInt 0 d) (hInt d (d + d))]
    have hfirst :
        (∫ x in (0 : ℝ)..d, x ^ j * dyadicSign (m + 1) x) =
          ∫ x in (0 : ℝ)..d, x ^ j * dyadicSign m x := by
      apply intervalIntegral.integral_congr_Ioo_of_le hd.le
      intro x hx
      have hx' : x ≤ (2 : ℝ) ^ m := hx.2.le
      change x ^ j * dyadicSign (m + 1) x = x ^ j * dyadicSign m x
      rw [dyadicSign, if_pos hx']
    have hsecond :
        (∫ x in d..(d + d), x ^ j * dyadicSign (m + 1) x) =
          -(∫ x in (0 : ℝ)..d, (x + d) ^ j * dyadicSign m x) := by
      have heq := intervalIntegral.integral_comp_sub_right
        (a := d) (b := d + d) (fun x => (x + d) ^ j * dyadicSign m x) d
      simp only [sub_self, add_sub_cancel_right] at heq
      rw [← heq, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro x hx
      have hx' : ¬x ≤ (2 : ℝ) ^ m := not_le.mpr hx.1
      change x ^ j * dyadicSign (m + 1) x = -((x - d + d) ^ j * dyadicSign m (x - d))
      rw [dyadicSign, if_neg hx', sub_add_cancel, mul_neg]
    rw [hfirst, hsecond]
    let c (i : ℕ) : ℝ := d ^ (j - i) * j.choose i
    have hexpand (x : ℝ) :
        (x + d) ^ j * dyadicSign m x =
          ∑ i ∈ Finset.range (j + 1), c i * (x ^ i * dyadicSign m x) := by
      rw [add_pow, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [c]
      ring
    simp_rw [hexpand]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
      rw [Finset.sum_range_succ]
      have hsmall :
          ∑ i ∈ Finset.range j, c i * (∫ x in (0 : ℝ)..d, x ^ i * dyadicSign m x) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have him : i < m := by have := Finset.mem_range.mp hi; omega
        rw [ih i him, mul_zero]
      simp [hsmall, c]
    · intro i _
      exact (intervalIntegrable_mul_dyadicSign m (continuous_id.pow i) 0 d).const_mul (c i)

private theorem complementary_profiles (n : ℕ) :
    ∃ f g : Profile, (∀ i : Fin (n + 1), moment f i = moment g i) ∧
      ∀ x, ‖f.val x - g.val x‖ = 1 := by
  let d : ℝ := (2 : ℝ) ^ (n + 1)
  have hd : d ≠ 0 := by dsimp [d]; positivity
  let h : ℝ → ℝ := fun x => dyadicSign (n + 1) (x * d)
  have hm : Measurable h := (measurable_dyadicSign _).comp (measurable_id.mul_const _)
  have habs (x : ℝ) : |h x| = 1 := abs_dyadicSign _ _
  let f : Profile := ⟨fun x => (1 + h x) / 2, (hm.const_add 1).div_const 2, fun x => by
    have hb := abs_le.mp (habs x).le
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩
  let g : Profile := ⟨fun x => (1 - h x) / 2, (hm.const_sub 1).div_const 2, fun x => by
    have hb := abs_le.mp (habs x).le
    exact ⟨by linarith [hb.2], by linarith [hb.1]⟩⟩
  have hdiff (x : ℝ) : f.val x - g.val x = h x := by
    change (1 + h x) / 2 - (1 - h x) / 2 = h x
    ring
  refine ⟨f, g, ?_, fun x => by rw [hdiff, Real.norm_eq_abs, habs]⟩
  intro i
  have hint (w : Profile) :
      IntervalIntegrable (fun x => x ^ (i : ℕ) * w.val x) volume 0 1 := by
    have hbound : ∀ x, ‖w.val x‖ ≤ 1 := fun x =>
      (Real.norm_of_nonneg (w.property.2 x).1).trans_le (w.property.2 x).2
    have hc : Continuous (fun x : ℝ => x ^ (i : ℕ)) := continuous_id.pow _
    simpa only [mul_comm] using
      (intervalIntegrable_of_bounded w.property.1 hbound 0 1).mul_continuousOn hc.continuousOn
  have hzero : (∫ x in (0 : ℝ)..d, x ^ (i : ℕ) * dyadicSign (n + 1) x) = 0 :=
    integral_pow_mul_dyadicSign (n + 1) (i : ℕ) i.isLt
  have hscale := intervalIntegral.integral_comp_mul_right
    (a := 0) (b := 1) (fun x => x ^ (i : ℕ) * dyadicSign (n + 1) x) hd
  simp only [zero_mul, one_mul, hzero, smul_zero] at hscale
  have hscale' : (∫ x in (0 : ℝ)..1, (x * d) ^ (i : ℕ) * h x) = 0 := hscale
  simp_rw [mul_pow, mul_right_comm _ (d ^ (i : ℕ)), mul_comm _ (d ^ (i : ℕ)),
    intervalIntegral.integral_const_mul] at hscale'
  have hz := (mul_eq_zero.mp hscale').resolve_left (pow_ne_zero _ hd)
  apply sub_eq_zero.mp
  rw [moment, moment, ← intervalIntegral.integral_sub (hint f) (hint g)]
  simpa only [← mul_sub, hdiff] using hz

end OMA.HausdorffDiameter

open OMA.S_mo_207449 OMA.HausdorffDiameter

theorem OMA.solution : type_of% @OMA.S_mo_207449.main := by
  intro n p hp
  have hp₀ : p ≠ 0 := by rcases hp with rfl | rfl | rfl <;> norm_num
  constructor
  · apply le_antisymm
    · refine iSup_le fun f => ?_
      unfold diameter
      exact iSup_le fun g => iSup_le fun h => norm_sub_le_one hp₀ g.val h.val
    · obtain ⟨f, g, hfg, hnorm⟩ := complementary_profiles n
      have hd : eLpNorm (fun x => f.val x - g.val x) p unitMeasure = 1 := by
        rw [← norm_const_one hp₀]
        exact eLpNorm_congr_norm_ae (Filter.Eventually.of_forall fun x => by simpa using hnorm x)
      rw [← hd]
      refine le_trans ?_ (le_iSup (fun f : Profile => diameter n p (fun i => moment f i)) f)
      unfold diameter
      exact le_iSup_of_le ⟨f, fun _ => rfl⟩ (le_iSup_of_le ⟨g, fun i => (hfg i).symm⟩ le_rfl)
  · apply le_antisymm _ bot_le
    exact (iInf_le (fun f : Profile => diameter n p (fun i => moment f i)) zeroProfile).trans_eq
      (diameter_zero n p)
