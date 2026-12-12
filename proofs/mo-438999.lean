import OMAStatements.S_mo_438999

open MeasureTheory Set

namespace OMA.S_mo_438999.Aux

lemma log_bound {x a b : ℝ} (ha : 0 < a) (h : a ≤ x) (h' : x ≤ b) :
    |Real.log x| ≤ |Real.log a| + |Real.log b| := by
  have hlo := Real.log_le_log ha h
  have hhi := Real.log_le_log (ha.trans_le h) h'
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log a), abs_nonneg (Real.log b)],
    by linarith [le_abs_self (Real.log b), abs_nonneg (Real.log a)]⟩

lemma shift {R M a : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (ha : |a| ≤ M) :
    IntegrableOn (fun t => |Real.log (t - a)|) (Icc (-R) R) volume ∧
    (∫ t in Icc (-R) R, |Real.log (t - a)|) ≤
      ∫ s in Icc (-(R + M)) (R + M), |Real.log s| := by
  have hr : -R ≤ R := by linarith
  have hL : -(R + M) ≤ R + M := by linarith
  have hi : IntervalIntegrable (fun s => |Real.log s|) volume (-R - a) (R - a) :=
    intervalIntegral.intervalIntegrable_log'.abs
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Icc_of_le hr).mp
    simpa only [sub_add_cancel] using hi.comp_sub_right a
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr,
      intervalIntegral.integral_comp_sub_right (fun s => |Real.log s|) a,
      intervalIntegral.integral_of_le (show -R - a ≤ R - a by linarith),
      ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_mono_set
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hL).mp
        intervalIntegral.intervalIntegrable_log'.abs)
      (ae_of_all _ fun s => abs_nonneg _) ?_
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
    apply ae_of_all
    intro s hs
    change s ∈ Icc (-R - a) (R - a) at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

lemma slice {d : ℕ} {R M c₁ c₂ : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (hc : 0 < c₁)
    (u : ℝ → ℂ) (z : Fin d → ℂ)
    (hu : ∀ t ∈ Icc (-R) R, c₁ ≤ ‖u t‖ ∧ ‖u t‖ ≤ c₂)
    (hz : ∀ j, ‖z j‖ ≤ M)
    (g : ℝ → ℝ) (hg : Measurable g)
    (he : ∀ t, g t = Real.log ‖u t * ∏ j, ((t : ℂ) - z j)‖) :
    IntegrableOn g (Icc (-R) R) volume ∧
    (∫ t in Icc (-R) R, |g t|) ≤
      (∫ _ in Icc (-R) R, (|Real.log c₁| + |Real.log c₂|)) +
      ∑ _j : Fin d, ((∫ _ in Icc (-R) R, |Real.log (R + M)|) +
        ∫ s in Icc (-(R + M)) (R + M), |Real.log s|) := by
  let I := Icc (-R) R
  let K := |Real.log c₁| + |Real.log c₂|
  let L := |Real.log (R + M)|
  let b (j : Fin d) (t : ℝ) := |Real.log (t - (z j).re)| + L
  have hK : IntegrableOn (fun _ => K) I volume :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hL : IntegrableOn (fun _ => L) I volume :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hs := fun j => shift hR hM ((Complex.abs_re_le_norm (z j)).trans (hz j))
  have hb : ∀ j, IntegrableOn (b j) I volume := fun j => (hs j).1.add hL
  have hsum : IntegrableOn (fun t => ∑ j, b j t) I volume :=
    integrable_finsetSum _ fun j _ => hb j
  have hB : IntegrableOn (fun t => K + ∑ j, b j t) I volume := hK.add hsum
  have hne : ∀ᵐ t ∂volume.restrict I, ∀ j, t ≠ (z j).re :=
    ae_all_iff.mpr fun j => Measure.ae_ne _ _
  have hle : ∀ᵐ t ∂volume.restrict I, |g t| ≤ K + ∑ j, b j t := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc), hne]
      with t ht htne
    have hu' := hu t ht
    have hlo (j : Fin d) : |t - (z j).re| ≤ ‖(t : ℂ) - z j‖ := by
      simpa using Complex.abs_re_le_norm ((t : ℂ) - z j)
    have hpos (j : Fin d) : 0 < |t - (z j).re| :=
      abs_pos.mpr (sub_ne_zero.mpr (htne j))
    have hn : ∀ j ∈ Finset.univ, ‖(t : ℂ) - z j‖ ≠ 0 :=
      fun j _ => ((hpos j).trans_le (hlo j)).ne'
    rw [he, norm_mul, norm_prod, Real.log_mul (hc.trans_le hu'.1).ne'
      (Finset.prod_ne_zero_iff.mpr hn), Real.log_prod hn]
    refine (abs_add_le _ _).trans (add_le_add (log_bound hc hu'.1 hu'.2)
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)))
    intro j _
    have hhi : ‖(t : ℂ) - z j‖ ≤ R + M := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hz j))
      simpa using (show |t| ≤ R from abs_le.mpr ht)
    simpa only [Real.log_abs, b, L] using log_bound (hpos j) (hlo j) hhi
  have hi : IntegrableOn g I volume := by
    apply Integrable.mono' hB hg.aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using hle
  refine ⟨hi, (integral_mono_ae hi.abs hB hle).trans ?_⟩
  rw [integral_add hK hsum, integral_finsetSum _ (fun j _ => hb j)]
  refine add_le_add le_rfl (Finset.sum_le_sum ?_)
  intro j _
  unfold b
  rw [integral_add (hs j).1 hL, add_comm]
  exact add_le_add le_rfl (hs j).2

end OMA.S_mo_438999.Aux

theorem OMA.solution : type_of% @OMA.S_mo_438999.main := by
  intro m d V R M c₁ c₂ f u α hV hfin hR hM hc hu hα hub hαb hf
  let I := Icc (-R) R
  let C := (∫ _ in I, (|Real.log c₁| + |Real.log c₂|)) +
    ∑ _j : Fin d, ((∫ _ in I, |Real.log (R + M)|) +
      ∫ s in Icc (-(R + M)) (R + M), |Real.log s|)
  have hC : 0 ≤ C := by
    refine add_nonneg (integral_nonneg fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.sum_nonneg fun j _ => add_nonneg (integral_nonneg fun _ => abs_nonneg _)
        (integral_nonneg fun _ => abs_nonneg _))
  let g : (Fin m → ℝ) × ℝ → ℝ :=
    fun p => Real.log ‖u p * ∏ j, ((p.2 : ℂ) - α j p.1)‖
  have hg : Measurable g := by
    unfold g
    apply Real.measurable_log.comp
    apply Measurable.norm
    refine hu.mul (Finset.measurable_fun_prod _ fun j _ => ?_)
    exact (Complex.continuous_ofReal.measurable.comp measurable_snd).sub
      ((hα j).comp measurable_fst)
  have he : EqOn g (fun p => Real.log ‖f p‖) (V ×ˢ I) := by
    intro p hp
    simp only [g, hf p hp]
  have hs : ∀ x ∈ V, IntegrableOn (fun t => g (x, t)) I volume ∧
      (∫ t in I, |g (x, t)|) ≤ C := by
    intro x hx
    exact OMA.S_mo_438999.Aux.slice hR hM hc (fun t => u (x, t)) (fun j => α j x)
      (fun t ht => hub (x, t) ⟨hx, ht⟩) (fun j => hαb j x hx)
      (fun t => g (x, t)) (hg.comp measurable_prodMk_left) (fun _ => rfl)
  constructor
  · refine ⟨C, hC, ?_⟩
    intro x hx
    have hxg : EqOn (fun t => g (x, t)) (fun t => Real.log ‖f (x, t)‖) I :=
      fun t ht => he (show (x, t) ∈ V ×ˢ I from ⟨hx, ht⟩)
    refine ⟨(hs x hx).1.congr_fun hxg measurableSet_Icc, ?_⟩
    exact le_trans (le_of_eq (setIntegral_congr_fun measurableSet_Icc
      (fun t ht => congrArg abs (hxg ht).symm))) (hs x hx).2
  · refine IntegrableOn.congr_fun ?_ he (hV.prod measurableSet_Icc)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    haveI : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.2 hfin.ne
    refine (integrable_prod_iff hg.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hV] with x hx
      exact (hs x hx).1
    · refine Integrable.of_bound
        hg.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable C ?_
      filter_upwards [ae_restrict_mem hV] with x hx
      have hn : 0 ≤ ∫ t in I, ‖g (x, t)‖ := integral_nonneg fun _ => norm_nonneg _
      rw [Real.norm_of_nonneg hn]
      simpa only [Real.norm_eq_abs] using (hs x hx).2
