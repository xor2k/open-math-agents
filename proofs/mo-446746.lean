import OMAStatements.S_mo_446746

open Set MeasureTheory OMA.S_mo_446746

theorem OMA.solution : type_of% @OMA.S_mo_446746.main := by
  constructor
  · constructor
    · intro a b hab
      unfold jumpLoss
      split_ifs <;> linarith
    · have hfit (t : ℝ) (h0 : 0 < t) (h1 : t < 1) : fit t = 2 + t / 2 := by
        unfold fit jumpLoss
        rw [if_neg (show ¬ 3 ≤ 3 - t by linarith), if_neg (show ¬ 3 ≤ 1 + 2 * t by linarith)]
        ring
      have hmid : fit (1 / 2) = 9 / 4 := by
        rw [hfit _ (by norm_num) (by norm_num)]
        norm_num
      intro t ht
      rcases eq_or_lt_of_le ht.1 with h0 | h0
      · subst t
        exact ⟨1 / 2, by constructor <;> norm_num, by rw [hmid]; norm_num [fit, jumpLoss]⟩
      rcases eq_or_lt_of_le ht.2 with h1 | h1
      · subst t
        exact ⟨1 / 2, by constructor <;> norm_num, by rw [hmid]; norm_num [fit, jumpLoss]⟩
      refine ⟨t / 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [hfit (t / 2) (by linarith) (by linarith), hfit t h0 h1]
      linarith
  · intro Ω Θ _ P Q _ _ e ℓ M δ η he hℓ hM hb hδ
    have hfinite : volume (Ioc 0 M) < ⊤ := by
      rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    have hrisk (θ : Θ) : |risk P e ℓ θ - risk Q e ℓ θ| ≤ M * δ := by
      let f (z : Ω) : ℝ := ℓ (e θ z)
      let tail (μ : Measure Ω) (r : ℝ) : ℝ := μ.real {z | r ≤ f z}
      have hf : Measurable f := hℓ.measurable.comp (he θ)
      have hlayer (μ : Measure Ω) [IsProbabilityMeasure μ] :
          risk μ e ℓ θ = ∫ r in Ioc 0 M, tail μ r := by
        have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable M <|
          Filter.Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hb θ z).1]
            exact (hb θ z).2
        exact hi.integral_eq_integral_Ioc_meas_le
          (Filter.Eventually.of_forall fun z => (hb θ z).1)
          (Filter.Eventually.of_forall fun z => (hb θ z).2)
      have hiTail (μ : Measure Ω) [IsProbabilityMeasure μ] :
          IntegrableOn (tail μ) (Ioc 0 M) := by
        have hm : Antitone (tail μ) := fun _ _ hab =>
          measureReal_mono (fun _ hz => hab.trans hz)
        refine IntegrableOn.of_bound hfinite
          hm.measurable.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun r => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_le_one
      have htail (r : ℝ) : |tail P r - tail Q r| ≤ δ := by
        have hU : IsUpperSet {x : ℝ | r ≤ ℓ x} :=
          fun _ _ hab ha => ha.trans (hℓ hab)
        exact hδ θ _ hU
      rw [hlayer P, hlayer Q, ← integral_sub (hiTail P) (hiTail Q)]
      have h := norm_setIntegral_le_of_norm_le_const_ae
        (μ := volume) (s := Ioc 0 M) (f := tail P - tail Q) hfinite
        (Filter.Eventually.of_forall fun r => by simpa [Real.norm_eq_abs] using htail r)
      simpa [Real.norm_eq_abs, Real.volume_real_Ioc_of_le hM, mul_comm] using h
    refine ⟨hrisk, ?_⟩
    intro u v huv
    linarith [(abs_le.mp (hrisk u)).2, (abs_le.mp (hrisk v)).1]
