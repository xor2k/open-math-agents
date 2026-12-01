import OMAStatements.S_mo_191502

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

private lemma ae_fairCoin_iff {p : Bool → Prop} :
    (∀ᵐ c ∂OMA.S_mo_191502.fairCoin, p c) ↔ ∀ c, p c := by
  rw [OMA.S_mo_191502.fairCoin,
    Measure.ae_smul_measure_iff (by norm_num : (2 : ℝ≥0)⁻¹ ≠ 0),
    ae_add_measure_iff, ae_dirac_eq, ae_dirac_eq]
  simpa only [eventually_pure] using
    (show (p false ∧ p true) ↔ ∀ c, p c from
      ⟨fun h c => Bool.rec h.1 h.2 c, fun h => ⟨h false, h true⟩⟩)

private lemma variation_sub {T : Type*} [LinearOrder T] {f g : T → ℝ} {s : Set T}
    (hf : BoundedVariationOn f s) (hg : BoundedVariationOn g s) :
    BoundedVariationOn (fun t => f t - g t) s := by
  apply ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hf, hg⟩)
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hus⟩⟩
  calc
    _ ≤ ∑ i ∈ range n, (edist (f (u (i + 1))) (f (u i)) +
        edist (g (u (i + 1))) (g (u i))) := by
      apply sum_le_sum
      intro i _
      simp only [sub_eq_add_neg, ← edist_neg_neg (g (u (i + 1))) (g (u i))]
      exact edist_add_add_le _ _ _ _
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact add_le_add (eVariationOn.sum_le hu hus) (eVariationOn.sum_le hu hus)

private lemma no_ae_boundedVariation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsPreBrownianReal B P) :
    ¬ (∀ᵐ w ∂P, BoundedVariationOn (fun t => B t w) (Set.Icc 0 1)) := by
  intro hBV
  -- The grid has (n + 1)^2 intervals, so multiplying its increments by n + 1
  -- gives standard Gaussian marginals. Clipping them gives a bounded average.
  let count (n : ℕ) : ℕ := n.succ ^ 2
  let grid (n i : ℕ) : ℝ≥0 := (i : ℝ≥0) / (count n : ℝ≥0)
  let incr (n i : ℕ) (w : Ω) : ℝ := B (grid n (i + 1)) w - B (grid n i) w
  let clip (x : ℝ) : ℝ := min |x| 1
  let observation (n i : ℕ) (w : Ω) : ℝ := clip ((n.succ : ℝ) * incr n i w)
  let average (n : ℕ) (w : Ω) : ℝ :=
    (∑ i ∈ range (count n), observation n i w) / (count n : ℝ)
  have count_pos (n : ℕ) : 0 < (count n : ℝ) := by dsimp [count]; positivity
  have grid_mono (n : ℕ) : Monotone (grid n) := by
    intro i j hij
    exact div_le_div_of_nonneg_right (by exact_mod_cast hij) zero_le
  have grid_mem (n i : ℕ) (hi : i ≤ count n) : grid n i ∈ Set.Icc 0 1 := by
    refine ⟨zero_le, ?_⟩
    change (i : ℝ≥0) / (count n : ℝ≥0) ≤ 1
    rw [div_le_iff₀ (by dsimp [count]; positivity), one_mul]
    exact_mod_cast hi
  have hclip₀ (x : ℝ) : 0 ≤ clip x := le_min (abs_nonneg _) zero_le_one
  have hclip₁ (x : ℝ) : clip x ≤ 1 := min_le_right _ _
  have hclip : Measurable clip := by dsimp [clip]; fun_prop
  have law (n i : ℕ) :
      HasLaw (fun w => (n.succ : ℝ) * incr n i w) (gaussianReal 0 1) P := by
    have hd : nndist (grid n (i + 1)).val (grid n i).val = (count n : ℝ≥0)⁻¹ := by
      apply NNReal.eq
      rw [coe_nndist, Real.dist_eq, abs_of_nonneg]
      · push_cast [grid, NNReal.val_eq_coe]
        rw [← sub_div, add_sub_cancel_left, one_div]
      · exact sub_nonneg.mpr (grid_mono n (Nat.le_succ i))
    have hv : NNReal.mk ((n.succ : ℝ) ^ 2) (sq_nonneg _) = (count n : ℝ≥0) := by
      apply NNReal.eq
      change (n.succ : ℝ) ^ 2 = _
      simp [count]
    have h := gaussianReal_const_mul (hB.hasLaw_sub (grid n (i + 1)) (grid n i)) (n.succ : ℝ)
    rw [mul_zero, hd, hv, mul_inv_cancel₀ (by dsimp [count]; positivity)] at h
    exact h
  have hObs (n i : ℕ) : Integrable (observation n i) P := by
    refine Integrable.of_bound
      (hclip.comp_aemeasurable (law n i).aemeasurable).aestronglyMeasurable 1 ?_
    exact ae_of_all _ fun w => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hclip₀ _)]
      exact hclip₁ _
  have hAvg (n : ℕ) : Integrable (average n) P := by
    simpa [average, div_eq_mul_inv] using
      (integrable_finsetSum (range (count n)) fun i _ => hObs n i).mul_const (count n : ℝ)⁻¹
  have hAvg₀ (n : ℕ) (w : Ω) : 0 ≤ average n w :=
    div_nonneg (sum_nonneg fun i _ => hclip₀ _) (count_pos n).le
  have hAvg₁ (n : ℕ) (w : Ω) : ‖average n w‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hAvg₀ n w)]
    apply (div_le_iff₀ (count_pos n)).2
    simpa [observation] using
      (sum_le_sum (s := range (count n)) fun i _ => hclip₁ ((n.succ : ℝ) * incr n i w))
  have hLimit : Tendsto (fun n => ∫ w, average n w ∂P) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
      (fun _ => 1) (fun n => (hAvg n).aestronglyMeasurable) (integrable_const 1)
      (fun n => ae_of_all _ (hAvg₁ n)) (by
        filter_upwards [hBV] with w hw
        let V := (eVariationOn (fun t => B t w) (Set.Icc 0 1)).toReal
        have hSum (n : ℕ) : ∑ i ∈ range (count n), |incr n i w| ≤ V := by
          have h := eVariationOn.sum_le_of_monotoneOn_Iic
            (f := fun t => B t w) ((grid_mono n).monotoneOn _) (grid_mem n)
          have h' : ENNReal.ofReal (∑ i ∈ range (count n), |incr n i w|) ≤
              eVariationOn (fun t => B t w) (Set.Icc 0 1) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
            simpa [incr, edist_dist, Real.dist_eq] using h
          have h'' := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hw).2 h'
          rwa [ENNReal.toReal_ofReal (sum_nonneg fun _ _ => abs_nonneg _)] at h''
        apply squeeze_zero (fun n => hAvg₀ n w) (g := fun n => V / (n.succ : ℝ))
        · intro n
          have hn : 0 < (n.succ : ℝ) := by positivity
          calc
            average n w ≤ ((n.succ : ℝ) * ∑ i ∈ range (count n), |incr n i w|) /
                (count n : ℝ) := by
              apply div_le_div_of_nonneg_right _ (count_pos n).le
              rw [mul_sum]
              exact sum_le_sum fun i _ => by
                calc
                  observation n i w ≤ |(n.succ : ℝ) * incr n i w| := min_le_left _ _
                  _ = _ := by rw [abs_mul, abs_of_pos hn]
            _ ≤ ((n.succ : ℝ) * V) / (count n : ℝ) := by gcongr; exact hSum n
            _ = V / (n.succ : ℝ) := by push_cast [count]; field_simp
        · exact (tendsto_const_div_atTop_nhds_zero_nat V).comp (tendsto_add_atTop_nat 1))
  let c := ∫ x, clip x ∂gaussianReal 0 1
  have hc : 0 < c := by
    have hi : Integrable clip (gaussianReal 0 1) :=
      Integrable.of_bound hclip.aestronglyMeasurable 1 <| ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hclip₀ x)]
        exact hclip₁ x
    have hs : Function.support clip = ({0} : Set ℝ)ᶜ := by
      ext x
      by_cases hx : x = 0
      · simp [hx, clip]
      · have hx' : 0 < clip x := lt_min (abs_pos.mpr hx) zero_lt_one
        simp [Function.mem_support, hx, ne_of_gt hx']
    let : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    change 0 < ∫ x, clip x ∂gaussianReal 0 1
    rw [integral_pos_iff_support_of_nonneg hclip₀ hi, hs,
      measure_compl (measurableSet_singleton _) (by simp)]
    simp
  have hConst (n : ℕ) : ∫ w, average n w ∂P = c := by
    have hObsIntegral (i : ℕ) : ∫ w, observation n i w ∂P = c :=
      (law n i).integral_comp hclip.aestronglyMeasurable
    rw [show (fun w => average n w) = fun w =>
      (∑ i ∈ range (count n), observation n i w) * (count n : ℝ)⁻¹ by
        funext w; simp [average, div_eq_mul_inv], integral_mul_const, integral_finsetSum]
    · simp only [hObsIntegral, sum_const, card_range, nsmul_eq_mul]
      field_simp [(count_pos n).ne']
    · exact fun i _ => hObs n i
  simp_rw [hConst] at hLimit
  exact hc.ne' (tendsto_nhds_unique tendsto_const_nhds hLimit)

theorem OMA.solution : type_of% @OMA.S_mo_191502.main := by
  intro Ω mΩ P hP B Y hB _hY _hI
  rintro ⟨f, hf⟩
  apply no_ae_boundedVariation hB.toIsPreBrownianReal
  let : IsFiniteMeasure OMA.S_mo_191502.fairCoin := by
    unfold OMA.S_mo_191502.fairCoin
    infer_instance
  filter_upwards [Measure.ae_ae_of_ae_prod hf] with w hw
  have h := ae_fairCoin_iff.mp hw
  have h₀ := LipschitzWith.prod_fst.comp_boundedVariationOn (h false)
  have h₁ := LipschitzWith.prod_fst.comp_boundedVariationOn (h true)
  convert variation_sub h₀ h₁ using 1
  funext t
  simp [OMA.S_mo_191502.volatility]
  ring
