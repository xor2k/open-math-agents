import OMAStatements.S_mo_83941

open MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_83941.main := by
  intro α _ P _ π _ f g A hf hg hf_bound hg_bound hA
  obtain ⟨C, hC, hf_bound⟩ := hf_bound
  obtain ⟨D, _, hg_bound⟩ := hg_bound
  let μ := π.compProd P
  let df : α × α → ℝ := fun z => f z.2 - f z.1
  let left : α × α → ℝ := fun z => df z * g z.1
  let right : α × α → ℝ := fun z => df z * g z.2
  have hdf : Measurable df :=
    (hf.comp measurable_snd).sub (hf.comp measurable_fst)
  have hweighted (p : α × α → α) (hp : Measurable p) :
      Integrable (fun z => df z * g (p z)) μ := by
    refine Integrable.of_bound (hdf.mul (hg.comp hp)).aestronglyMeasurable ((C + C) * D) ?_
    filter_upwards [] with z
    have hb : |df z| ≤ C + C :=
      (abs_sub_le (f z.2) (0 : ℝ) (f z.1)).trans (by
        rw [sub_zero, zero_sub, abs_neg]
        exact add_le_add (hf_bound z.2) (hf_bound z.1))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hb (hg_bound (p z)) (abs_nonneg _) (add_nonneg hC hC)
  have hleft : Integrable left μ := hweighted Prod.fst measurable_fst
  have hright : Integrable right μ := hweighted Prod.snd measurable_snd
  -- Split the double integral according to whether its second coordinate belongs to A.
  have hsplit :
      (∫ x in A, OMA.S_mo_83941.Delta P f x * g x ∂π) =
        (∫ z in A ×ˢ A, left z ∂μ) + ∫ z in A ×ˢ Aᶜ, left z ∂μ := by
    calc
      _ = ∫ z in A ×ˢ (univ : Set α), left z ∂μ := by
        rw [Measure.setIntegral_compProd hA MeasurableSet.univ hleft.integrableOn]
        simp only [setIntegral_univ]
        apply integral_congr_ae
        filter_upwards [] with x
        exact (integral_mul_const (μ := P x) (g x) (fun y => f y - f x)).symm
      _ = _ := by
        have hdisj : Disjoint (A ×ˢ A) (A ×ˢ Aᶜ) :=
          Set.disjoint_left.2 fun _ hz hz' => hz'.2 hz.2
        rw [← union_compl_self A, Set.prod_union]
        exact setIntegral_union hdisj (hA.prod hA.compl) hleft.integrableOn hleft.integrableOn
  -- Swapping the coordinates negates the increment and exchanges the weights.
  have hswap :
      (∫ z in A ×ˢ A, right z ∂(μ.map Prod.swap)) = -(∫ z in A ×ˢ A, left z ∂μ) := by
    rw [setIntegral_map (f := right) (μ := μ) (hA.prod hA)
      (hdf.mul (hg.comp measurable_snd)).aestronglyMeasurable measurable_swap.aemeasurable,
      preimage_swap_prod, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with z
    change (f z.1 - f z.2) * g z.1 = -((f z.2 - f z.1) * g z.1)
    ring
  have hdiff :
      (∫ z in A ×ˢ A, df z * (g z.2 - g z.1) ∂μ) =
        (∫ z in A ×ˢ A, right z ∂μ) - ∫ z in A ×ˢ A, left z ∂μ := by
    rw [← integral_sub' (hright.integrableOn (s := A ×ˢ A)) hleft.integrableOn]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_sub (df z) (g z.2) (g z.1))
  change _ = -(1 / 2 : ℝ) * (∫ z in A ×ˢ A, df z * (g z.2 - g z.1) ∂μ) +
    (1 / 2 : ℝ) * ((∫ z in A ×ˢ A, right z ∂μ) -
      ∫ z in A ×ˢ A, right z ∂(μ.map Prod.swap)) +
    ∫ z in A ×ˢ Aᶜ, left z ∂μ
  rw [hsplit, hswap, hdiff]
  ring
