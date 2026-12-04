import OMAStatements.S_mo_342173
open OMA.S_mo_342173
open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342173.main) := by
  classical
  intro h
  let μ : Measure ℝ := Measure.dirac 0
  let m : Measure ℝ := μ + Measure.dirac 1
  let : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hm : μ ≪ m := by
    intro s hs
    have hh : μ s + Measure.dirac (1 : ℝ) s = 0 := by
      simpa [m, Measure.add_apply] using hs
    exact (add_eq_zero.mp hh).1
  let f : Fin 2 → ℝ × ℝ → ℝ := fun _ _ => 1
  let g : Fin 2 → Fin 2 → ℝ × ℝ → ℝ := fun i j _ =>
    if i = 0 ∧ j = 0 then 1 else 0
  have hf : ∀ i, Measurable (f i) ∧ ∀ z, 0 ≤ f i z := by
    intro i
    exact ⟨measurable_const, by simp [f]⟩
  have hg : ∀ i j, Measurable (g i j) ∧ ∀ z, 0 ≤ g i j z := by
    intro i j
    refine ⟨measurable_const, ?_⟩
    intro z
    dsimp [g]
    split <;> norm_num
  obtain ⟨F, hF⟩ := h ℝ m μ hm f g hf hg
  let s : Set ℝ := {1}
  let v : Fin 2 → ℝ → ℝ := fun i _ => if i = 0 then 0 else 1
  let w : Fin 2 → ℝ → ℝ := fun i =>
    if i = 0 then s.indicator (fun _ => 1) else fun _ => 1
  have he (i : Fin 2) : w i =ᵐ[μ] v i := by
    change ∀ᵐ x ∂Measure.dirac (0 : ℝ), w i x = v i x
    have hwm : Measurable (w i) := by
      by_cases hi : i = 0
      · simpa [w, hi, s] using (measurable_const (a := (1 : ℝ))).indicator
          (measurableSet_singleton (1 : ℝ))
      · simp [w, hi]
    have hvm : Measurable (v i) := measurable_const
    rw [ae_dirac_iff (measurableSet_eq_fun hwm hvm)]
    by_cases hi : i = 0 <;> norm_num [w, v, s, hi, Set.indicator_of_notMem]
  have hv (i : Fin 2) : MemLp (v i) 2 μ := by
    exact memLp_const _
  have hw (i : Fin 2) : MemLp (w i) 2 μ :=
    (memLp_congr_ae (he i)).mpr (hv i)
  have hvsum : ∀ᵐ x ∂μ, v 0 x + v 1 x = 1 := by
    filter_upwards with x
    norm_num [v]
  have hwsum : ∀ᵐ x ∂μ, w 0 x + w 1 x = 1 := by
    filter_upwards [he 0, he 1, hvsum] with x h0 h1 hx
    rw [h0, h1, hx]
  have hEq : (fun i => (hw i).toLp (w i)) = fun i => (hv i).toLp (v i) := by
    funext i
    exact MemLp.toLp_congr (hw i) (hv i) (he i)
  have heq : value m f g w = value m f g v := by
    rw [← hF w hw hwsum, ← hF v hv hvsum, hEq]
  have hzero : value m f g v = 0 := by
    norm_num [value, Fin.sum_univ_two, f, g, v]
  have hfun (z : ℝ × ℝ) :
      min (s.indicator (fun _ => (1 : ℝ)) z.1)
          (s.indicator (fun _ => (1 : ℝ)) z.2) =
        (s ×ˢ s).indicator (fun _ => (1 : ℝ)) z := by
    by_cases h1 : z.1 ∈ s <;> by_cases h2 : z.2 ∈ s <;>
      simp [Set.indicator, Set.mem_prod, h1, h2]
  have hvalue : value m f g w = 1 := by
    simp [value, Fin.sum_univ_two, f, g, w, hfun]
    rw [integral_indicator ((measurableSet_singleton (1 : ℝ)).prod
      (measurableSet_singleton (1 : ℝ))), setIntegral_const]
    rw [Measure.real, Measure.prod_prod]
    norm_num [m, μ, s, Measure.add_apply, Measure.dirac_apply]
  linarith
