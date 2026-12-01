import OMAStatements.S_mo_390226

open Set Filter OMA.S_mo_390226
open scoped Topology

private lemma eventually_count_ne_zero {A : Set ℝ} (hA : Samplable A) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ t in atTop, count A s t ≠ 0 := by
  filter_upwards [hA s hs] with t ht
  have hpos : 0 < (pairs A s t).ncard := ht.2.ncard_pos ht.1
  unfold count
  exact_mod_cast hpos.ne'

private lemma empirical_zero (A : Set ℝ) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    empirical A s t 0 = 0 := by
  have hempty : pairs A 0 t = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro p ⟨_, _, hab, _, hgap⟩
    exact (not_lt_of_ge (sub_nonneg.mpr hab.le)) hgap
  simp [empirical, min_eq_left hs.le, count, hempty]

private lemma cdf_eq_one {A : Set ℝ} (hA : Samplable A) {s : ℝ} (hs : 0 < s)
    {F : ℝ → ℝ} (hF : ∀ x, Tendsto (fun t => empirical A s t x) atTop (𝓝 (F x)))
    {x : ℝ} (hx : s ≤ x) : F x = 1 := by
  refine tendsto_nhds_unique_of_eventuallyEq (hF x) tendsto_const_nhds ?_
  filter_upwards [eventually_count_ne_zero hA hs] with t ht
  simp [empirical, min_eq_right hx, ht]

-- Restricting the larger experiment to differences below the smaller cutoff rescales its CDF.
private lemma cdf_restrict {A : Set ℝ} (hA : Samplable A) {s r : ℝ} (hs : 0 < s) (hsr : s ≤ r)
    {F G : ℝ → ℝ}
    (hF : ∀ x, Tendsto (fun t => empirical A r t x) atTop (𝓝 (F x)))
    (hG : ∀ x, Tendsto (fun t => empirical A s t x) atTop (𝓝 (G x)))
    {x : ℝ} (hx : x ≤ s) : F x = G x * F s := by
  refine tendsto_nhds_unique_of_eventuallyEq (hF x) ((hG x).mul (hF s)) ?_
  filter_upwards [eventually_count_ne_zero hA hs] with t ht
  simpa only [empirical, min_eq_left hx, min_eq_left (hx.trans hsr), min_eq_left hsr] using
    (div_mul_div_cancel₀ (a := count A x t) (c := count A r t) ht).symm

theorem OMA.solution : type_of% @OMA.S_mo_390226.main := by
  rintro ⟨A, _, _, hA, hDensity⟩
  obtain ⟨d, ⟨_, _, F, hF, hFd⟩, _⟩ := hDensity 1 zero_lt_one
  have hzero (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : d s = 0 := by
    obtain ⟨e, ⟨_, _, G, hG, hGe⟩, _⟩ := hDensity s hs.1
    -- Above its cutoff, the smaller CDF is constant.
    have hright : HasDerivWithinAt G 0 (Ici s) s :=
      (hasDerivWithinAt_const s (Ici s) (1 : ℝ)).congr_of_mem
        (fun x hx => cdf_eq_one hA hs.1 hG hx) self_mem_Ici
    have he : e s = 0 :=
      ((hGe s).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici s)).symm.trans
        (hright.derivWithin (uniqueDiffWithinAt_Ici s))
    -- Below the same cutoff, the larger CDF inherits the zero derivative.
    have hleft : HasDerivWithinAt F 0 (Iic s) s := by
      rw [← zero_mul (F s), ← he]
      exact ((hGe s).mul_const (F s)).hasDerivWithinAt.congr_of_mem
        (fun x hx => cdf_restrict hA hs.1 hs.2.le hF hG hx) self_mem_Iic
    exact ((hFd s).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic s)).symm.trans
      (hleft.derivWithin (uniqueDiffWithinAt_Iic s))
  have hF0 : F 0 = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (hF 0) tendsto_const_nhds
      (Eventually.of_forall (empirical_zero A zero_lt_one))
  have hF1 : F 1 = 1 := cdf_eq_one hA zero_lt_one hF le_rfl
  obtain ⟨s, hs, hslope⟩ :=
    exists_hasDerivAt_eq_slope F d zero_lt_one
      (fun x _ => (hFd x).continuousAt.continuousWithinAt) (fun x _ => hFd x)
  simp [hzero s hs, hF0, hF1] at hslope
