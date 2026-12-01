import OMAStatements.S_mo_352928

open MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_352928.main := by
  classical
  intro ι f
  constructor
  · rintro ⟨s, hs, ⟨x, hx⟩, hinv⟩
    let t := hs.toFinset
    have ht : (t : Set (AddCircle (1 : ℝ))) = s := hs.coe_toFinset
    have hxt : x ∈ t := by simpa only [← Finset.mem_coe, ht] using hx
    have hcard : (t.card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast Finset.card_ne_zero_of_mem hxt
    have hcard_top : (t.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    let μ := (t.card : ℝ≥0∞)⁻¹ • ∑ y ∈ t, Measure.dirac y
    refine ⟨μ, ⟨?_⟩, ?_, x, ?_⟩
    · change ((t.card : ℝ≥0∞)⁻¹ • ∑ y ∈ t, Measure.dirac y) Set.univ = 1
      rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
      simpa using ENNReal.inv_mul_cancel hcard hcard_top
    · intro i
      have hmeas : Measurable (f i) := (f i).continuous.measurable
      have himage : t.image (f i) = t := by
        apply Finset.coe_injective
        simpa only [Finset.coe_image, ht] using hinv i
      dsimp only [μ]
      rw [Measure.map_smul, Measure.map_finset_sum hmeas.aemeasurable]
      simp_rw [Measure.map_dirac' hmeas]
      congr 1
      calc
        (∑ y ∈ t, Measure.dirac (f i y)) = ∑ y ∈ t.image (f i), Measure.dirac y :=
          (Finset.sum_image (f i).injective.injOn).symm
        _ = ∑ y ∈ t, Measure.dirac y := by rw [himage]
    · change 0 < ((t.card : ℝ≥0∞)⁻¹ • ∑ y ∈ t, Measure.dirac y) {x}
      rw [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
      have hle : Measure.dirac x {x} ≤ ∑ y ∈ t, Measure.dirac y {x} :=
        Finset.single_le_sum (f := fun y => Measure.dirac y {x}) (fun _ _ => zero_le) hxt
      rw [Measure.dirac_apply_of_mem (Set.mem_singleton x)] at hle
      exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.inv_pos.mpr hcard_top, zero_lt_one.trans_le hle⟩
  · rintro ⟨μ, hprob, hinv, x, hx⟩
    let s := {y | μ {y} = μ {x}}
    have hs : s.Finite := by
      by_contra h
      have htop : μ s = ∞ :=
        (show s.Infinite from h).meas_eq_top
          ⟨μ {x}, hx.ne', fun y (hy : μ {y} = μ {x}) => hy.ge⟩
      exact measure_ne_top μ s htop
    have hmass (i : ι) (y : AddCircle (1 : ℝ)) : μ {f i y} = μ {y} := by
      have hpre : (f i) ⁻¹' {f i y} = {y} := by
        rw [← Set.image_singleton, Set.preimage_image_eq _ (f i).injective]
      calc
        μ {f i y} = Measure.map (f i) μ {f i y} := by rw [hinv i]
        _ = μ {y} := by
          rw [Measure.map_apply (f i).continuous.measurable (MeasurableSet.singleton _), hpre]
    refine ⟨s, hs, ⟨x, rfl⟩, fun i => Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact (hmass i y).trans hy
    · intro y hy
      obtain ⟨z, rfl⟩ := (f i).surjective y
      exact ⟨z, (hmass i z).symm.trans hy, rfl⟩
