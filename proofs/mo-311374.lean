import OMAStatements.S_mo_311374

open Set MeasureTheory OMA.S_mo_311374

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem piDivSix_not_integerDirection (m n : ℤ)
    (hc : Real.Angle.cos ((Real.pi / 6 : ℝ) : Direction) =
      (m : ℝ) / vectorLength m n)
    (hs : Real.Angle.sin ((Real.pi / 6 : ℝ) : Direction) =
      (n : ℝ) / vectorLength m n) : False := by
  change Real.Angle.cos ((Real.pi / 6 : ℝ) : Real.Angle) = _ at hc
  change Real.Angle.sin ((Real.pi / 6 : ℝ) : Real.Angle) = _ at hs
  rw [Real.Angle.cos_coe, Real.cos_pi_div_six] at hc
  rw [Real.Angle.sin_coe, Real.sin_pi_div_six] at hs
  have hn : (n : ℝ) ≠ 0 := by
    intro h
    norm_num [h] at hs
  have hlen : vectorLength m n ≠ 0 := by
    intro h
    norm_num [h] at hs
  have hirr : Irrational (Real.sqrt 3) := by
    norm_num
  apply hirr
  refine ⟨(m : ℚ) / (n : ℚ), ?_⟩
  push_cast
  apply (div_eq_iff hn).2
  have hm := (eq_div_iff hlen).1 hc
  have hn' := (eq_div_iff hlen).1 hs
  rw [← hn', ← hm]
  ring

/-- Lebesgue measure on the offset fiber at angle `π / 6` is invariant under
translations and is supported at a direction with irrational cotangent. -/
theorem OMA.solution : type_of% @OMA.S_mo_311374.main := by
  let θ : Direction := ((Real.pi / 6 : ℝ) : Direction)
  let μ : Measure Cylinder := (volume : Measure ℝ).map (embedOffset θ)
  let fiber : Set Cylinder := ({θ} : Set Direction) ×ˢ (univ : Set ℝ)
  have he (α : Direction) : Measurable (embedOffset α) :=
    measurable_const.prodMk measurable_id
  have hfiber : MeasurableSet fiber := (measurableSet_singleton θ).prod MeasurableSet.univ
  have hpre : embedOffset θ ⁻¹' fiber = univ :=
    mk_preimage_prod_right (mem_singleton θ)
  have hcos : Continuous (fun q : Cylinder => Real.Angle.cos q.1) :=
    Real.Angle.continuous_cos.comp continuous_fst
  have hsin : Continuous (fun q : Cylinder => Real.Angle.sin q.1) :=
    Real.Angle.continuous_sin.comp continuous_fst
  refine ⟨μ, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fiberᶜ, hfiber.compl, ?_, ?_⟩
    · rw [Measure.map_apply (he θ) hfiber.compl, preimage_compl, hpre, compl_univ,
        measure_empty]
    · have hangle : volume ({θ} : Set Direction) = 0 := by
        rw [← Metric.closedBall_zero, AddCircle.volume_closedBall]
        simp [Real.pi_pos.le]
      rw [compl_compl, Measure.volume_eq_prod, Measure.prod_prod, hangle, zero_mul]
  · intro x y
    have hp : MeasurableSet (pencil x y) :=
      (isClosed_eq continuous_snd ((continuous_const.mul hcos).add
        (continuous_const.mul hsin))).measurableSet
    rw [Measure.map_apply (he θ) hp]
    change volume ({x * Real.Angle.cos θ + y * Real.Angle.sin θ} : Set ℝ) = 0
    exact measure_singleton _
  · intro K hK
    rw [Measure.map_apply (he θ) hK.isClosed.measurableSet]
    have hsub : embedOffset θ ⁻¹' K ⊆ Prod.snd '' K :=
      fun t ht => ⟨embedOffset θ t, ht, rfl⟩
    exact (measure_mono hsub).trans_lt ((hK.image continuous_snd).measure_lt_top)
  · intro m n
    have ht : Measurable (translate m n) :=
      (continuous_fst.prodMk ((continuous_snd.add (continuous_const.mul hcos)).add
        (continuous_const.mul hsin))).measurable
    let a : ℝ := (m : ℝ) * Real.Angle.cos θ + (n : ℝ) * Real.Angle.sin θ
    have hcomp : translate m n ∘ embedOffset θ = embedOffset θ ∘ (fun t => t + a) := by
      funext t
      simp [S_mo_311374.translate, embedOffset, a, add_assoc]
    have hadd := measurePreserving_add_right (volume : Measure ℝ) a
    change ((volume : Measure ℝ).map (embedOffset θ)).map (translate m n) = _
    rw [Measure.map_map ht (he θ), hcomp, ← Measure.map_map (he θ) hadd.measurable,
      hadd.map_eq]
  · rintro ⟨m, n, α, f, hα, hsum⟩
    have hne (i : ℕ) : α i ≠ θ := by
      intro hi
      have ⟨_, hc, hs, _⟩ := hα i
      rw [hi] at hc hs
      exact piDivSix_not_integerDirection (m i) (n i) hc hs
    have hz : μ fiber = 0 := by
      rw [hsum, Measure.sum_apply _ hfiber]
      have hzero (i : ℕ) :
          ((volume.withDensity (fun t => ENNReal.ofReal (f i t))).map
            (embedOffset (α i))) fiber = 0 := by
        have hpre' : embedOffset (α i) ⁻¹' fiber = ∅ :=
          mk_preimage_prod_right_eq_empty (hne i)
        rw [Measure.map_apply (he (α i)) hfiber, hpre', measure_empty]
      simp [hzero]
    rw [Measure.map_apply (he θ) hfiber, hpre, Real.volume_univ] at hz
    exact ENNReal.top_ne_zero hz
