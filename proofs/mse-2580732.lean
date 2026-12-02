import OMAStatements.S_mse_2580732

open MeasureTheory Set Cardinal
open scoped ENNReal

-- The two affine copies of the Cantor set each have one third of its measure
-- (mo-402690).
private lemma volume_cantor : volume cantorSet = 0 := by
  have hL : (· / (3 : ℝ)) '' cantorSet = (fun x : ℝ => 3 * x) ⁻¹' cantorSet := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa only [Set.mem_preimage, show 3 * (a / 3) = a by ring] using ha
    · intro hx
      exact ⟨3 * x, hx, by ring⟩
  have hR : (fun x : ℝ => (2 + x) / 3) '' cantorSet =
      (fun x : ℝ => 3 * x - 2) ⁻¹' cantorSet := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa only [Set.mem_preimage, show 3 * ((2 + a) / 3) - 2 = a by ring] using ha
    · intro hx
      exact ⟨3 * x - 2, hx, by ring⟩
  have hmeasure : volume cantorSet ≤ ENNReal.ofReal (1 / 3) * volume cantorSet +
      ENNReal.ofReal (1 / 3) * volume cantorSet := by
    calc
      volume cantorSet ≤ volume ((· / (3 : ℝ)) '' cantorSet) +
          volume ((fun x : ℝ => (2 + x) / 3) '' cantorSet) := by
            conv_lhs => rw [cantorSet_eq_union_halves]
            exact measure_union_le _ _
      _ = _ := by
        rw [hL, hR, show (fun x : ℝ => 3 * x - 2) ⁻¹' cantorSet =
          (fun x : ℝ => 3 * x) ⁻¹' ((fun x : ℝ => x - 2) ⁻¹' cantorSet) by rfl]
        rw [Real.volume_preimage_mul_left (by norm_num),
          Real.volume_preimage_mul_left (by norm_num),
          (measurePreserving_sub_right (volume : Measure ℝ) (2 : ℝ)).measure_preimage
            isClosed_cantorSet.measurableSet.nullMeasurableSet]
        norm_num
  have hfinite : volume cantorSet ≠ ∞ := ne_top_of_le_ne_top
    (by simp [Real.volume_Icc]) (measure_mono cantorSet_subset_unitInterval)
  have hrfinite : ENNReal.ofReal (1 / 3) * volume cantorSet ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hrfinite, hrfinite⟩) hmeasure
  rw [ENNReal.toReal_add hrfinite hrfinite, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)] at hreal
  have hzero : (volume cantorSet).toReal = 0 := by linarith [ENNReal.toReal_nonneg (a := volume cantorSet)]
  exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right hfinite

theorem OMA.solution : type_of% @OMA.S_mse_2580732.main := by
  intro M _ _ _ hM n hn h
  obtain ⟨_, hsc, hcharts⟩ := h
  let : SecondCountableTopology M := hsc
  obtain ⟨p⟩ := hM
  obtain ⟨U, _, _, φ, hφ, hmeas⟩ := hcharts p
  obtain ⟨b, hbCount, _, hbBasis⟩ := TopologicalSpace.exists_countable_basis U
  have hBorel : #{s : Set U | MeasurableSet s} ≤ 𝔠 := by
    rw [BorelSpace.measurable_eq (α := U), hbBasis.borel_eq_generateFrom]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum
      ((le_aleph0_iff_set_countable.mpr hbCount).trans aleph0_le_continuum)

  let i : Fin n := ⟨0, hn⟩
  let e (x : cantorSet) : Fin n → ℝ := fun _ => x.val
  have he : Function.Injective e := by
    intro x y hxy
    exact Subtype.ext (congrFun hxy i)
  have hnull : volume ((fun x : Fin n → ℝ => x i) ⁻¹' cantorSet) = 0 := by
    rw [volume_pi]
    exact Measure.pi_eval_preimage_null (α := fun _ : Fin n => ℝ)
      (fun _ => volume) (i := i) volume_cantor
  let pull (s : Set cantorSet) : {t : Set U // MeasurableSet t} :=
    ⟨φ ⁻¹' (e '' s), hmeas _ (NullMeasurableSet.of_null (measure_mono_null (by
      rintro _ ⟨x, _, rfl⟩
      exact x.property) hnull))⟩
  have hpull : Function.Injective pull := by
    intro s t hst
    exact he.image_injective (hφ.2.preimage_injective (congrArg Subtype.val hst))
  have hCantor : #cantorSet = 𝔠 := by
    rw [mk_congr cantorSetEquivNatToBool, mk_arrow, lift_id, lift_id, mk_bool, mk_nat,
      two_power_aleph0]
  have hbound := (mk_le_of_injective hpull).trans hBorel
  rw [mk_set, hCantor] at hbound
  exact (cantor 𝔠).not_ge hbound
