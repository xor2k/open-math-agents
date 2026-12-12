import OMAStatements.S_mo_464374

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace OMA.LorentzAux

private theorem exists_tail_pos {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℝ) (hf : ¬ (f =ᵐ[μ] 0)) :
    ∃ a : ℝ, 0 < a ∧ 0 < μ {x | a < |f x|} := by
  by_contra! h
  apply hf
  change ∀ᵐ x ∂μ, f x = 0
  rw [ae_iff]
  have hs : {x | f x ≠ 0} ⊆ ⋃ n : ℕ, {x | 1 / (n + 1 : ℝ) < |f x|} := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hx)
    exact mem_iUnion.mpr ⟨n, hn⟩
  apply le_antisymm _ bot_le
  calc
    μ {x | f x ≠ 0} ≤ μ (⋃ n : ℕ, {x | 1 / (n + 1 : ℝ) < |f x|}) :=
      measure_mono hs
    _ = 0 := measure_iUnion_null fun n => le_antisymm (h _ (by positivity)) bot_le

end OMA.LorentzAux

theorem OMA.solution : type_of% @OMA.S_mo_464374.main := by
  intro X _ μ q hq f hf
  obtain ⟨a, ha, hm⟩ := OMA.LorentzAux.exists_tail_pos μ f hf
  let m := min (μ {x | a < |f x|}) 1
  let w := min ((a / 2) ^ (q - 1)) (a ^ (q - 1))
  let C := (ENNReal.ofReal w * m) * ENNReal.ofReal (a - a / 2)
  have hmpos : 0 < m := lt_min hm zero_lt_one
  have hwpos : 0 < w :=
    lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos ha _)
  have hC : 0 < C :=
    ENNReal.mul_pos
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hwpos).ne' hmpos.ne').ne'
      (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hq' : 0 < 1 / q := one_div_pos.mpr hq
  have hD : 0 < C ^ (1 / q) := ENNReal.rpow_pos_of_nonneg hC hq'.le
  have hlim : Tendsto (fun p : ℝ => ENNReal.ofReal (p ^ (1 / q))) atTop (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp (tendsto_rpow_atTop hq')
  apply tendsto_nhds_top_mono (f := fun p : ℝ => ENNReal.ofReal (p ^ (1 / q)) * C ^ (1 / q))
  · simpa only [ENNReal.top_mul hD.ne'] using ENNReal.Tendsto.mul_const hlim
      (b := C ^ (1 / q)) (Or.inl (by simp))
  filter_upwards [eventually_ge_atTop q] with p hp
  have hp0 : 0 < p := hq.trans_le hp
  have he0 : 0 ≤ q / p := div_nonneg hq.le hp0.le
  have he1 : q / p ≤ 1 := (div_le_one hp0).mpr hp
  let g : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (t ^ (q - 1)) * (μ {x | t < |f x|}) ^ (q / p)
  have h_int : C ≤ ∫⁻ t in Ioi (0 : ℝ), g t := by
    calc
      C = ∫⁻ _ in Ioc (a / 2) a, ENNReal.ofReal w * m := by
        rw [setLIntegral_const, Real.volume_Ioc]
      _ ≤ ∫⁻ t in Ioc (a / 2) a, g t := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht0 : 0 < a / 2 := by positivity
        have hw : w ≤ t ^ (q - 1) := by
          by_cases h : 0 ≤ q - 1
          · exact (min_le_left _ _).trans (Real.rpow_le_rpow ht0.le ht.1.le h)
          · exact (min_le_right _ _).trans
              (Real.rpow_le_rpow_of_nonpos (ht0.trans ht.1) ht.2 (le_of_not_ge h))
        have hmt : m ≤ μ {x | t < |f x|} :=
          (min_le_left _ _).trans (measure_mono fun x hx => ht.2.trans_lt hx)
        have hmp : m ≤ m ^ (q / p) := by
          simpa only [ENNReal.rpow_one] using
            (ENNReal.rpow_le_rpow_of_exponent_ge (min_le_right (μ {x | a < |f x|}) 1)
              he1)
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hw)
          (hmp.trans (ENNReal.rpow_le_rpow hmt he0))
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), g t :=
        lintegral_mono_set fun t ht => (show 0 < a / 2 by positivity).trans ht.1
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h_int hq'.le)
