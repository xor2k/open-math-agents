import OMAStatements.S_mo_144257

open MeasureTheory OMA.S_mo_144257

theorem OMA.solution : type_of% @OMA.S_mo_144257.main := by
  intro μ ν p hp
  have hp₀ : 0 ≤ p := by linarith
  let moment (x : ℝ) : ENNReal := ENNReal.ofReal ((2 * |x|) ^ p)
  have hmoment : Measurable moment := by
    apply ENNReal.measurable_ofReal.comp
    exact (Real.continuous_rpow_const hp₀).measurable.comp (by fun_prop)
  have hcost (x y : ℝ) : ENNReal.ofReal (|x - y| ^ p) ≤ moment x + moment y := by
    have htriangle : |x - y| ≤ |x| + |y| := by
      simpa [sub_eq_add_neg] using abs_add_le x (-y)
    have hmax : |x - y| ≤ 2 * max |x| |y| := by
      linarith [le_max_left |x| |y|, le_max_right |x| |y|]
    calc
      ENNReal.ofReal (|x - y| ^ p) ≤ ENNReal.ofReal ((2 * max |x| |y|) ^ p) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg (x - y)) hmax hp₀)
      _ ≤ moment x + moment y := by
        rcases le_total |x| |y| with hxy | hyx
        · rw [max_eq_right hxy]
          exact le_add_self
        · rw [max_eq_left hyx]
          exact le_self_add
  refine iSup_le fun f => iSup_le fun hf => ?_
  obtain ⟨_, _, hfst, hsnd, _⟩ := hf
  have hmoment_fst : Measurable (fun z : ℝ × ℝ => moment z.1) :=
    hmoment.comp measurable_fst
  change (∫⁻ z, ENNReal.ofReal (|z.1 - z.2| ^ p) ∂joint f) ≤
    (∫⁻ x, moment x ∂law μ) + (∫⁻ y, moment y ∂law ν)
  calc
    _ ≤ ∫⁻ z, moment z.1 + moment z.2 ∂joint f :=
      lintegral_mono fun z => hcost z.1 z.2
    _ = (∫⁻ x, moment x ∂law μ) + (∫⁻ y, moment y ∂law ν) := by
      rw [lintegral_add_left hmoment_fst,
        ← lintegral_map hmoment measurable_fst, ← lintegral_map hmoment measurable_snd,
        hfst, hsnd]
