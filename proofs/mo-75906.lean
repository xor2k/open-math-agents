import OMAStatements.S_mo_75906

open MeasureTheory Finset Set OMA.S_mo_75906
open scoped ENNReal NNReal

theorem OMA.solution : type_of% @OMA.S_mo_75906.main := by
  classical
  intro X _ μ m B hB a C hC
  have hcover (x : X) (hx : x ∈ C) : cover B a C ≤ density B a x := by
    unfold cover density
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : C ⊆ B j
    · simp [hj, hj hx]
    · simp [hj]
  have hd : Measurable (density B a) := by
    unfold density
    exact Finset.measurable_fun_sum _ fun j _ => measurable_const.indicator (hB j)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    by_cases hz : density B a x = 0
    · simp [hz]
    · exact (div_le_one₀ (pos_of_ne_zero hz)).2 (hcover x hx)
  · intro A hA
    have hsum : (fun x => (density B a x : ℝ≥0∞)) =
        fun x => ∑ j, (B j).indicator (fun _ => (a j : ℝ≥0∞)) x := by
      funext x
      rw [density, ENNReal.ofNNReal_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : x ∈ B j <;> simp [hj]
    rw [withDensity_apply _ hA, hsum,
      lintegral_finsetSum _ (fun j _ => measurable_const.indicator (hB j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_indicator_const (hB j), Measure.restrict_apply (hB j), inter_comm]
  · intro A hA
    have hg : Measurable (fun x => cover B a C / density B a x) :=
      measurable_const.div hd
    have hde : Measurable (fun x => (density B a x : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp hd
    have hge : Measurable (fun x => ((cover B a C / density B a x : ℝ≥0) : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp hg
    rw [setLIntegral_withDensity_eq_setLIntegral_mul μ hde hge (hA.inter hC),
      ← setLIntegral_const]
    refine setLIntegral_congr_fun (hA.inter hC) fun x hx => ?_
    change (density B a x : ℝ≥0∞) * ((cover B a C / density B a x : ℝ≥0) : ℝ≥0∞) =
      (cover B a C : ℝ≥0∞)
    rw [← ENNReal.coe_mul]
    by_cases hz : density B a x = 0
    · have hc : cover B a C = 0 := le_antisymm (hz ▸ hcover x hx.2) bot_le
      simp [hz, hc]
    · rw [mul_comm, div_mul_cancel₀ _ hz]
