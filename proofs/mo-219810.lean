import OMAStatements.S_mo_219810

open MeasureTheory Set

/-- The pushforward of a one-point probability measure is Dirac, whereas
Lebesgue measure on the open unit interval gives every singleton mass zero. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219810.main) := by
  intro h
  have hvolume : volume (Ioo (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  obtain ⟨s, _, _, hs, _⟩ :=
    h PUnit (Measure.dirac PUnit.unit) ℝ (Ioo 0 1) isOpen_Ioo
      (isConnected_Ioo zero_lt_one) (Metric.isBounded_Ioo 0 1) (convex_Ioo 0 1)
      hvolume 0 (integrable_zero _ _ _)
  have hmass : (volume.restrict (Ioo (0 : ℝ) 1)) {s PUnit.unit} = 1 := by
    rw [← hs.map_eq, Measure.map_dirac' hs.measurable]
    exact Measure.dirac_apply_of_mem (mem_singleton _)
  rw [measure_singleton] at hmass
  exact zero_ne_one hmass
