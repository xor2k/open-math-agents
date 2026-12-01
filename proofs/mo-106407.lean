import OMAStatements.S_mo_106407

open MeasureTheory OMA.S_mo_106407
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106407.main) := by
  intro h
  have hfinite : volume disk ≠ ∞ := measure_ball_ne_top
  obtain ⟨_, g, _, hg⟩ := h (fun _ => 1) (integrableOn_const hfinite)
  have htest := hg (fun _ => 1) contDiff_const
  have hzero : 0 = volume.real disk := by
    simpa only [fderiv_const_apply, zero_apply, integral_zero, one_mul,
      setIntegral_const, smul_eq_mul, mul_one] using htest
  have hpos : 0 < volume disk := Metric.measure_ball_pos volume (0 : Plane) zero_lt_one
  exact (ENNReal.toReal_pos hpos.ne' hfinite).ne' hzero.symm
