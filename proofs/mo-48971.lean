import OMAStatements.S_mo_48971
import Mathlib

open MeasureTheory in
/-- The mixture has total mass p + (1 - p) = 1; binding is computed setwise through the lower integral against the two Dirac masses, where the kernel is Dirac again; injectivity by evaluating on the singleton {a}. -/
theorem OMA.solution : type_of% @OMA.S_mo_48971.main := by
  intro X _ _ P a b hab hP hPa hPb
  refine ⟨fun p hp0 hp1 => ⟨⟨?_⟩, ?_⟩, ?_⟩
  · unfold OMA.S_mo_48971.boundaryMix
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hp0 (by linarith)]
    simp
  · ext s hs
    have hm : Measurable (fun x => P x s) := (Measure.measurable_coe hs).comp hP
    rw [Measure.bind_apply hs hP.aemeasurable]
    unfold OMA.S_mo_48971.boundaryMix
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm, lintegral_dirac' _ hm, hPa, hPb]
    simp
  · intro p q hp0 hp1 hq0 hq1 h
    have h1 : OMA.S_mo_48971.boundaryMix a b p {a} = OMA.S_mo_48971.boundaryMix a b q {a} := by
      rw [h]
    unfold OMA.S_mo_48971.boundaryMix at h1
    have hba : b ≠ a := fun e => hab e.symm
    simp [hba] at h1
    rwa [ENNReal.ofReal_eq_ofReal_iff hp0 hq0] at h1
