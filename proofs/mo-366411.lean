import OMAStatements.S_mo_366411
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

open MeasureTheory Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_366411.main) := by
  intro h
  let f : ℝ → ℝ := fun x => x ^ (-(1 / 2) : ℝ)
  have hf : LocallyIntegrable f volume := by
    intro x
    have hab : x - 1 ≤ x + 1 := by linarith
    refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2)) (by norm_num))
  have hs := (h f hf).integrableOn_isCompact (k := Icc (0 : ℝ) 1) isCompact_Icc
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).mpr
    refine (hs.mono_set Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
    intro x hx
    change x ^ (-(1 / 2) : ℝ) * x ^ (-(1 / 2) : ℝ) = x⁻¹
    rw [← Real.rpow_add hx.1, show (-(1 / 2) : ℝ) + -(1 / 2) = -1 by norm_num,
      Real.rpow_neg_one]
  simpa [uIcc_of_le h01] using (intervalIntegrable_inv_iff.mp hi)
