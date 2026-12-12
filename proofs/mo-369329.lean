import OMAStatements.S_mo_369329
import Mathlib.Analysis.Fourier.PoissonSummation

open TopologicalSpace ContinuousMap Asymptotics
open OMA.S_mo_369329

theorem OMA.solution : type_of% @OMA.S_mo_369329.main := by
  intro φ
  let f : C(ℝ, ℂ) := ⟨φ, φ.continuous⟩
  let F : ℤ → C(ℝ, ℂ) := fun n => f.comp (ContinuousMap.addRight (n : ℝ))
  have hs : Summable F := by
    apply summable_of_locally_summable_norm
    intro K
    have hb : (1 : ℝ) < 2 := by norm_num
    exact summable_of_isBigO (Real.summable_abs_int_rpow hb)
      ((isBigO_norm_restrict_cocompact f (zero_lt_one.trans hb)
        (φ.isBigO_cocompact_rpow (-2)) K).comp_tendsto Int.tendsto_coe_cofinite)
  have he (x : ℝ) : periodize φ x = (∑' n, F n) x := by
    rw [← (ContinuousMap.hasSum_apply hs.hasSum x).tsum_eq]
    unfold periodize
    rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ => φ (x - (n : ℝ)))]
    simp [F, f]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [← (Equiv.neg ℤ).summable_iff]
    simpa [Function.comp_def, F, f] using
      (ContinuousMap.hasSum_apply hs.hasSum x).summable.norm
  · intro x
    unfold periodize
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ => φ (x + 1 - (n : ℝ)))]
    simp
  · rw [show periodize φ = ⇑(∑' n, F n) from funext he]
    exact (∑' n, F n).continuous
