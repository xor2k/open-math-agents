import OMAStatements.S_mo_339089
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

open SeparationQuotient

theorem OMA.solution : type_of% @OMA.S_mo_339089.main := by
  intro E _ _
  refine ⟨fun _ => rfl, fun _ => norm_eq_zero, ?_, isClosed_eq continuous_norm continuous_const, ?_⟩
  · intro x y
    rw [mk_eq_mk, Metric.inseparable_iff, dist_eq_norm]
  · intro F _ _ f C _ hf
    let T := f.mkContinuous C hf
    let g := liftCLM T (fun _ _ h => (h.map T.continuous).eq)
    refine ⟨g.toLinearMap, ⟨fun _ => rfl, ?_⟩, ?_⟩
    · intro q
      obtain ⟨x, rfl⟩ := surjective_mk q
      exact hf x
    · intro u hu
      apply LinearMap.ext
      intro q
      obtain ⟨x, rfl⟩ := surjective_mk q
      exact hu.1 x
