import OMAStatements.S_mo_442863
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_442863.main := by
  intro n μ ν₁ ν₂ h₁ h₂ hdiv f g hf hc hu
  have close := Metric.tendstoUniformly_iff.mp hu 1 zero_lt_one
  obtain ⟨m, hm⟩ := close.exists
  have conv (ν : Measure (Fin n → ℝ)) [IsFiniteMeasure ν] :
      Tendsto (fun k => ∫ x, f k x ∂ν) atTop (𝓝 (∫ x, g x ∂ν)) := by
    have hi : Integrable (f m) ν :=
      (hf m).continuous.integrable_of_hasCompactSupport (hc m)
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f m x‖ + 2)
      (Eventually.of_forall fun k => (hf k).continuous.aestronglyMeasurable)
      ?_ (hi.norm.add (integrable_const _)) (Eventually.of_forall hu.tendsto_at)
    filter_upwards [close] with k hk
    refine Eventually.of_forall fun x => ?_
    have ht := dist_triangle (f k x) (g x) (f m x)
    rw [dist_comm (f k x) (g x)] at ht
    linarith [hk x, hm x, norm_sub_norm_le (f k x) (f m x),
      dist_eq_norm (f k x) (f m x)]
  simp_rw [fun k => hdiv (f k) (hf k) (hc k)]
  exact (conv ν₁).sub (conv ν₂)
