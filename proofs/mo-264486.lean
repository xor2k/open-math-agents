import OMAStatements.S_mo_264486
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.ContinuousMap.CompactlySupported

open Filter
open scoped Topology ZeroAtInfty

theorem OMA.solution : type_of% @OMA.S_mo_264486.main := by
  intro X _
  refine ⟨?_, ?_, ?_⟩
  · intro f _ hf
    exact hf.is_zero_at_infty
  · intro f hf_cont hf_tend
    let f0 : C₀(X, ℝ) := ⟨⟨f, hf_cont⟩, hf_tend⟩
    obtain ⟨C, hC⟩ := f0.isBounded_range.subset_closedBall (0 : ℝ)
    refine ⟨C, fun x => ?_⟩
    have hx : dist (f x) 0 ≤ C := hC ⟨x, rfl⟩
    simpa [Real.dist_eq] using hx
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact tendsto_const_nhds
    · intro f hf g hg
      change Tendsto (fun x => f x + g x) (cocompact X) (𝓝 0)
      simpa only [add_zero] using hf.add hg
    · intro f hf g hg
      change Tendsto (fun x => f x * g x) (cocompact X) (𝓝 0)
      simpa only [mul_zero] using hf.mul hg
    · intro c f hf
      simpa using hf.const_smul c
    · have hS : {f : BoundedContinuousFunction X ℝ | Tendsto f (cocompact X) (𝓝 0)} =
          Set.range (ZeroAtInftyContinuousMap.toBCF : C₀(X, ℝ) → BoundedContinuousFunction X ℝ) := by
        ext f
        refine ⟨fun hf => ⟨⟨f.toContinuousMap, hf⟩, rfl⟩, ?_⟩
        rintro ⟨g, rfl⟩
        exact ZeroAtInftyContinuousMapClass.zero_at_infty g
      rw [hS]
      exact ZeroAtInftyContinuousMap.isClosed_range_toBCF
