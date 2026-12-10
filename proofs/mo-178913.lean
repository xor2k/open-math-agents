import OMAStatements.S_mo_178913
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_178913.main := by
  intro n ι _ region f hc
  have hconv : Convex ℝ (⋂ i, region i) := convex_iInter hc
  have hnm : NullMeasurableSet (⋂ i, region i) (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    Convex.nullMeasurableSet (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) hconv
  rw [← integral_indicator₀ hnm]
  congr 1
  funext x
  have h : (∏ i, (region i).indicator (fun _ => (1 : ℝ)) x) = (⋂ i, region i).indicator (fun _ => (1 : ℝ)) x := by
    by_cases hx : x ∈ ⋂ i, region i
    · have hx' : ∀ i, x ∈ region i := Set.mem_iInter.mp hx
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem (hx' _)]
    · obtain ⟨i, hi⟩ : ∃ i, x ∉ region i := by
        simpa [Set.mem_iInter] using hx
      rw [Set.indicator_of_notMem hx]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
  rw [h]
  by_cases hx : x ∈ ⋂ i, region i
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]
