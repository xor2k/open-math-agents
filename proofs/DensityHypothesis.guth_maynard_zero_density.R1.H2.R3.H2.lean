import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3
import Mathlib

/-!
At height two, lowering the left boundary enlarges the rectangle, so the sum of
zero multiplicities can only increase.
-/

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3.H2 := by
  -- adapted from `count_mono` in DensityHypothesis.guth_maynard_zero_density.R1.H2.R3.lean
  intro σ hσ _
  let narrow := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2}
  let wide := {z : ℂ | 4 / 5 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2}
  let multiplicity := analyticOrderNatAt riemannZeta
  have hSubset : narrow ⊆ wide := fun _ hz => ⟨hσ.trans hz.1, hz.2⟩
  -- adapted from `finite_zero_support` in DensityHypothesis.guth_maynard_zero_density.R1.H2.R3.lean
  have hWide : (wide ∩ Function.support multiplicity).Finite :=
    (DensityHypothesis.zetaZeroSet_finite (4 / 5) 2).subset fun z hz => by
      have hZero : riemannZeta z = 0 := by
        by_contra hn
        exact hz.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)
      exact ⟨hz.1.1, hz.1.2.1, hz.1.2.2.1, hz.1.2.2.2, hZero⟩
  have hSupport : narrow ∩ Function.support multiplicity ⊆ wide ∩ Function.support multiplicity :=
    fun _ hz => ⟨hSubset hz.1, hz.2⟩
  have hNarrow := hWide.subset hSupport
  change (∑ᶠ z ∈ narrow, multiplicity z) ≤ ∑ᶠ z ∈ wide, multiplicity z
  rw [finsum_mem_eq_sum _ hNarrow, finsum_mem_eq_sum _ hWide]
  exact Finset.sum_le_sum_of_subset (Set.Finite.toFinset_mono hSupport)
