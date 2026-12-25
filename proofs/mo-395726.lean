import OMAStatements.S_mo_395726
import Mathlib

open OMA.S_mo_395726

theorem OMA.solution : type_of% @OMA.S_mo_395726.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Riemann-Hurwitz over P^1
    intro g d R hrh hg
    refine ⟨by linarith, ⟨d + g - 1, by linarith⟩, fun hd => by linarith⟩
  · -- (2) Lifted triangulation face-edge and Euler characteristic identities
    intro V E F d R hχ hFE
    dsimp only
    exact ⟨by linear_combination d * hFE, by linear_combination d * hχ⟩
  · -- (3) Local fiber multiplicity conservation
    intro k d e he hsum
    have hge : k ≤ d := by
      calc k = ∑ _i : Fin k, (1 : ℕ) := by simp
        _ ≤ ∑ i : Fin k, e i := Finset.sum_le_sum fun i _ => he i
        _ = d := hsum
    have hadd : (∑ i : Fin k, (e i - 1)) + k = d := by
      calc (∑ i : Fin k, (e i - 1)) + k
          = (∑ i : Fin k, (e i - 1)) + ∑ _i : Fin k, (1 : ℕ) := by simp
        _ = ∑ i : Fin k, ((e i - 1) + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ i : Fin k, e i := Finset.sum_congr rfl fun i _ => by have := he i; omega
        _ = d := hsum
    refine ⟨by omega, hge, ?_⟩
    constructor
    · intro hkd i
      have hz : ∑ j : Fin k, (e j - 1) = 0 := by omega
      have hj := (Finset.sum_eq_zero_iff).mp hz i (Finset.mem_univ i)
      have := he i
      omega
    · intro hall
      rw [← hsum]
      calc k = ∑ _i : Fin k, (1 : ℕ) := by simp
        _ = ∑ i : Fin k, e i := Finset.sum_congr rfl fun i _ => (hall i).symm
  · -- (4) Closed discrete subset of a compact space is finite
    intro X _ _ S hclosed hdisc
    haveI : DiscreteTopology S := hdisc.to_subtype
    exact hclosed.isCompact.finite hdisc
