import OMAStatements.S_mo_435725
import Mathlib

open OMA.S_mo_435725

theorem OMA.solution : type_of% @OMA.S_mo_435725.main := by
  intro V hfin D hD p hp U u v hgap σ hU
  have bound : ∀ w : V, D w (σ w) - p w - p (σ w) ≤ U - 2 * (∑ x, p x) := by
    intro w
    let r : V → ℝ := fun x => D x (σ x) - p x - p (σ x)
    have hr : ∀ x ∈ (Finset.univ : Finset V), 0 ≤ r x := by
      intro x _
      change 0 ≤ D x (σ x) - p x - p (σ x)
      linarith [hp x (σ x)]
    have hw : r w ≤ ∑ x, r x := Finset.single_le_sum hr (Finset.mem_univ w)
    have hsum : (∑ x, r x) = (∑ x, D x (σ x)) - 2 * (∑ x, p x) := by
      change (∑ x, (D x (σ x) - p x - p (σ x))) = (∑ x, D x (σ x)) - 2 * (∑ x, p x)
      have hpσ : (∑ x, p (σ x)) = ∑ x, p x := Equiv.sum_comp σ p
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hpσ]
      ring
    change r w ≤ U - 2 * (∑ x, p x)
    linarith
  constructor
  · intro huv
    have hbu := bound u
    rw [huv] at hbu
    linarith [hgap]
  · intro hvu
    have hbv := bound v
    rw [hvu, hD v u] at hbv
    linarith [hgap]
