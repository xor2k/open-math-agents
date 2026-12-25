import OMAStatements.S_mo_322305
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_322305.main := by
  constructor
  · intro D t t₀ k h hle hsum p hp
    have hdiff : ∑ j ∈ Finset.range (k + 1), (h t₀ j (k - j) - h t j (k - j)) = 0 := by
      have hsub := Finset.sum_tsub_distrib (Finset.range (k + 1)) (fun j hj ↦
        hle j (by rw [Finset.mem_range] at hj; omega))
      rw [hsub, hsum, Nat.sub_self]
    have hj0 := (Finset.sum_eq_zero_iff.mp hdiff) p (Finset.mem_range.mpr (by omega))
    have hple := hle p hp
    omega
  · intro D _ _ h hlc t t₀ p q
    exact (hlc p q).apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ t) (Set.mem_univ t₀)
