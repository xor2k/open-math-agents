import OMAStatements.S_oeis_a362465
import Mathlib

open OMA.S_oeis_a362465

theorem OMA.solution : type_of% @OMA.S_oeis_a362465.main := by
  intro n _ _ hgap
  obtain ⟨i, hi⟩ := hgap
  have hsum : IsSignedConsecPrimeSum (n : ℤ) 2 := by
    refine ⟨i, fun j => if j.val = 0 then -1 else 1, ?_, ?_⟩
    · intro j
      by_cases hj : j.val = 0
      · exact Or.inr (if_pos hj)
      · exact Or.inl (if_neg hj)
    · rw [Fin.sum_univ_two]
      change
        (-1 : ℤ) * (prime i : ℤ) + 1 * (prime (i + 1) : ℤ) = (n : ℤ)
      have hi' : (prime (i + 1) : ℤ) = (prime i : ℤ) + (n : ℤ) := by
        exact_mod_cast hi
      rw [hi']
      ring
  let S : Set ℕ := {k : ℕ | 2 ≤ k ∧ IsSignedConsecPrimeSum (n : ℤ) k}
  have htwo : 2 ∈ S := ⟨le_rfl, hsum⟩
  have hlower : ∀ k ∈ S, 2 ≤ k := by
    intro k hk
    exact hk.1
  change sInf S = 2
  exact le_antisymm (csInf_le ⟨2, hlower⟩ htwo) (le_csInf ⟨2, htwo⟩ hlower)
