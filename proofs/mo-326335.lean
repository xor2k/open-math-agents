import OMAStatements.S_mo_326335
import Mathlib

open OMA.S_mo_326335
theorem OMA.solution : type_of% @OMA.S_mo_326335.main := by
  show ∀ (J : ℕ) (z τ : ℂ), 0 < τ.im →
    truncated J z τ = truncated 0 z τ + correction J z τ ∧
    truncated J z τ + truncated J (-z) τ - 1 -
        (correction J z τ + correction J (-z) τ) = jacobiTheta₂ z τ
  intro J z τ hτ
  have hS : ∀ w : ℂ, Summable (jacobiTheta₂_term · w τ) :=
    fun w => (summable_jacobiTheta₂_term_iff w τ).mpr hτ
  have key : ∀ (J : ℕ) (w : ℂ), truncated J w τ = truncated 0 w τ + correction J w τ := by
    intro J w
    have hs : Summable (fun n : ℕ => jacobiTheta₂_term ((n : ℤ) - J) w τ) :=
      (hS w).comp_injective (i := fun n : ℕ => (n : ℤ) - J) (fun a b h => by simp only at h; omega)
    unfold truncated correction
    rw [← hs.sum_add_tsum_nat_add J, add_comm]
    congr 1
    apply tsum_congr; intro n; congr 1; push_cast; ring
  refine ⟨key J z, ?_⟩
  rw [key J z, key J (-z)]
  have hneg : ∀ n : ℤ, jacobiTheta₂_term n (-z) τ = jacobiTheta₂_term (-n) z τ := by
    intro n; unfold jacobiTheta₂_term; congr 1; push_cast; ring
  have h1 : Summable (fun n : ℕ => jacobiTheta₂_term (n : ℤ) z τ) :=
    (hS z).comp_injective (i := fun n : ℕ => (n : ℤ)) Nat.cast_injective
  have h2 : Summable (fun n : ℕ => jacobiTheta₂_term (-((n : ℤ) + 1)) z τ) :=
    (hS z).comp_injective (i := fun n : ℕ => -((n : ℤ) + 1)) (fun a b h => by simp only at h; omega)
  have h3 : Summable (fun n : ℕ => jacobiTheta₂_term (n : ℤ) (-z) τ) :=
    (hS (-z)).comp_injective (i := fun n : ℕ => (n : ℤ)) Nat.cast_injective
  have e : truncated 0 (-z) τ = 1 + ∑' n : ℕ, jacobiTheta₂_term (-((n : ℤ) + 1)) z τ := by
    unfold truncated
    simp only [Nat.cast_zero, sub_zero]
    rw [h3.tsum_eq_zero_add]
    congr 1
    · rw [jacobiTheta₂_term]; simp
    · apply tsum_congr; intro n; rw [hneg]; congr 1
  rw [e, show jacobiTheta₂ z τ = _ from tsum_of_nat_of_neg_add_one h1 h2]
  have e0 : truncated 0 z τ = ∑' n : ℕ, jacobiTheta₂_term (n : ℤ) z τ := by
    unfold truncated; simp only [Nat.cast_zero, sub_zero]
  rw [e0]
  generalize ∑' n : ℕ, jacobiTheta₂_term (n : ℤ) z τ = A
  generalize ∑' n : ℕ, jacobiTheta₂_term (-((n : ℤ) + 1)) z τ = B
  generalize correction J z τ = C
  generalize correction J (-z) τ = D
  ring
