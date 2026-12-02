import OMAStatements.S_mo_369505
import Mathlib

open Polynomial

namespace OMA.S_mo_369505.Aux

lemma const_nonneg (p : ℤ[X]) (hp : p ∈ OMA.S_mo_369505.Rplus) (h : p.natDegree = 0) :
    p = C (p.coeff 0) ∧ 0 ≤ p.coeff 0 := by
  have hC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero h
  refine ⟨hC, ?_⟩
  rcases hp with h0 | h0
  · rw [h0]; simp
  · have : p.leadingCoeff = p.coeff 0 := by rw [leadingCoeff, h]
    omega

end OMA.S_mo_369505.Aux

theorem OMA.solution : type_of% @OMA.S_mo_369505.main := by
  classical
  refine ⟨fun p => if p.natDegree = 0 then (2:ℤ[X]) ^ (p.coeff 0).toNat else 0, ?_, ?_, ?_⟩
  · intro p hp
    by_cases h : p.natDegree = 0
    · simp only [h, if_true]
      right
      have : (2:ℤ[X]) = C 2 := by simp
      rw [this, ← C_pow, leadingCoeff_C]
      positivity
    · simp [h, OMA.S_mo_369505.Rplus]
  · simp
  · intro p hp
    by_cases h : p.natDegree = 0
    · obtain ⟨hC, hn⟩ := OMA.S_mo_369505.Aux.const_nonneg p hp h
      have h1 : (p + 1).natDegree = 0 := by
        have := natDegree_add_le p (1:ℤ[X])
        simp only [h, natDegree_one, max_self] at this
        omega
      have h2 : (p + 1).coeff 0 = p.coeff 0 + 1 := by simp
      simp only [h, h1, h2, if_true]
      have : (p.coeff 0 + 1).toNat = (p.coeff 0).toNat + 1 := by omega
      rw [this, pow_succ]; ring
    · have h1 : (p + 1).natDegree ≠ 0 := by
        have : (p+1).natDegree = p.natDegree := by
          apply natDegree_add_eq_left_of_natDegree_lt
          simpa using Nat.pos_of_ne_zero h
        omega
      simp [h, h1]
