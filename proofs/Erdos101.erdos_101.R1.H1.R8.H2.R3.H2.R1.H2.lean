import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R3_H2_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R3_H2_R1
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R3_H2_R1.H2 := by
  classical
  unfold H2
  intro P d m t hP havg
  by_cases ht : t ≤ 0
  · refine ⟨1, one_ne_zero, ?_, ?_⟩
    · simp only [MvPolynomial.totalDegree_one, Nat.zero_le]
    · exact ht.trans (Nat.cast_nonneg _)
  · let closure (u : Fin m → ↥P) :=
      P.filter (fun p => ∀ F : MvPolynomial (Fin 2) ℝ, F.totalDegree ≤ d →
        (∀ i, MvPolynomial.eval (fun j => (u i).val j) F = 0) →
        MvPolynomial.eval (fun j => p j) F = 0)
    let weight (u : Fin m → ↥P) : ℝ :=
      if ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ d ∧
        ∀ i, MvPolynomial.eval (fun j => (u i).val j) G = 0
      then ((closure u).card : ℝ)
      else 0
    change t * (P.card : ℝ) ^ m ≤ (∑ u : Fin m → ↥P, weight u) at havg
    by_contra hnone
    have hweight (u : Fin m → ↥P) : weight u < t := by
      dsimp only [weight]
      split_ifs with hu
      · obtain ⟨G, hG, hdeg, hvanish⟩ := hu
        have hsubset :
            closure u ⊆ P.filter (fun p => MvPolynomial.eval (fun j => p j) G = 0) := by
          intro p hp
          simp only [closure, Finset.mem_filter] at hp
          exact Finset.mem_filter.mpr ⟨hp.1, hp.2 G hdeg hvanish⟩
        have hzeros :
            ((P.filter (fun p => MvPolynomial.eval (fun j => p j) G = 0)).card : ℝ) < t :=
          lt_of_not_ge (fun h => hnone ⟨G, hG, hdeg, h⟩)
        refine lt_of_le_of_lt ?_ hzeros
        exact_mod_cast Finset.card_le_card hsubset
      · exact lt_of_not_ge ht
    have hne : (Finset.univ : Finset (Fin m → ↥P)).Nonempty := by
      obtain ⟨p, hp⟩ := hP
      exact ⟨fun _ => ⟨p, hp⟩, Finset.mem_univ _⟩
    have hsum : (∑ u : Fin m → ↥P, weight u) < (∑ _u : Fin m → ↥P, t) :=
      Finset.sum_lt_sum_of_nonempty hne (fun u _ => hweight u)
    have hconst : (∑ _u : Fin m → ↥P, t) = t * (P.card : ℝ) ^ m := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
        Fintype.card_coe, Fintype.card_fin, Nat.cast_pow, mul_comm]
    rw [hconst] at hsum
    exact (not_lt_of_ge havg) hsum
