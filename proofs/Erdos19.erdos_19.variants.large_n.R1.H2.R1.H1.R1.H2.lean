import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1
import Mathlib

/-! A pair count for the neighbors of a two-point block in a pairwise balanced design. -/

open Finset

theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1.H2 := by
  classical
  intro n K hcard hunique S hsub hdeg A hAS hAcard
  let neighbors := (S.erase A).filter fun B => (A ∩ B).Nonempty
  have mem_neighbors {B : Finset (Fin n)} (hB : B ∈ neighbors) :
      B ∈ K ∧ B ≠ A ∧ (A ∩ B).Nonempty := by
    obtain ⟨hB, hmeet⟩ := mem_filter.mp hB
    obtain ⟨hne, hBS⟩ := mem_erase.mp hB
    exact ⟨hsub hBS, hne, hmeet⟩
  have pair_unique {i j : Fin n} {B C : Finset (Fin n)} (hij : i ≠ j)
      (hBK : B ∈ K) (hCK : C ∈ K) (hiB : i ∈ B) (hjB : j ∈ B)
      (hiC : i ∈ C) (hjC : j ∈ C) : B = C := by
    obtain ⟨D, _, hD⟩ := hunique i j hij
    exact (hD B ⟨hBK, hiB, hjB⟩).trans (hD C ⟨hCK, hiC, hjC⟩).symm
  have inter_card {B : Finset (Fin n)} (hB : B ∈ neighbors) : (A ∩ B).card = 1 := by
    obtain ⟨hBK, hBA, hmeet⟩ := mem_neighbors hB
    refine le_antisymm (card_le_one.mpr ?_) (card_pos.mpr hmeet)
    intro i hi j hj
    by_contra hij
    obtain ⟨hiA, hiB⟩ := mem_inter.mp hi
    obtain ⟨hjA, hjB⟩ := mem_inter.mp hj
    exact hBA (pair_unique hij hBK (hsub hAS) hiB hjB hiA hjA)
  let pairs (B : Finset (Fin n)) := (A ∩ B) ×ˢ (B \ A)
  have pairs_disjoint : (neighbors : Set (Finset (Fin n))).PairwiseDisjoint pairs := by
    intro B hB C hC hBC
    refine Finset.disjoint_left.mpr ?_
    intro p hpB hpC
    obtain ⟨hpAB, hpBA⟩ := mem_product.mp hpB
    obtain ⟨hpAC, hpCA⟩ := mem_product.mp hpC
    have hp : p.1 ≠ p.2 := by
      intro he
      exact (mem_sdiff.mp hpBA).2 (he ▸ (mem_inter.mp hpAB).1)
    exact hBC (pair_unique hp (mem_neighbors hB).1 (mem_neighbors hC).1
      (mem_inter.mp hpAB).2 (mem_sdiff.mp hpBA).1
      (mem_inter.mp hpAC).2 (mem_sdiff.mp hpCA).1)
  have pairs_subset : neighbors.biUnion pairs ⊆ A ×ˢ ((univ : Finset (Fin n)) \ A) := by
    intro p hp
    obtain ⟨B, _, hpB⟩ := mem_biUnion.mp hp
    obtain ⟨hpAB, hpBA⟩ := mem_product.mp hpB
    exact mem_product.mpr ⟨(mem_inter.mp hpAB).1,
      mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hpBA).2⟩⟩
  have pair_budget : (∑ B ∈ neighbors, (pairs B).card) ≤ 2 * (n - 2) := calc
    _ = (neighbors.biUnion pairs).card := (card_biUnion pairs_disjoint).symm
    _ ≤ (A ×ˢ ((univ : Finset (Fin n)) \ A)).card := card_le_card pairs_subset
    _ = 2 * (n - 2) := by
      rw [card_product, card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, hAcard]
  have pair_cost {B : Finset (Fin n)} (hB : B ∈ neighbors) :
      2 ≤ (pairs B).card + (if B.card = 2 then 1 else 0) := by
    have hBcard := hcard B (mem_neighbors hB).1
    dsimp [pairs]
    rw [card_product, card_sdiff, inter_card hB, one_mul]
    split <;> omega
  have cost_bound : neighbors.card * 2 ≤
      (∑ B ∈ neighbors, (pairs B).card) + (neighbors.filter fun B => B.card = 2).card := by
    simpa only [sum_const, Nat.nsmul_eq_mul, sum_add_distrib, card_filter] using
      sum_le_sum (s := neighbors) (fun _ hB => pair_cost hB)
  have degree_bound : n ≤ neighbors.card := hdeg A hAS
  have ambient_card : 2 ≤ n := by
    simpa only [hAcard, Fintype.card_fin] using card_le_univ A
  have two_neighbors : 2 ≤ (neighbors.filter fun B => B.card = 2).card := by omega
  simpa only [neighbors, filter_filter] using two_neighbors
