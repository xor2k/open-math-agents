import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H2_R1
import Mathlib

/-! Count pairs with one point on a fixed two-point edge and one point outside it. -/

open Finset

theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H2_R1.H2 := by
  intro n K hcard hunique S hsub hdeg A hA hAcard
  let D := (S.erase A).filter fun B => (A ∩ B).Nonempty
  have hDK : D ⊆ K := fun _ hB => hsub (mem_of_mem_erase (mem_filter.mp hB).1)
  have hDcard : n ≤ D.card := hdeg A hA
  have eq_of_pair {i j : Fin n} {B C : Finset (Fin n)} (hij : i ≠ j)
      (hB : B ∈ K) (hC : C ∈ K) (hiB : i ∈ B) (hjB : j ∈ B)
      (hiC : i ∈ C) (hjC : j ∈ C) : B = C :=
    (hunique i j hij).unique ⟨hB, hiB, hjB⟩ ⟨hC, hiC, hjC⟩
  have hinter (B : Finset (Fin n)) (hB : B ∈ D) : (A ∩ B).card = 1 := by
    have hpos : 0 < (A ∩ B).card := card_pos.mpr (mem_filter.mp hB).2
    have hle : (A ∩ B).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      by_contra hij
      obtain ⟨hiA, hiB⟩ := mem_inter.mp hi
      obtain ⟨hjA, hjB⟩ := mem_inter.mp hj
      exact ne_of_mem_erase (mem_filter.mp hB).1
        (eq_of_pair hij (hDK hB) (hsub hA) hiB hjB hiA hjA)
    omega
  let pairs (B : Finset (Fin n)) := (A ∩ B) ×ˢ (B \ A)
  have hdisjoint : (D : Set (Finset (Fin n))).PairwiseDisjoint pairs := by
    intro B hB C hC hBC
    apply disjoint_left.mpr
    intro p hpB hpC
    obtain ⟨hiB, hjB⟩ := mem_product.mp hpB
    obtain ⟨hiC, hjC⟩ := mem_product.mp hpC
    have hij : p.1 ≠ p.2 := fun h =>
      (mem_sdiff.mp hjB).2 (h ▸ (mem_inter.mp hiB).1)
    exact hBC (eq_of_pair hij (hDK hB) (hDK hC)
      (mem_inter.mp hiB).2 (mem_sdiff.mp hjB).1
      (mem_inter.mp hiC).2 (mem_sdiff.mp hjC).1)
  have hupper : (D.biUnion pairs).card ≤ 2 * (n - 2) := by
    calc
      _ ≤ (A ×ˢ Aᶜ).card := by
        apply card_le_card
        intro p hp
        obtain ⟨B, _, hpB⟩ := mem_biUnion.mp hp
        obtain ⟨hi, hj⟩ := mem_product.mp hpB
        exact mem_product.mpr ⟨(mem_inter.mp hi).1, mem_compl.mpr (mem_sdiff.mp hj).2⟩
      _ = _ := by rw [card_product, card_compl, Fintype.card_fin, hAcard]
  -- Each further edge contributes at least two pairs, except a two-point edge, which contributes one.
  have hlower : 2 * D.card ≤ (D.biUnion pairs).card +
      (D.filter fun B => B.card = 2).card := by
    calc
      2 * D.card = ∑ B ∈ D, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ B ∈ D, ((pairs B).card + if B.card = 2 then 1 else 0) := by
        apply sum_le_sum
        intro B hB
        have hBcard : 2 ≤ B.card := hcard B (hDK hB)
        have hsplit := card_sdiff_add_card_inter B A
        rw [inter_comm B A, hinter B hB] at hsplit
        simp only [pairs, card_product, hinter B hB, one_mul]
        split <;> omega
      _ = _ := by rw [sum_add_distrib, card_biUnion hdisjoint, sum_boole, Nat.cast_id]
  have hn : 2 ≤ n := by simpa only [hAcard, Fintype.card_fin] using A.card_le_univ
  rw [← filter_filter]
  change 2 ≤ (D.filter fun B => B.card = 2).card
  omega
