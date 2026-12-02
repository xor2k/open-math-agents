import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1
import Mathlib

/-! Count ordered pairs of distinct points on the lines, as in
`Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R1.H2.R3.H2.R1.H1`. -/

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R1_H3_R2_H2_R1.H2 := by
  classical
  intro S A hA
  let points (L : AffineSubspace ℝ ℝ²) := S.filter (fun p => p ∈ L)
  let pairs (L : AffineSubspace ℝ ℝ²) := (points L).offDiag
  have line_eq {L : AffineSubspace ℝ ℝ²} (hL : L ∈ A)
      {p q : ℝ²} (hp : p ∈ points L) (hq : q ∈ points L) (hne : p ≠ q) :
      line[ℝ, p, q] = L := by
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hA L hL
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hne
  have hcard (L : AffineSubspace ℝ ℝ²) (hL : L ∈ A) : (pairs L).card = 12 := by
    have hset : (points L : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      ext p
      simp [points, and_comm]
    have hfour : (points L).card = 4 := by
      rw [← Set.ncard_coe_finset, hset]
      exact (hA L hL).2
    change (points L).offDiag.card = 12
    rw [Finset.offDiag_card, hfour]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro L hL M hM hne
    refine Finset.disjoint_left.mpr fun x hxL hxM => hne ?_
    obtain ⟨hpL, hqL, hpq⟩ := Finset.mem_offDiag.mp hxL
    obtain ⟨hpM, hqM, _⟩ := Finset.mem_offDiag.mp hxM
    exact (line_eq hL hpL hqL hpq).symm.trans (line_eq hM hpM hqM hpq)
  have hsub : A.biUnion pairs ⊆ S.offDiag := by
    intro x hx
    obtain ⟨L, _, hxL⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hp, hq, hpq⟩ := Finset.mem_offDiag.mp hxL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hpq⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_const_nat hcard, Finset.offDiag_card] at hle
  rw [Nat.mul_comm 12, Nat.mul_sub_one]
  exact hle
