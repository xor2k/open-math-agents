import OMAReductions.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H3_R1
import Mathlib

open OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H3_R1
open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R12_H2_R2_H3_R1.H1 := by
  classical
  intro S F p hp _ hF
  let G := F.filter (fun L => p ∈ L)
  let points (L : AffineSubspace ℝ ℝ²) := S.filter (fun q => q ∈ L)
  let neighbours (L : AffineSubspace ℝ ℝ²) := (points L).erase p
  let B := S.filter (fun q => p ≠ q ∧ line[ℝ, p, q] ∈ F)
  have through {L : AffineSubspace ℝ ℝ²} (hL : L ∈ G) : L ∈ F ∧ p ∈ L :=
    Finset.mem_filter.mp hL
  have rich {L : AffineSubspace ℝ ℝ²} (hL : L ∈ G) :
      ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 ∧
        ∃ a b : ℝ², L = line[ℝ, a, b] := by
    have h := hF L (through hL).1
    unfold EuclideanGeometry.linesWithPointsFor at h
    rcases h with ⟨⟨a, _, b, _, _, heq⟩, hcard⟩
    refine ⟨hcard, a, b, ?_⟩
    first | exact heq | exact heq.symm
  have span_eq {L : AffineSubspace ℝ ℝ²} {q : ℝ²}
      (hL : L ∈ G) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
    have hpL := (through hL).2
    obtain ⟨a, b, heq⟩ := (rich hL).2
    subst L
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne hpL hq hne
  have card_neighbours : ∀ L ∈ G, (neighbours L).card = 3 := by
    intro L hL
    have hpL : p ∈ points L := Finset.mem_filter.mpr ⟨hp, (through hL).2⟩
    have hset : (points L : Set ℝ²) = (L : Set ℝ²) ∩ (S : Set ℝ²) := by
      apply Set.ext
      intro q
      change q ∈ S.filter (fun x => x ∈ L) ↔ q ∈ L ∧ q ∈ S
      exact Finset.mem_filter.trans and_comm
    have hfour : (points L).card = 4 := by
      rw [← Set.ncard_coe_finset, hset]
      exact (rich hL).1
    change ((points L).erase p).card = 3
    rw [Finset.card_erase_of_mem hpL, hfour]
  have mem_neighbours {L : AffineSubspace ℝ ℝ²} {q : ℝ²} (hq : q ∈ neighbours L) :
      q ∈ S ∧ q ∈ L ∧ p ≠ q := by
    change q ∈ (points L).erase p at hq
    obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hq
    change q ∈ S.filter (fun x => x ∈ L) at hq
    exact ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2, Ne.symm hne⟩
  have hdisj : (G : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint neighbours := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨_, hqL', hpq⟩ := mem_neighbours hqL
    obtain ⟨_, hqM', _⟩ := mem_neighbours hqM
    exact hne ((span_eq hL hqL' hpq).symm.trans (span_eq hM hqM' hpq))
  have hsub : G.biUnion neighbours ⊆ B := by
    intro q hq
    obtain ⟨L, hL, hqL⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hqS, hqL', hpq⟩ := mem_neighbours hqL
    refine Finset.mem_filter.mpr ⟨hqS, hpq, ?_⟩
    rw [span_eq hL hqL' hpq]
    exact (through hL).1
  change 3 * G.card ≤ B.card
  calc
    3 * G.card = (G.biUnion neighbours).card := by
      rw [Finset.card_biUnion hdisj, Nat.mul_comm 3 G.card]
      exact (Finset.sum_const_nat card_neighbours).symm
    _ ≤ B.card := Finset.card_le_card hsub
