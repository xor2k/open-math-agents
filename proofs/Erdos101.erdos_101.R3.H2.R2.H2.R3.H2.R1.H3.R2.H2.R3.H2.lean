import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R3
import Mathlib

/-! Steiner pair-packing bound. Each line of `A` contains exactly four points of `S`, hence
twelve ordered pairs of distinct points of `S`. Two distinct lines share at most one point, so
these sets of ordered pairs are pairwise disjoint subsets of the off-diagonal of `S`, which has
`|S| (|S| - 1)` elements. -/

namespace Erdos101Steiner

open EuclideanGeometry

lemma line_eq_of_two_points {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    {L : AffineSubspace ℝ ℝ²} (hL : L = affineSpan ℝ {a, b}) (hp : p ∈ L) (hq : q ∈ L) :
    L = affineSpan ℝ {p, q} := by
  have hle : affineSpan ℝ {p, q} ≤ L := affineSpan_pair_le_of_mem_of_mem hp hq
  have hdir : (affineSpan ℝ {p, q}).direction = L.direction := by
    apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [hL, direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hpq), finrank_span_singleton (vsub_ne_zero.mpr hab)]
  have hp' : p ∈ affineSpan ℝ {p, q} := left_mem_affineSpan_pair ℝ p q
  exact (AffineSubspace.ext_of_direction_eq hdir ⟨p, hp', hp⟩).symm

theorem steiner (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * (S.card - 1) := by
  classical
  let P : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (· ∈ L)).offDiag
  have hcard : ∀ L ∈ A, (P L).card = 12 := by
    intro L hL
    have h := (hA L hL).2
    have hset : (↑L ∩ (S : Set ℝ²)) = ((S.filter (· ∈ L) : Finset ℝ²) : Set ℝ²) := by
      ext x; simp [and_comm]
    rw [hset, Set.ncard_coe_finset] at h
    simp only [P, Finset.offDiag_card, h]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P := by
    intro L hL L' hL' hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    simp only [P, Finset.mem_offDiag, Finset.mem_filter] at h1 h2
    obtain ⟨⟨_, hpL⟩, ⟨_, hqL⟩, hpq⟩ := h1
    obtain ⟨⟨_, hpL'⟩, ⟨_, hqL'⟩, _⟩ := h2
    obtain ⟨⟨a, _, b, _, hab, hLab⟩, _⟩ := hA L hL
    obtain ⟨⟨a', _, b', _, hab', hLab'⟩, _⟩ := hA L' hL'
    apply hne
    rw [line_eq_of_two_points hab hpq hLab.symm hpL hqL,
      line_eq_of_two_points hab' hpq hLab'.symm hpL' hqL']
  have hsub : A.biUnion P ⊆ S.offDiag := by
    intro x hx
    simp only [Finset.mem_biUnion, P, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
    obtain ⟨_, _, ⟨h1, _⟩, ⟨h2, _⟩, h3⟩ := hx
    exact ⟨h1, h2, h3⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    Finset.offDiag_card] at h1
  have : S.card * (S.card - 1) = S.card * S.card - S.card := by
    rw [Nat.mul_sub, mul_one]
  omega

end Erdos101Steiner

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R3.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R1_H3_R2_H2_R3.H2
  exact Erdos101Steiner.steiner
