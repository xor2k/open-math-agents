import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2_H2_R3
import Mathlib

/-! Pair counting for lines with exactly four points.

Each line of `A` meets `S` in exactly four points, hence contains `4 * 3 = 12` ordered pairs of
distinct points of `S`. Two distinct lines through two distinct points of `S` cannot share an
ordered pair of distinct points, since a line through two distinct points `p ≠ q` equals the
line `line[p, q]`. So the pair sets are disjoint subsets of `S.offDiag`, which has
`|S| * (|S| - 1)` elements. -/

namespace Erdos101Pairs

open EuclideanGeometry

/-- A line spanned by two distinct points equals the line through any two distinct points on it. -/
lemma line_eq_of_mem {a b p q : ℝ²} (hab : a ≠ b) (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, a, b]) (hq : q ∈ line[ℝ, a, b]) :
    line[ℝ, p, q] = line[ℝ, a, b] := by
  have hle : line[ℝ, p, q] ≤ line[ℝ, a, b] := affineSpan_pair_le_of_mem_of_mem hp hq
  apply AffineSubspace.eq_of_direction_eq_of_nonempty_of_le _ _ hle
  · apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hpq), finrank_span_singleton (vsub_ne_zero.mpr hab)]
  · exact ⟨p, left_mem_affineSpan_pair ℝ p q⟩

lemma main (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²))
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * (S.card - 1) := by
  classical
  let P : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (S.filter (· ∈ L)).offDiag
  have hcard : ∀ L ∈ A, (P L).card = 12 := by
    intro L hL
    obtain ⟨_, h4⟩ := hA L hL
    have h : (S.filter (· ∈ L)).card = 4 := by
      rw [← h4, ← Set.ncard_coe_finset]
      congr 1
      ext x
      simp [and_comm]
    simp only [P, Finset.offDiag_card, h]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P := by
    intro L hL M hM hLM
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    simp only [P, Finset.mem_offDiag, Finset.mem_filter] at h1 h2
    obtain ⟨⟨_, hpL⟩, ⟨_, hqL⟩, hpq⟩ := h1
    obtain ⟨⟨_, hpM⟩, ⟨_, hqM⟩, _⟩ := h2
    obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hA L hL
    obtain ⟨⟨c, _, d, _, hcd, rfl⟩, _⟩ := hA M hM
    apply hLM
    rw [← line_eq_of_mem hab hpq hpL hqL, line_eq_of_mem hcd hpq hpM hqM]
  have hsub : A.biUnion P ⊆ S.offDiag := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨L, _, hx⟩ := hx
    simp only [P, Finset.mem_offDiag, Finset.mem_filter] at hx
    exact Finset.mem_offDiag.mpr ⟨hx.1.1, hx.2.1.1, hx.2.2⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    Finset.offDiag_card] at h1
  rw [Nat.mul_sub_one]
  omega

end Erdos101Pairs

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2_H2_R3.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R2_H2_R3.H2
  exact Erdos101Pairs.main
