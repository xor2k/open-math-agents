import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R3
import Mathlib

/-! Steiner pair packing: two distinct points lie on exactly one line, so the ordered pairs of
distinct points on the four-point lines are pairwise disjoint; each such line carries
`4 * 3 = 12` ordered pairs, and all of them lie among the `n (n - 1)` ordered pairs of `S`. -/

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

namespace SteinerPack

lemma span_eq {a b p q : ℝ²} (p' : p ∈ line[ℝ, a, b]) (q' : q ∈ line[ℝ, a, b])
    (hpq : p ≠ q) : line[ℝ, p, q] = line[ℝ, a, b] := by
  have hc : Collinear ℝ ((line[ℝ, a, b] : AffineSubspace ℝ ℝ²) : Set ℝ²) := by
    unfold Collinear
    rw [← AffineSubspace.direction, direction_affineSpan]
    exact (collinear_pair ℝ a b)
  exact (hc.affineSpan_eq_of_ne p' q' hpq).trans (AffineSubspace.affineSpan_coe _)

end SteinerPack

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R3.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R3.H2
  intro S A hA
  have hcard : ∀ L ∈ A, ((S.filter (· ∈ L)).card = 4) ∧
      ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ L = line[ℝ, a, b] := by
    intro L hL
    obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, h4⟩ := hA L hL
    refine ⟨?_, a, ha, b, hb, hab, rfl⟩
    rw [← h4, ← Set.ncard_coe_finset]
    congr 1
    ext x; simp [and_comm]
  let P : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => ((S.filter (· ∈ L)).offDiag)
  have hPc : ∀ L ∈ A, (P L).card = 12 := by
    intro L hL
    simp only [P, Finset.offDiag_card, (hcard L hL).1]
  have hdisj : (A : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P := by
    intro L hL L' hL' hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨p, q⟩ h1 h2
    simp only [P, Finset.mem_offDiag, Finset.mem_filter] at h1 h2
    obtain ⟨_, a, _, b, _, _, rfl⟩ := hcard L hL
    obtain ⟨_, a', _, b', _, _, rfl⟩ := hcard L' hL'
    apply hne
    rw [← SteinerPack.span_eq h1.1.2 h1.2.1.2 h1.2.2,
      ← SteinerPack.span_eq h2.1.2 h2.2.1.2 h2.2.2]
  have hsub : A.biUnion P ⊆ S.offDiag := by
    intro x hx
    obtain ⟨L, _, hx⟩ := Finset.mem_biUnion.mp hx
    simp only [P, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1.1, hx.2.1.1, hx.2.2⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hPc, Finset.sum_const,
    Finset.offDiag_card] at h1
  simp at h1
  rw [Nat.mul_sub, mul_one]
  omega
