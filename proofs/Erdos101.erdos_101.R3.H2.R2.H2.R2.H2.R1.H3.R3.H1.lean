import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R3
import Mathlib

/-! Lines with exactly four points of `S` through a fixed point `p` meet pairwise only in `p`,
so each contributes three private further points of `S`. -/

open EuclideanGeometry
open scoped Classical

namespace E101H1

lemma line_eq {S : Set ℝ²} {L M : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 S) {p q : ℝ²} (hpq : p ≠ q)
    (hpL : p ∈ L) (hqL : q ∈ L) (hpM : p ∈ M) (hqM : q ∈ M)
    (hM : M ∈ linesWithPointsFor 4 S) : L = M := by
  have key : ∀ N, N ∈ linesWithPointsFor 4 S → p ∈ N → q ∈ N → N = line[ℝ, p, q] := by
    intro N hN hp hq
    obtain ⟨⟨a, -, b, -, hab, rfl⟩, -⟩ := hN
    have h1 : Collinear ℝ (insert q ({a, b} : Set ℝ²)) :=
      (collinear_insert_iff_of_mem_affineSpan hq).mpr (collinear_pair ℝ a b)
    have hp' : p ∈ affineSpan ℝ (insert q ({a, b} : Set ℝ²)) :=
      affineSpan_mono ℝ (Set.subset_insert _ _) hp
    have h2 : Collinear ℝ (insert p (insert q ({a, b} : Set ℝ²))) :=
      (collinear_insert_iff_of_mem_affineSpan hp').mpr h1
    have ha : a ∈ line[ℝ, p, q] :=
      h2.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq
    have hb : b ∈ line[ℝ, p, q] :=
      h2.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq
    exact le_antisymm (affineSpan_pair_le_of_mem_of_mem ha hb)
      (affineSpan_pair_le_of_mem_of_mem hp hq)
  rw [key L hL hpL hqL, key M hM hpM hqM]

end E101H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R3.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R3.H1
  intro S _ A hA p hp
  set Ap := A.filter (fun L => p ∈ L) with hAp
  let f : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun x => x ∈ L)).erase p
  have hcard : ∀ L ∈ Ap, (f L).card = 3 := by
    intro L hL
    rw [hAp, Finset.mem_filter] at hL
    have h4 := (hA L hL.1).2
    have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ↑(S.filter (fun x => x ∈ L)) := by
      ext x; simp [and_comm]
    rw [e, Set.ncard_coe_finset] at h4
    have : p ∈ S.filter (fun x => x ∈ L) := by simp [hp, hL.2]
    simp only [f, Finset.card_erase_of_mem this, h4]
  have hdisj : (Ap : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint f := by
    intro L hL M hM hLM
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxL hxM
    simp only [f, Finset.mem_erase, Finset.mem_filter] at hxL hxM
    rw [hAp, Finset.coe_filter] at hL hM
    exact hLM (E101H1.line_eq (hA L hL.1) (Ne.symm hxL.1) hL.2 hxL.2.2 hM.2 hxM.2.2 (hA M hM.1))
  have hsum := Finset.card_biUnion hdisj
  have hsub : Ap.biUnion f ⊆ S.erase p := by
    intro x hx
    simp only [Finset.mem_biUnion, f, Finset.mem_erase, Finset.mem_filter] at hx ⊢
    obtain ⟨_, _, h1, h2, _⟩ := hx
    exact ⟨h1, h2⟩
  have := Finset.card_le_card hsub
  rw [hsum, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hp] at this
  have : 0 < S.card := Finset.card_pos.mpr ⟨p, hp⟩
  omega
