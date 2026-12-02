import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R3_H2_R1
import Mathlib

/-! Two distinct lines of the plane meet in at most one point, so a point lying on two distinct
lines spanned by points of `B` is determined by the quadruple of points of `B` spanning them;
hence there are at most `|B|^4` such points. -/

open EuclideanGeometry Finset
open scoped Classical

namespace Aux

lemma line_eq_of_mem {a b p q : ℝ²} (hab : a ≠ b) (hp : p ∈ line[ℝ, a, b])
    (hq : q ∈ line[ℝ, a, b]) (hpq : p ≠ q) : line[ℝ, p, q] = line[ℝ, a, b] := by
  have h0 : Collinear ℝ ({a, b} : Set ℝ²) := collinear_pair ℝ a b
  have h1 : Collinear ℝ (insert q ({a, b} : Set ℝ²)) :=
    (collinear_insert_iff_of_mem_affineSpan (by simpa using hq)).2 h0
  have h2 : Collinear ℝ (insert p (insert q ({a, b} : Set ℝ²))) := by
    refine (collinear_insert_iff_of_mem_affineSpan ?_).2 h1
    have : affineSpan ℝ ({a, b} : Set ℝ²) ≤ affineSpan ℝ (insert q ({a, b} : Set ℝ²)) :=
      affineSpan_mono ℝ (Set.subset_insert _ _)
    exact this (by simpa using hp)
  have e1 := h2.affineSpan_eq_of_ne (p₁ := p) (p₂ := q) (by simp) (by simp) hpq
  have e2 := h2.affineSpan_eq_of_ne (p₁ := a) (p₂ := b) (by simp) (by simp) hab
  rw [e1, ← e2]

end Aux

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R3_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R3_H2_R3_H2_R1.H1
  intro T B h
  choose! a ha b hb c hc d hd hab hcd hne hpa hpc using h
  have hmaps : ∀ p ∈ T \ B, (a p, b p, c p, d p) ∈ B ×ˢ B ×ˢ B ×ˢ B := by
    intro p hp
    simp [ha p hp, hb p hp, hc p hp, hd p hp]
  have hinj : Set.InjOn (fun p => (a p, b p, c p, d p)) ((T \ B : Finset ℝ²) : Set ℝ²) := by
    intro p hp q hq hpq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨h1, h2, h3, h4⟩ := hpq
    by_contra hne'
    have hp' : p ∈ T \ B := hp
    have hq' : q ∈ T \ B := hq
    have e1 := Aux.line_eq_of_mem (hab p hp') (hpa p hp') (h1 ▸ h2 ▸ hpa q hq') hne'
    have e2 := Aux.line_eq_of_mem (hcd p hp') (hpc p hp') (h3 ▸ h4 ▸ hpc q hq') hne'
    exact hne p hp' (e1.symm.trans e2)
  calc (T \ B).card ≤ (B ×ˢ B ×ˢ B ×ˢ B).card :=
        Finset.card_le_card_of_injOn _ hmaps hinj
    _ = B.card ^ 4 := by simp [Finset.card_product]; ring
