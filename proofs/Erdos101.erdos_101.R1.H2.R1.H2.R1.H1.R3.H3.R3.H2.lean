import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R3
import Mathlib

/-! Two points of a plane set with distinct first coordinates, lying on a common line of slope
`m` through a fixed point `a`, span the same line. So a line-injective family of such pairs is
determined by its first point, giving the bound by the size of the set. -/

open EuclideanGeometry

namespace PencilCap

lemma mem_line {a b c : EuclideanSpace ℝ (Fin 2)} (m : ℝ) (hab : a 0 ≠ b 0)
    (hb : a 1 - m * a 0 = b 1 - m * b 0) (hc : a 1 - m * a 0 = c 1 - m * c 0) :
    c ∈ line[ℝ, a, b] := by
  have hne : b 0 - a 0 ≠ 0 := fun h => hab (by linarith)
  have : c = AffineMap.lineMap a b ((c 0 - a 0) / (b 0 - a 0)) := by
    ext i
    fin_cases i
    · simp [AffineMap.lineMap_apply]
      field_simp
      ring
    · simp [AffineMap.lineMap_apply]
      have h1 : c 1 - a 1 = m * (c 0 - a 0) := by linarith
      have h2 : b 1 - a 1 = m * (b 0 - a 0) := by linarith
      field_simp
      linear_combination (b 0 - a 0) * h1 - (c 0 - a 0) * h2
  rw [this]
  exact AffineMap.lineMap_mem_affineSpan_pair _ _ _

lemma line_eq {a b c : EuclideanSpace ℝ (Fin 2)} (m : ℝ) (hab : a 0 ≠ b 0) (hac : a 0 ≠ c 0)
    (hb : a 1 - m * a 0 = b 1 - m * b 0) (hc : a 1 - m * a 0 = c 1 - m * c 0) :
    line[ℝ, a, b] = line[ℝ, a, c] := by
  apply le_antisymm
  · apply affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair _ _ _)
    exact mem_line m hac hc hb
  · apply affineSpan_pair_le_of_mem_of_mem (left_mem_affineSpan_pair _ _ _)
    exact mem_line m hab hb hc

end PencilCap

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R3.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R3_H3_R3.H2
  intro m S T hinj hx
  classical
  apply Finset.card_le_card_of_injOn (fun t => (t.1 : EuclideanSpace ℝ (Fin 2)))
  · intro t _
    exact t.1.2
  · intro t ht t' ht' h
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ht ht'
    have h1 : t.1 = t'.1 := Subtype.ext h
    apply hinj ht.1 ht'.1
    have hb := ht.2
    have hb' := ht'.2
    have hh : (t.1 : EuclideanSpace ℝ (Fin 2)) = t'.1 := h
    have hx1 := hx t ht.1
    have hx2 := hx t' ht'.1
    simp only
    rw [← hh] at hb' hx2 ⊢
    exact PencilCap.line_eq m hx1 hx2 hb hb'
