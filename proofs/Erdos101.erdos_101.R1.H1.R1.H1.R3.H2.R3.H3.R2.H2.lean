import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R2

namespace Scratch101W7

open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators

private lemma exists_lineMap_of_mem_line {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q]) :
    ∃ t : ℝ, r = (1 - t) • p + t • q := by
  have hmem : r -ᵥ p ∈ (line[ℝ, p, q]).direction :=
    AffineSubspace.vsub_mem_direction hr (left_mem_affineSpan_pair ℝ p q)
  rw [direction_affineSpan, vectorSpan_pair] at hmem
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hmem
  refine ⟨-s, ?_⟩
  rw [vsub_eq_sub, vsub_eq_sub] at hs
  have h1 : r = p + s • (p - q) := by rw [hs]; abel
  rw [h1]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma slope_det_of_line {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q]) :
    (r 1 - p 1) * (q 0 - p 0) = (q 1 - p 1) * (r 0 - p 0) := by
  obtain ⟨t, hlin⟩ := exists_lineMap_of_mem_line hr
  have hx : r 0 = (1 - t) * p 0 + t * q 0 := by
    have := congrArg (fun v : ℝ² => v 0) hlin; simpa using this
  have hy : r 1 = (1 - t) * p 1 + t * q 1 := by
    have := congrArg (fun v : ℝ² => v 1) hlin; simpa using this
  rw [hx, hy]; ring

theorem w7_sub_card_le :
    ∀ S X Y Z : Finset ℝ², X ⊆ S → Y ⊆ S → Z ⊆ S →
      X.card ≤ S.card ∧ Y.card ≤ S.card ∧ Z.card ≤ S.card :=
  fun _ _ _ _ hX hY hZ => ⟨Finset.card_le_card hX, Finset.card_le_card hY, Finset.card_le_card hZ⟩

end Scratch101W7

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R3_H3_R2.H2 := Scratch101W7.w7_sub_card_le
