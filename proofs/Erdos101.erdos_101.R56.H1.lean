import OMAReductions.R_Erdos101_erdos_101_R56
import Mathlib

/-! Coordinate identities for the diagonals and the intersection of perpendicular lines. -/

namespace OMA.R_Erdos101_erdos_101_R56

open EuclideanGeometry

noncomputable section

private def dot (u v : ℝ²) : ℝ := u 0 * v 0 + u 1 * v 1

private def det (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0

private def sqNorm (u : ℝ²) : ℝ := u 0 ^ 2 + u 1 ^ 2

private lemma eq_zero_of_sqNorm_eq_zero {u : ℝ²} (h : sqNorm u = 0) : u = 0 := by
  obtain ⟨h₀, h₁⟩ := mul_self_add_mul_self_eq_zero.mp (by simpa only [sqNorm, pow_two] using h)
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

/-- The two-dimensional Lagrange identity. -/
private lemma det_sq (u v : ℝ²) : det u v ^ 2 = sqNorm u * sqNorm v - dot u v ^ 2 := by
  unfold det sqNorm dot
  ring

private lemma mem_line_iff {A C X : ℝ²} :
    X ∈ line[ℝ, A, C] ↔ ∃ t : ℝ, t • (C - A) + A = X := by
  simpa only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using
    (mem_affineSpan_pair_iff_exists_lineMap_eq (k := ℝ) (p := X) (p₁ := A) (p₂ := C))

/-- The chord differences of a line are scalar multiples of its direction vector. -/
private lemma chord_eq_smul {A C U V : ℝ²}
    (hU : U ∈ line[ℝ, A, C]) (hV : V ∈ line[ℝ, A, C]) :
    ∃ t : ℝ, V - U = t • (C - A) := by
  obtain ⟨a, rfl⟩ := mem_line_iff.mp hU
  obtain ⟨b, rfl⟩ := mem_line_iff.mp hV
  exact ⟨b - a, by rw [sub_smul, add_sub_add_right_eq_sub]⟩

private lemma dot_smul_smul (t s : ℝ) (u v : ℝ²) :
    dot (t • u) (s • v) = (t * s) * dot u v := by
  simp only [dot, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Cramer's rule gives an intersection of the two parametrized lines. -/
private lemma exists_intersection {A B₀ C D : ℝ²}
    (hdet : det (C - A) (D - B₀) ≠ 0) :
    ∃ P : ℝ², P ∈ line[ℝ, A, C] ∧ P ∈ line[ℝ, B₀, D] := by
  let u := C - A
  let v := D - B₀
  let w := B₀ - A
  let t := det w v / det u v
  let s := det w u / det u v
  refine ⟨t • u + A, mem_line_iff.mpr ⟨t, rfl⟩, mem_line_iff.mpr ⟨s, ?_⟩⟩
  apply PiLp.ext
  intro i
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl <;>
    simp only [t, s, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    field_simp [show det u v ≠ 0 from hdet] <;>
    simp only [det, u, v, w, PiLp.sub_apply] <;>
    ring

private theorem h1 : H1 := by
  intro S B hB L₁ hL₁ L₂ hL₂ A B₀ C D hA hC hAC hB₀ hD hBD
  have hline₁ := line_through (hB L₁ hL₁) hA hC hAC
  have hline₂ := line_through (hB L₂ hL₂) hB₀ hD hBD
  let u := C - A
  let v := D - B₀
  let sideSum₁ := sqNorm (A - B₀) + sqNorm (C - D)
  let sideSum₂ := sqNorm (B₀ - C) + sqNorm (D - A)
  have hdot : 2 * dot u v = sideSum₂ - sideSum₁ := by
    simp only [u, v, sideSum₁, sideSum₂, dot, sqNorm, PiLp.sub_apply]
    ring
  have hbalance : sideSum₁ = sideSum₂ ↔ dot u v = 0 := by
    constructor <;> intro h <;> linarith only [hdot, h]
  have hchords (h : dot u v = 0) :
      ∀ U ∈ L₁, ∀ V ∈ L₁, ∀ W ∈ L₂, ∀ Z ∈ L₂, dot (V - U) (Z - W) = 0 := by
    rw [← hline₁, ← hline₂]
    intro U hU V hV W hW Z hZ
    obtain ⟨t, ht⟩ := chord_eq_smul hU hV
    obtain ⟨s, hs⟩ := chord_eq_smul hW hZ
    rw [ht, hs, dot_smul_smul, h, mul_zero]
  refine ⟨hdot, ?_, ?_, ?_⟩
  · change 4 * det u v ^ 2 = 4 * sqNorm u * sqNorm v - (sideSum₂ - sideSum₁) ^ 2
    rw [← hdot, det_sq]
    ring
  · exact ⟨fun h => hchords (hbalance.mp h), fun h => hbalance.mpr (h A hA C hC B₀ hB₀ D hD)⟩
  · intro h
    have horth := hbalance.mp h
    have hdetSq : det u v ^ 2 = sqNorm u * sqNorm v := by
      rw [det_sq, horth, zero_pow two_ne_zero, sub_zero]
    refine ⟨hdetSq, ?_⟩
    have hdet : det u v ≠ 0 := by
      intro hz
      have hprod : sqNorm u * sqNorm v = 0 := by simpa [hz] using hdetSq.symm
      rcases mul_eq_zero.mp hprod with hu | hv
      · exact hAC (sub_eq_zero.mp (eq_zero_of_sqNorm_eq_zero hu)).symm
      · exact hBD (sub_eq_zero.mp (eq_zero_of_sqNorm_eq_zero hv)).symm
    obtain ⟨P, hP₁, hP₂⟩ := exists_intersection hdet
    rw [hline₁] at hP₁
    rw [hline₂] at hP₂
    refine ⟨P, hP₁, hP₂, fun Q hQ₁ hQ₂ => ?_⟩
    apply sub_eq_zero.mp (eq_zero_of_sqNorm_eq_zero ?_)
    simpa only [dot, sqNorm, pow_two] using hchords horth P hP₁ Q hQ₁ P hP₂ Q hQ₂

end

end OMA.R_Erdos101_erdos_101_R56

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R56.H1 :=
  OMA.R_Erdos101_erdos_101_R56.h1
