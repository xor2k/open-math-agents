import OMAReductions.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R1
import Mathlib

/-! A set of points in the plane is collinear iff every triple of its points has vanishing
orientation determinant. -/

namespace OrientDet

open EuclideanGeometry

lemma collinear_iff (A : Set (EuclideanSpace ℝ (Fin 2))) :
    Collinear ℝ A ↔ ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A,
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp [collinear_empty]
  rw [collinear_iff_of_mem ha]
  constructor
  · rintro ⟨v, hv⟩ x hx y hy z hz
    obtain ⟨r, hr⟩ := hv x hx
    obtain ⟨s, hs⟩ := hv y hy
    obtain ⟨t, ht⟩ := hv z hz
    have e0 := congrFun (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => (w : Fin 2 → ℝ)) hr) 0
    have e1 := congrFun (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => (w : Fin 2 → ℝ)) hr) 1
    have f0 := congrFun (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => (w : Fin 2 → ℝ)) hs) 0
    have f1 := congrFun (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => (w : Fin 2 → ℝ)) hs) 1
    have g0 := congrFun (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => (w : Fin 2 → ℝ)) ht) 0
    have g1 := congrFun (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => (w : Fin 2 → ℝ)) ht) 1
    simp at e0 e1 f0 f1 g0 g1
    -- x = r v + a etc., but the base point of the determinant is x
    rw [f0, f1, g0, g1, e0, e1]
    ring
  · intro h
    by_cases hall : ∀ p ∈ A, p = a
    · refine ⟨0, fun p hp => ⟨0, ?_⟩⟩
      simp [hall p hp]
    push Not at hall
    obtain ⟨b, hb, hba⟩ := hall
    refine ⟨b - a, fun p hp => ?_⟩
    have hd := h a ha b hb p hp
    have hn : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 ≠ 0 := by
      intro h0
      apply hba
      have h1 : b 0 - a 0 = 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
      have h2 : b 1 - a 1 = 0 := by nlinarith [sq_nonneg (b 0 - a 0), sq_nonneg (b 1 - a 1)]
      ext i
      fin_cases i
      · simp; linarith
      · simp; linarith
    refine ⟨((p 0 - a 0) * (b 0 - a 0) + (p 1 - a 1) * (b 1 - a 1)) /
      ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2), ?_⟩
    ext i
    fin_cases i
    · simp
      field_simp
      linear_combination (-(b 1 - a 1)) * hd
    · simp
      field_simp
      linear_combination ((b 0 - a 0)) * hd

end OrientDet

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R2_H1_R5_H2_R1_H1_R1_H2_R1.H1
  intro S
  constructor
  · intro h G hG hc hall
    apply h (G : Set _) (by exact_mod_cast hG) G.finite_toSet (by rw [Set.ncard_coe_finset]; exact hc)
    rw [OrientDet.collinear_iff]
    intro a ha b hb c hc'
    exact hall a ha b hb c hc'
  · intro h A hA hfin hcard hcol
    obtain ⟨G, rfl⟩ := hfin.exists_finset_coe
    rw [Set.ncard_coe_finset] at hcard
    apply h G (by exact_mod_cast hA) hcard
    rw [OrientDet.collinear_iff] at hcol
    intro a ha b hb c hc
    exact hcol a ha b hb c hc
