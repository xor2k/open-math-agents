import OMAStatements.S_mo_352267
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_352267.main := by
  intro d S h
  classical
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top] at h
  have h1 := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ _ _ h
  by_contra hc
  rcases Nat.eq_zero_or_pos S.card with h0 | h0
  · rw [Finset.card_eq_zero] at h0
    subst h0
    simp at h
  · have := finrank_vectorSpan_image_finset_le ℝ (fun x : EuclideanSpace ℝ (Fin d) => x) S (n := S.card - 1) (by omega)
    have e2 : ((Finset.image (fun x : EuclideanSpace ℝ (Fin d) => x) S : Finset _) : Set (EuclideanSpace ℝ (Fin d))) = (S : Set _) := by
      simp
    rw [e2, h1, finrank_top] at this
    simp at this
    omega
