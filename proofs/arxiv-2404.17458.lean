import OMAStatements.S_arxiv_2404_17458

open scoped BigOperators
open OMA.S_arxiv_2404_17458

private theorem triangle_skew (x y : Fin 3 → ℝ) :
    (∑ j : Fin 3, x j * (y (j + 1) - y (j + 2))) =
      -(∑ j : Fin 3, y j * (x (j + 1) - x (j + 2))) := by
  simp only [Fin.sum_univ_three]
  change x 0 * (y 1 - y 2) + x 1 * (y 2 - y 0) + x 2 * (y 0 - y 1) =
    -(y 0 * (x 1 - x 2) + y 1 * (x 2 - x 0) + y 2 * (x 0 - x 1))
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2404_17458.main := by
  intro F E _ _ edge a b
  have sum_shear (a b : E → ℝ) :
      (∑ e : E, a e * shear edge b e) =
        ∑ f : F, ∑ j : Fin 3,
          a (edge (f, j)).1 * (b (edge (f, j + 2)).1 - b (edge (f, j + 1)).1) := by
    simp only [shear, Finset.mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv edge.symm _ _ fun p => ?_
    simp only [Prod.mk.eta, Equiv.apply_symm_apply]
  have face_eq (a b : E → ℝ) :
      faceForm edge a b = 2 * ∑ e : E, a e * shear edge b e := by
    simp only [faceForm, sum_shear, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib, neg_sub]
  have skew : faceForm edge a b = -faceForm edge b a := by
    simp only [faceForm, ← mul_neg]
    rw [← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun f _ =>
      triangle_skew (fun j => a (edge (f, j)).1) (fun j => b (edge (f, j)).1)
  exact ⟨face_eq a b, by rw [skew, face_eq, neg_mul]⟩
