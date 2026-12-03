import OMAStatements.S_arxiv_2210_10990

open OMA.S_arxiv_2210_10990
open scoped BigOperators Matrix.Norms.Frobenius NNReal

lemma oma221010990_matrix_apply_le {m : ℕ}
    (A : Matrix (Fin m) (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanLin A u‖ ≤ ‖A‖ * ‖u‖ := by
  let B : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.replicateCol (Fin 1) ((WithLp.equiv 2 (Fin 2 → ℝ)) u)
  have hB : ‖B‖ = ‖u‖ :=
    Matrix.frobenius_norm_replicateCol (ι := Fin 1)
      ((WithLp.equiv 2 (Fin 2 → ℝ)) u)
  have hAB : A * B = Matrix.replicateCol (Fin 1)
      ((WithLp.equiv 2 (Fin m → ℝ)) (Matrix.toEuclideanLin A u)) := by
    apply Matrix.ext
    intro i j
    rfl
  have hnorm : ‖A * B‖ = ‖Matrix.toEuclideanLin A u‖ := by
    rw [hAB]
    exact Matrix.frobenius_norm_replicateCol (ι := Fin 1)
      ((WithLp.equiv 2 (Fin m → ℝ)) (Matrix.toEuclideanLin A u))
  calc
    ‖Matrix.toEuclideanLin A u‖ = ‖A * B‖ := hnorm.symm
    _ ≤ ‖A‖ * ‖B‖ := Matrix.frobenius_norm_mul A B
    _ = ‖A‖ * ‖u‖ := by rw [hB]

lemma oma221010990_fderiv_sub_le {m : ℕ}
    (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m))
    (y x : EuclideanSpace ℝ (Fin 2)) :
    ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ ‖jacobian f y - jacobian f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
  have hlinear : Matrix.toEuclideanLin (jacobian f y - jacobian f x) =
      (fderiv ℝ f y).toLinearMap - (fderiv ℝ f x).toLinearMap := by
    simp only [jacobian, map_sub, LinearEquiv.apply_symm_apply]
  have h := oma221010990_matrix_apply_le (jacobian f y - jacobian f x) u
  rw [hlinear] at h
  exact h

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_10990.main := by
  classical
  intro m f v C _ _ hdiff hLip x hx
  let s := convexHull ℝ (Set.range v)
  let d := Metric.diam s
  let D := fderiv ℝ f x
  let e (y : EuclideanSpace ℝ (Fin 2)) := f y - f x - D (y - x)
  have hs : Convex ℝ s := convex_convexHull ℝ _
  have hb : Bornology.IsBounded s := by
    obtain ⟨r, hr⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))).mp
        (Set.finite_range v).isBounded
    exact Metric.isBounded_closedBall.subset (convexHull_min hr (convex_closedBall _ _))
  have hd : 0 ≤ d := Metric.diam_nonneg (s := s)
  have hdist (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ s) : dist y x ≤ d :=
    Metric.dist_le_diam_of_mem hb hy hx
  have hderiv (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ s) :
      ‖fderiv ℝ f y - D‖ ≤ (C : ℝ) * d := by
    calc
      ‖fderiv ℝ f y - D‖ ≤ ‖jacobian f y - jacobian f x‖ :=
        oma221010990_fderiv_sub_le f y x
      _ = dist (jacobian f y) (jacobian f x) := (dist_eq_norm _ _).symm
      _ ≤ (C : ℝ) * dist y x := hLip.dist_le_mul y hy x hx
      _ ≤ (C : ℝ) * d := mul_le_mul_of_nonneg_left (hdist y hy) C.2
  have herr (y : EuclideanSpace ℝ (Fin 2)) (hy : y ∈ s) :
      ‖e y‖ ≤ (C : ℝ) * d ^ 2 := by
    calc
      ‖e y‖ ≤ ((C : ℝ) * d) * ‖y - x‖ :=
        Convex.norm_image_sub_le_of_norm_fderiv_le' (φ := D) hdiff hderiv hs hx hy
      _ ≤ ((C : ℝ) * d) * d := by
        rw [← dist_eq_norm]
        exact mul_le_mul_of_nonneg_left (hdist y hy) (mul_nonneg C.2 hd)
      _ = (C : ℝ) * d ^ 2 := by rw [pow_two, mul_assoc]
  obtain ⟨ι, hι, w, z, hw, hsum, hz, hxsum⟩ :=
    mem_convexHull_iff_exists_fintype.mp hx
  letI : Fintype ι := hι
  let p := ∑ i, w i • f (z i)
  have hp : p ∈ convexHull ℝ (Set.range (f ∘ v)) := by
    refine mem_convexHull_of_exists_fintype w (fun i => f (z i)) hw hsum ?_ rfl
    intro i
    obtain ⟨j, hj⟩ := hz i
    exact ⟨j, congrArg f hj⟩
  have hpSpan : p ∈ (affineSpan ℝ (Set.range (f ∘ v)) : Set _) :=
    convexHull_subset_affineSpan _ hp
  have hdisplacement : (∑ i, w i • (z i - x)) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum, one_smul,
      hxsum, sub_self]
  have hcancel : (∑ i, w i • D (z i - x)) = 0 := by
    calc
      (∑ i, w i • D (z i - x)) = D (∑ i, w i • (z i - x)) := by
        simp only [map_sum, map_smul]
      _ = 0 := by rw [hdisplacement, map_zero]
  have herrorSum : (∑ i, w i • e (z i)) = p - f x := by
    simp only [e, p, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum,
      one_smul, hcancel, sub_zero]
  change Metric.infDist (f x) (affineSpan ℝ (Set.range (f ∘ v))) ≤ (C : ℝ) * d ^ 2
  calc
    Metric.infDist (f x) (affineSpan ℝ (Set.range (f ∘ v))) ≤ dist (f x) p :=
      Metric.infDist_le_dist_of_mem hpSpan
    _ = ‖p - f x‖ := by rw [dist_comm, dist_eq_norm]
    _ = ‖∑ i, w i • e (z i)‖ := by rw [herrorSum]
    _ ≤ ∑ i, ‖w i • e (z i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, w i * ((C : ℝ) * d ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left
        (herr (z i) (subset_convexHull ℝ _ (hz i))) (hw i)
    _ = (C : ℝ) * d ^ 2 := by rw [← Finset.sum_mul, hsum, one_mul]
