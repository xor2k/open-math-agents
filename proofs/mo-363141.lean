import OMAStatements.S_mo_363141

private lemma span_fin_one {v : Fin 2 → Fin 1 → ℝ} (h : v 0 0 ≠ 0) :
    Submodule.span ℝ (Set.range v) = ⊤ := by
  apply Submodule.eq_top_iff'.2
  intro x
  have hx : x = (x 0 / v 0 0) • v 0 := by
    ext j
    rw [Subsingleton.elim j (0 : Fin 1)]
    exact (div_mul_cancel₀ (x 0) h).symm
  rw [hx]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363141.main) := by
  intro main
  let p : Fin 2 → Fin 1 → ℝ := ![![1], ![-1]]
  let q : Fin 2 → Fin 1 → ℝ := ![![2], ![-2]]
  let Sp : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ => Real.sqrt 2 / 2
  let Sq : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ => Real.sqrt 2 / 4
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : ∑ i, p i = 0 := by
    ext j
    fin_cases j
    norm_num [Fin.sum_univ_two, p]
  have hq : ∑ i, q i = 0 := by
    ext j
    fin_cases j
    norm_num [Fin.sum_univ_two, q]
  have hSp : Sp.PosDef := Matrix.PosDef.diagonal (fun _ => by positivity)
  have hSq : Sq.PosDef := Matrix.PosDef.diagonal (fun _ => by positivity)
  have hCovp : Sp * Sp * (∑ i, Matrix.vecMulVec (p i) (p i)) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two, Sp, p]
    nlinarith
  have hCovq : Sq * Sq * (∑ i, Matrix.vecMulVec (q i) (q i)) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two, Sq, q]
    nlinarith
  have hdet : (∑ i, Matrix.vecMulVec (Sp.mulVec (p i)) (Sq.mulVec (q i))).det = 1 := by
    norm_num [Matrix.det_fin_one, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Sp, Sq, p, q]
    nlinarith
  obtain ⟨X, _, hXdet, hX⟩ := main 1 2 p q Sp Sq hp hq
    (span_fin_one (by norm_num [p])) (span_fin_one (by norm_num [q])) hSp hSq
    hCovp hCovq (Or.inl hdet)
  rw [hdet, Matrix.det_fin_one] at hXdet
  have hpoint := congrFun (hX 0) 0
  norm_num [p, q, Matrix.mulVec, dotProduct, hXdet] at hpoint
