import OMAStatements.S_mo_86356
open OMA.S_mo_86356
open scoped Matrix.Norms.L2Operator

lemma oma_unitary_bound {p : ℕ} (u : unitary (Matrix (Fin p) (Fin p) ℝ)) :
    ‖(u : Matrix (Fin p) (Fin p) ℝ)‖ ≤ 1 := by
  let U : Matrix (Fin p) (Fin p) ℝ := u
  have hU : star U * U = 1 := by
    change star (u : Matrix (Fin p) (Fin p) ℝ) * (u : Matrix (Fin p) (Fin p) ℝ) = 1
    exact Matrix.UnitaryGroup.star_mul_self u
  have hone : ‖(1 : Matrix (Fin p) (Fin p) ℝ)‖ ≤ 1 := by
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin p) 1‖ ≤ 1
    rw [map_one]
    exact ContinuousLinearMap.norm_id_le
  have hs : ‖star U * U‖ = ‖U‖ * ‖U‖ := CStarRing.norm_star_mul_self
  rw [hU] at hs
  change ‖U‖ ≤ 1
  nlinarith [norm_nonneg U]

theorem OMA.solution : type_of% @OMA.S_mo_86356.main := by
  intro p W hW
  classical
  let A := W⁻¹
  have hA : A.PosDef := hW.inv
  change ‖A‖ ≤ A.trace
  let e := hA.isHermitian.eigenvalues
  let u := hA.isHermitian.eigenvectorUnitary
  let U : Matrix (Fin p) (Fin p) ℝ := u
  let D : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal (RCLike.ofReal ∘ e)
  have he (i : Fin p) : 0 ≤ e i := (hA.eigenvalues_pos i).le
  have htrace : A.trace = ∑ i, e i := by
    simpa [e] using hA.isHermitian.trace_eq_sum_eigenvalues
  have hdiag : ‖D‖ ≤ A.trace := by
    rw [htrace]
    change ‖Matrix.diagonal (RCLike.ofReal ∘ e : Fin p → ℝ)‖ ≤ _
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => he i)).2
    intro i
    simpa [Real.norm_eq_abs, abs_of_nonneg (he i)] using
      (Finset.single_le_sum (f := e) (fun j _ => he j) (Finset.mem_univ i))
  have hU : ‖U‖ ≤ 1 := oma_unitary_bound u
  have hstar : ‖star U‖ ≤ 1 := by
    change ‖U.conjTranspose‖ ≤ 1
    rwa [Matrix.l2_opNorm_conjTranspose]
  have hspec : A = U * D * star U := by
    simpa only [Unitary.conjStarAlgAut_apply] using hA.isHermitian.spectral_theorem
  calc
    ‖A‖ = ‖U * D * star U‖ := congrArg norm hspec
    _ ≤ ‖U * D‖ * ‖star U‖ := norm_mul_le _ _
    _ ≤ ‖D‖ := by
      calc
        ‖U * D‖ * ‖star U‖ ≤ ‖U * D‖ * 1 :=
          mul_le_mul_of_nonneg_left hstar (norm_nonneg _)
        _ = ‖U * D‖ := mul_one _
        _ ≤ ‖U‖ * ‖D‖ := norm_mul_le _ _
        _ ≤ 1 * ‖D‖ := mul_le_mul_of_nonneg_right hU (norm_nonneg _)
        _ = ‖D‖ := one_mul _
    _ ≤ A.trace := hdiag
