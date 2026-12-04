import OMAStatements.S_mo_214397
open OMA.S_mo_214397
open MeasureTheory ProbabilityTheory BigOperators

lemma mo214397_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A x).ofLp i =
      ∑ j, A i j * x.ofLp j := by
  rfl

lemma mo214397_norm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A‖ ^ 2 ≤ ∑ i, ∑ j, A i j ^ 2 := by
  let S : ℝ := ∑ i, ∑ j, A i j ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hx (x : EuclideanSpace ℝ (Fin n)) :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A x‖ ^ 2 ≤ S * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq x]
    simp only [Real.norm_eq_abs, sq_abs, mo214397_apply]
    unfold S
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ =>
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => A i j) x.ofLp
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n) A‖ ≤ Real.sqrt S := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hS]
    exact hx x
  have h := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg S)).mpr hnorm
  rwa [Real.sq_sqrt hS] at h

theorem OMA.solution : type_of% @OMA.S_mo_214397.main := by
  classical
  intro Ω _ μ _ n X hX t ht
  let M : Matrix (Fin n) (Fin n) ℝ := fun i j => ∫ ω, X ω i j ∂μ
  let F : Ω → ℝ := fun ω => ∑ i, ∑ j, (X ω i j - M i j) ^ 2
  have hF (i j : Fin n) : Integrable (fun ω => (X ω i j - M i j) ^ 2) μ :=
    ((hX i j).sub (memLp_const (M i j))).integrable_sq
  have hrow (i : Fin n) : Integrable (fun ω => ∑ j, (X ω i j - M i j) ^ 2) μ :=
    integrable_finsetSum _ (fun j _ => hF i j)
  have hint : Integrable F μ := integrable_finsetSum _ (fun i _ => hrow i)
  have hnonneg : 0 ≤ᵐ[μ] F := Filter.Eventually.of_forall fun ω =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hmean : ∫ ω, F ω ∂μ = ∑ i, ∑ j, variance (fun ω => X ω i j) μ := by
    unfold F
    rw [integral_finsetSum _ (fun i _ => hrow i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hF i j)]
    apply Finset.sum_congr rfl
    intro j _
    exact (variance_eq_integral (hX i j).aemeasurable).symm
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
  have hsubset : {ω | t ≤ |‖L (X ω)‖ - ‖L M‖|} ⊆ {ω | t ^ 2 ≤ F ω} := by
    intro ω hω
    have hle : t ≤ ‖L (X ω - M)‖ := calc
      t ≤ |‖L (X ω)‖ - ‖L M‖| := hω
      _ ≤ ‖L (X ω) - L M‖ := abs_norm_sub_norm_le _ _
      _ = ‖L (X ω - M)‖ := by rw [map_sub]
    calc
      t ^ 2 ≤ ‖L (X ω - M)‖ ^ 2 := (sq_le_sq₀ ht.le (norm_nonneg _)).mpr hle
      _ ≤ F ω := by simpa only [F, L, Matrix.sub_apply] using mo214397_norm_sq (X ω - M)
  apply (measureReal_mono hsubset).trans
  apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  rw [mul_comm, ← hmean]
  exact mul_meas_ge_le_integral_of_nonneg hnonneg hint _
