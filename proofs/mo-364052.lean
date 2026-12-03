import OMAStatements.S_mo_364052
open OMA.S_mo_364052
open MeasureTheory

namespace OMA.Mo364052

lemma mul_transpose {n : ℕ} (U : Ortho n) : U.val * U.val.transpose = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Idx n) ℝ).mp U.property

lemma det_cases {n : ℕ} (U : Ortho n) : U.val.det = 1 ∨ U.val.det = -1 := by
  have h := congrArg Matrix.det (mul_transpose U)
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hzero : (U.val.det - 1) * (U.val.det + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hzero with h₁ | h₂
  · left
    linarith
  · right
    linarith

lemma abs_entry_le {n : ℕ} (U : Ortho n) (a b : Idx n) : |U.val a b| ≤ 1 := by
  have h : ∑ c, U.val a c * U.val a c = 1 := by
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] using
      congrFun (congrFun (mul_transpose U) a) a
  have hb : U.val a b * U.val a b ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun c => U.val a c * U.val a c)
      (fun c _ => mul_self_nonneg (U.val a c)) (Finset.mem_univ b)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (U.val a b + 1)],
    by nlinarith [sq_nonneg (U.val a b - 1)]⟩

lemma integrable_bounded {n : ℕ} (μ : Measure (Ortho n)) [IsFiniteMeasure μ]
    {f : Ortho n → ℝ} (hf : Continuous f) (hb : ∀ U, |f U| ≤ 1) :
    Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ ?_)
  intro U
  simpa only [Real.norm_eq_abs] using hb U

lemma entry_prod_bound {n : ℕ} {ι : Type*} [Fintype ι]
    (i j : ι → Idx n) (U : Ortho n) : |∏ l, U.val (i l) (j l)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun l _ => abs_nonneg _) (fun l _ => abs_entry_le U (i l) (j l))

lemma continuous_entry_prod {n : ℕ} {ι : Type*} [Fintype ι]
    (i j : ι → Idx n) : Continuous (fun U : Ortho n => ∏ l, U.val (i l) (j l)) := by
  have hc (l : ι) : Continuous (fun U : Ortho n => U.val (i l) (j l)) :=
    (continuous_apply (j l)).comp ((continuous_apply (i l)).comp continuous_subtype_val)
  exact continuous_finsetProd _ (fun l _ => hc l)

lemma reflection (n : ℕ) : ∃ R : Ortho n, R.val.det = -1 := by
  classical
  let d : Idx n → ℝ := fun a => if a = 0 then -1 else 1
  let M := Matrix.diagonal d
  have ht : M.transpose = M := by
    ext a b
    change Matrix.diagonal d b a = Matrix.diagonal d a b
    by_cases h : a = b
    · subst b
      rfl
    · rw [Matrix.diagonal_apply_ne _ (Ne.symm h), Matrix.diagonal_apply_ne _ h]
  have hM : M ∈ Matrix.orthogonalGroup (Idx n) ℝ := by
    apply (Matrix.mem_orthogonalGroup_iff (Idx n) ℝ).mpr
    rw [ht]
    change Matrix.diagonal d * Matrix.diagonal d = 1
    rw [Matrix.diagonal_mul_diagonal]
    ext a b
    by_cases h : a = b
    · subst b
      by_cases ha : a = 0 <;> simp [d, ha]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  refine ⟨⟨M, hM⟩, ?_⟩
  change M.det = -1
  rw [Matrix.det_diagonal]
  rw [Finset.prod_eq_single (0 : Idx n)]
  · simp [d]
  · intro b _ hb
    simp [d, hb]
  · simp

lemma continuous_det {n : ℕ} : Continuous (fun U : Ortho n => U.val.det) := by
  fun_prop

lemma integral_det_eq_zero {n : ℕ} (μ : Measure (Ortho n)) [Measure.IsMulLeftInvariant μ] :
    (∫ U : Ortho n, U.val.det ∂μ) = 0 := by
  obtain ⟨R, hR⟩ := reflection n
  have h := integral_mul_left_eq_self (μ := μ) (fun U : Ortho n => U.val.det) R
  have hRU (U : Ortho n) : (R * U).val.det = -U.val.det := by
    change (R.val * U.val).det = _
    rw [Matrix.det_mul, hR, neg_one_mul]
  simp only [hRU, integral_neg] at h
  linarith

lemma positive_measurable (n : ℕ) : MeasurableSet (positive n) := by
  exact continuous_det.measurable (measurableSet_singleton (1 : ℝ))

lemma indicator_formula {n : ℕ} (f : Ortho n → ℝ) (U : Ortho n) :
    (positive n).indicator f U = (f U + f U * U.val.det) / 2 := by
  rcases det_cases U with h | h
  · have hpos : U ∈ positive n := h
    rw [Set.indicator_of_mem hpos, h]
    ring
  · have hneg : U ∉ positive n := by
      change U.val.det ≠ 1
      rw [h]
      norm_num
    rw [Set.indicator_of_notMem hneg, h]
    ring

lemma integral_positive {n : ℕ} (μ : Measure (Ortho n)) {f : Ortho n → ℝ}
    (hf : Integrable f μ) (hfd : Integrable (fun U => f U * U.val.det) μ) :
    (∫ U in positive n, f U ∂μ) =
      ((∫ U, f U ∂μ) + (∫ U, f U * U.val.det ∂μ)) / 2 := by
  rw [← integral_indicator (positive_measurable n)]
  simp_rw [indicator_formula]
  rw [integral_div, integral_add hf hfd]

lemma positive_mass {n : ℕ} (μ : Measure (Ortho n)) [IsProbabilityMeasure μ]
    [Measure.IsMulLeftInvariant μ] : μ.real (positive n) = 1 / 2 := by
  have hd : Integrable (fun U : Ortho n => U.val.det) μ :=
    integrable_bounded μ continuous_det (fun U => by rcases det_cases U with h | h <;> simp [h])
  have hfd : Integrable (fun U : Ortho n => (1 : ℝ) * U.val.det) μ := by
    simpa only [one_mul] using hd
  have h := integral_positive μ (integrable_const (1 : ℝ)) hfd
  simpa [setIntegral_const, integral_det_eq_zero μ, Measure.real] using h

end OMA.Mo364052

open OMA.Mo364052

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_364052.main := by
  intro n μ _ _ k i j
  classical
  let f : Ortho n → ℝ := monomial i j
  have cf : Continuous f := continuous_entry_prod i j
  have bf (U : Ortho n) : |f U| ≤ 1 := entry_prod_bound i j U
  have hf : Integrable f μ := integrable_bounded μ cf bf
  have hfd : Integrable (fun U => f U * U.val.det) μ :=
    integrable_bounded μ (cf.mul continuous_det) (fun U => by
      rcases det_cases U with h | h <;> simpa [abs_mul, h] using bf U)
  change (∫ U in positive n, f U ∂μ) / μ.real (positive n) =
    (∫ U, f U ∂μ) +
      ∑ σ : Equiv.Perm (Idx n), (Equiv.Perm.sign σ : ℤ) *
        ∫ U : Ortho n, f U * (∏ a, U.val (σ a) a) ∂μ
  have hdiv (x : ℝ) : x / 2 / (1 / 2) = x := by ring
  rw [positive_mass μ, integral_positive μ hf hfd, hdiv]
  congr 1
  let g (σ : Equiv.Perm (Idx n)) (U : Ortho n) : ℝ := f U * ∏ a, U.val (σ a) a
  have hg (σ : Equiv.Perm (Idx n)) : Integrable (g σ) μ := by
    apply integrable_bounded μ
    · exact cf.mul (continuous_entry_prod σ id)
    · intro U
      change |f U * ∏ a, U.val (σ a) a| ≤ 1
      rw [abs_mul]
      exact mul_le_one₀ (bf U) (abs_nonneg _) (entry_prod_bound σ id U)
  have heq (U : Ortho n) : f U * U.val.det =
      ∑ σ : Equiv.Perm (Idx n), (Equiv.Perm.sign σ : ℤ) * g σ U := by
    rw [Matrix.det_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp only [Units.smul_def, zsmul_eq_mul, g]
    ring
  simp_rw [heq]
  rw [integral_finsetSum _ (fun σ _ => (hg σ).const_mul _)]
  simp only [integral_const_mul, g]
