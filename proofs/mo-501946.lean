import OMAStatements.S_mo_501946

open MeasureTheory

private lemma integrable_continuous_mul {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f g : C(X, ℝ)) : Integrable (fun x => f x * g x) μ :=
  (f.continuous.mul g.continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma mul_matrix_eq_integral {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {m p : ℕ} (u v : Fin m → C(X, ℝ)) (e : Fin p → C(X, ℝ))
    (C : Matrix (Fin p) (Fin m) ℝ)
    (h_eq : ∀ j y, u j y = ∑ k, C k j * e k y) :
    (Matrix.of (fun i k => ∫ x, v i x * e k x ∂μ)) * C =
      Matrix.of (fun i j => ∫ x, v i x * u j x ∂μ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply]
  calc
    ∑ k, (∫ x, v i x * e k x ∂μ) * C k j
        = ∑ k, ∫ x, v i x * (C k j * e k x) ∂μ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← integral_mul_const]
          congr 1; ext x; ring
    _ = ∫ x, ∑ k, v i x * (C k j * e k x) ∂μ := by
          rw [← integral_finsetSum]
          intro k _
          have hfun : (fun x => v i x * (C k j * e k x)) = fun x => C k j * (v i x * e k x) := by
            ext x; ring
          rw [hfun]
          exact (integrable_continuous_mul μ (v i) (e k)).const_mul (C k j)
    _ = ∫ x, v i x * u j x ∂μ := by
          congr 1; ext x
          rw [← Finset.mul_sum, ← h_eq j x]

theorem OMA.solution : type_of% @OMA.S_mo_501946.main := by
  intro X _ _ _ _ μ _ m n u v u' v' h
  let W : Submodule ℝ C(X, ℝ) := Submodule.span ℝ (Set.range u ∪ Set.range u')
  have : FiniteDimensional ℝ W :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range u).union (Set.finite_range u'))
  let b := Module.finBasis ℝ W
  let p := Module.finrank ℝ W
  let e : Fin p → C(X, ℝ) := fun k => (b k : C(X, ℝ))
  have hu : ∀ i, u i ∈ W := fun i =>
    Submodule.subset_span (Or.inl (Set.mem_range_self i))
  have hu' : ∀ j, u' j ∈ W := fun j =>
    Submodule.subset_span (Or.inr (Set.mem_range_self j))
  let C : Matrix (Fin p) (Fin m) ℝ := fun k i => b.repr ⟨u i, hu i⟩ k
  let D : Matrix (Fin m) (Fin p) ℝ := Matrix.of (fun i k => ∫ x, v i x * e k x ∂μ)
  let C' : Matrix (Fin p) (Fin n) ℝ := fun k j => b.repr ⟨u' j, hu' j⟩ k
  let D' : Matrix (Fin n) (Fin p) ℝ := Matrix.of (fun j k => ∫ x, v' j x * e k x ∂μ)
  have h_u_eq : ∀ i y, u i y = ∑ k, C k i * e k y := by
    intro i y
    have hsum : (⟨u i, hu i⟩ : W) = ∑ k, C k i • b k := (b.sum_repr ⟨u i, hu i⟩).symm
    have hcoe := congr_arg (fun (w : W) => (w : C(X, ℝ)) y) hsum
    simpa [e, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using hcoe
  have h_u'_eq : ∀ j y, u' j y = ∑ k, C' k j * e k y := by
    intro j y
    have hsum : (⟨u' j, hu' j⟩ : W) = ∑ k, C' k j • b k := (b.sum_repr ⟨u' j, hu' j⟩).symm
    have hcoe := congr_arg (fun (w : W) => (w : C(X, ℝ)) y) hsum
    simpa [e, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using hcoe
  have hDC : D * C = Matrix.of (fun i j => ∫ x, v i x * u j x ∂μ) :=
    mul_matrix_eq_integral μ u v e C h_u_eq
  have hD'C' : D' * C' = Matrix.of (fun i j => ∫ x, v' i x * u' j x ∂μ) :=
    mul_matrix_eq_integral μ u' v' e C' h_u'_eq
  have h_coeff : ∀ x k, ∑ i, C k i * v i x = ∑ j, C' k j * v' j x := by
    intro x k
    have h_lin : (∑ k', (∑ i, C k' i * v i x) • b k') =
        (∑ k', (∑ j, C' k' j * v' j x) • b k') := by
      ext y
      have hy := h x y
      simp only [h_u_eq, h_u'_eq] at hy
      have hL : (∑ k', (∑ i, C k' i * v i x) * e k' y) = ∑ i, (∑ k', C k' i * e k' y) * v i x := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k' _ => by ring
      have hR : (∑ k', (∑ j, C' k' j * v' j x) * e k' y) = ∑ j, (∑ k', C' k' j * e k' y) * v' j x := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k' _ => by ring
      have hcoe : ∀ (c : Fin p → ℝ), ((∑ k', c k' • b k' : W) : C(X, ℝ)) y = ∑ k', c k' * e k' y := by
        intro c
        simp [e, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
      rw [hcoe, hcoe, hL, hR, hy]
    have hrepr := congr_arg (fun w => b.repr w k) h_lin
    simp only [map_sum, map_smul, b.repr_self, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hrepr
    exact hrepr
  have hCD : C * D = C' * D' := by
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.of_apply, D, D']
    calc
      ∑ i, C k₁ i * ∫ x, v i x * e k₂ x ∂μ
          = ∑ i, ∫ x, C k₁ i * (v i x * e k₂ x) ∂μ := by
            refine Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
      _ = ∫ x, ∑ i, C k₁ i * (v i x * e k₂ x) ∂μ := by
            rw [← integral_finsetSum]
            intro i _
            exact (integrable_continuous_mul μ (v i) (e k₂)).const_mul (C k₁ i)
      _ = ∫ x, (∑ i, C k₁ i * v i x) * e k₂ x ∂μ := by
            congr 1; ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∫ x, (∑ j, C' k₁ j * v' j x) * e k₂ x ∂μ := by
            congr 1; ext x; rw [h_coeff x k₁]
      _ = ∫ x, ∑ j, C' k₁ j * (v' j x * e k₂ x) ∂μ := by
            congr 1; ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j, ∫ x, C' k₁ j * (v' j x * e k₂ x) ∂μ := by
            rw [integral_finsetSum]
            intro j _
            exact (integrable_continuous_mul μ (v' j) (e k₂)).const_mul (C' k₁ j)
      _ = ∑ j, C' k₁ j * ∫ x, v' j x * e k₂ x ∂μ := by
            refine Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  simp only [OMA.S_mo_501946.kernelDet]
  rw [← hDC, ← hD'C', Matrix.det_one_add_mul_comm D C, hCD, ← Matrix.det_one_add_mul_comm D' C']
