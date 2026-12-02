import OMAStatements.S_mo_427468

noncomputable section

open Real MeasureTheory ProbabilityTheory Filter Polynomial OMA.S_mo_427468
open scoped BigOperators Topology NNReal InnerProductSpace Matrix

private def gaussianPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

private instance (ι : Type*) [Fintype ι] : IsProbabilityMeasure (gaussianPi ι) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ι => gaussianReal 0 1))

/- The derivatives of the Gaussian moment-generating function give the moment polynomials. -/
private lemma iteratedDeriv_gaussian_mgf (v : ℝ) (k : ℕ) :
    iteratedDeriv k (fun x : ℝ => Real.exp (v * x ^ 2 / 2)) =
      fun x => (momentPoly v k).eval x * Real.exp (v * x ^ 2 / 2) := by
  induction k with
  | zero => simp [momentPoly]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (v * t ^ 2 / 2))
        (Real.exp (v * x ^ 2 / 2) * (v * x)) x := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using (hasDerivAt_id x).fun_pow 2
      have hp : HasDerivAt (fun t : ℝ => v * t ^ 2 / 2) (v * x) x := by
        have hcoef : v * (2 * x) / 2 = v * x := by ring
        rw [← hcoef]
        exact (hsq.const_mul v).div_const 2
      exact hp.exp
    have h := ((momentPoly v k).hasDerivAt x).mul hexp
    change HasDerivAt (fun t => (momentPoly v k).eval t * Real.exp (v * t ^ 2 / 2)) _ x at h
    rw [h.deriv]
    simp [momentPoly]
    ring

private lemma gaussian_moment (v : ℝ≥0) (k : ℕ) :
    (∫ x : ℝ, x ^ k ∂gaussianReal 0 v) = (momentPoly (v : ℝ) k).eval 0 := by
  have h := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v) (by simp) k
  rw [mgf_id_gaussianReal] at h
  simpa [iteratedDeriv_gaussian_mgf, Pi.pow_apply] using h.symm

private lemma tilt_pos (a : ℕ) : 0 < (tiltVar a : ℝ) := by
  change 0 < (1 + 2 * (a : ℝ))⁻¹
  positivity

/- Multiplication by the quadratic exponential changes the variance and the total mass. -/
private lemma gaussianPDF_tilt (a : ℕ) (x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (-(a : ℝ) * x ^ 2) =
      Real.sqrt (tiltVar a : ℝ) * gaussianPDFReal 0 (tiltVar a) x := by
  have hexp :
      -x ^ 2 / 2 + -(a : ℝ) * x ^ 2 = -x ^ 2 / (2 * (tiltVar a : ℝ)) := by
    change -x ^ 2 / 2 + -(a : ℝ) * x ^ 2 = -x ^ 2 / (2 * (1 + 2 * (a : ℝ))⁻¹)
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add, hexp, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi),
    mul_inv_rev, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (tilt_pos a)), one_mul]

private lemma integral_weighted_moment (a k : ℕ) :
    (∫ x : ℝ, x ^ k * Real.exp (-(a : ℝ) * x ^ 2) ∂gaussianReal 0 1) =
      momentValue a k := by
  have hv : tiltVar a ≠ 0 := by
    intro h
    simpa [h] using tilt_pos a
  rw [momentValue, ← gaussian_moment, ← integral_const_mul,
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0),
    integral_gaussianReal_eq_integral_smul hv]
  congr 1
  funext x
  simp only [smul_eq_mul]
  calc
    _ = (gaussianPDFReal 0 1 x * Real.exp (-(a : ℝ) * x ^ 2)) * x ^ k := by ring
    _ = _ := by rw [gaussianPDF_tilt]; ring

private lemma integrable_weighted_moment (a k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-(a : ℝ) * x ^ 2)) (gaussianReal 0 1) := by
  have hk : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
    simpa using
      (integrable_pow_mul_exp_of_mem_interior_integrableExpSet
        (X := id) (μ := gaussianReal 0 1) (v := 0) (by simp) k)
  apply hk.mono (by fun_prop)
  filter_upwards with x
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have he : Real.exp (-(a : ℝ) * x ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Nat.cast_nonneg a)) (sq_nonneg x))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left he (norm_nonneg (x ^ k))

private def weight {ι : Type*} [Fintype ι] (a : ℕ) (g : ι → ℝ) : ℝ :=
  Real.exp (-(a : ℝ) * ∑ i, g i ^ 2)

private lemma weighted_monomial {ι : Type*} [Fintype ι] (a : ℕ)
    (s : ι →₀ ℕ) (g : ι → ℝ) :
    (∏ i, g i ^ s i) * weight a g = ∏ i, g i ^ s i * Real.exp (-(a : ℝ) * g i ^ 2) := by
  rw [weight, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib]

private lemma continuous_aeval {ι : Type*} [Fintype ι] (p : MvPolynomial ι ℚ) :
    Continuous (fun g : ι → ℝ => MvPolynomial.aeval g p) := by
  simp_rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  fun_prop

private lemma integral_weighted_polynomial {ι : Type*} [Fintype ι] (a : ℕ)
    (p : MvPolynomial ι ℚ) :
    Integrable (fun g : ι → ℝ => MvPolynomial.aeval g p * weight a g) (gaussianPi ι) ∧
      (∫ g, MvPolynomial.aeval g p * weight a g ∂gaussianPi ι) = polyValue a p := by
  classical
  have h (s : ι →₀ ℕ) :
      Integrable (fun g : ι → ℝ =>
        ((p.coeff s : ℚ) : ℝ) * ∏ i, g i ^ s i * Real.exp (-(a : ℝ) * g i ^ 2)) (gaussianPi ι) :=
    (Integrable.fintype_prod (fun i => integrable_weighted_moment a (s i))).const_mul _
  have he (g : ι → ℝ) : MvPolynomial.aeval g p * weight a g =
      ∑ s ∈ p.support, ((p.coeff s : ℚ) : ℝ) *
        ∏ i, g i ^ s i * Real.exp (-(a : ℝ) * g i ^ 2) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro s _
    rw [mul_assoc, weighted_monomial]
    rfl
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun s _ => h s), ?_⟩
  rw [integral_finsetSum _ (fun s _ => h s)]
  unfold polyValue
  apply Finset.sum_congr rfl
  intro s _
  rw [integral_const_mul, gaussianPi,
    integral_fintype_prod_eq_prod (fun i (x : ℝ) => x ^ s i * Real.exp (-(a : ℝ) * x ^ 2))]
  simp only [integral_weighted_moment]

private def seriesEval {ι : Type*} [Fintype ι] (b : ℕ) (g : ι → ℝ) :
    (MvPolynomial ι ℚ)[X] →+* ℝ :=
  Polynomial.eval₂RingHom (MvPolynomial.aeval g).toRingHom (weight b g)

private lemma integral_series {ι : Type*} [Fintype ι] (b : ℕ) (P : (MvPolynomial ι ℚ)[X]) :
    Integrable (fun g : ι → ℝ => seriesEval b g P) (gaussianPi ι) ∧
      (∫ g, seriesEval b g P ∂gaussianPi ι) = polySeriesValue b P := by
  classical
  have he (g : ι → ℝ) : seriesEval b g P =
      ∑ t ∈ P.support, MvPolynomial.aeval g (P.coeff t) * weight (b * t) g := by
    simp only [seriesEval, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum, Polynomial.sum]
    apply Finset.sum_congr rfl
    intro t _
    congr 1
    simp only [weight, ← Real.exp_nat_mul, Nat.cast_mul]
    ring_nf
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun t _ => (integral_weighted_polynomial (b*t) _).1), ?_⟩
  rw [integral_finsetSum _ (fun t _ => (integral_weighted_polynomial (b*t) _).1)]
  simp only [polySeriesValue, (integral_weighted_polynomial _ _).2]

section Gram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def innerMatrix {n : ℕ} (u v : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ⟪u i, v j⟫_ℝ

private lemma innerMatrix_transpose {n : ℕ} (u v : Fin n → E) :
    (innerMatrix u v)ᵀ = innerMatrix v u := by
  ext i j
  exact real_inner_comm _ _

private lemma det_innerMatrix_sub_last {n : ℕ} (v w : Fin (n + 1) → E) (c : Fin n → ℝ) :
    (innerMatrix (Fin.snoc (fun i => v i.castSucc)
      (v (Fin.last n) - ∑ i : Fin n, c i • v i.castSucc)) w).det = (innerMatrix v w).det := by
  let c' : Fin (n+1) → ℝ := Fin.snoc (fun i => -c i) 1
  let A := innerMatrix v w
  have he : innerMatrix (Fin.snoc (fun i => v i.castSucc)
      (v (Fin.last n) - ∑ i : Fin n, c i • v i.castSucc)) w =
      A.updateRow (Fin.last n) (∑ k, c' k • A k) := by
    ext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [A, c', innerMatrix, Finset.sum_apply, Fin.sum_univ_castSucc, inner_add_left,
        inner_neg_left, sum_inner, real_inner_smul_left, sub_eq_add_neg, Finset.sum_neg_distrib,
        add_comm]
    · simp [A, innerMatrix]
  rw [he, Matrix.det_updateRow_sum]
  simp [c', A]

variable [FiniteDimensional ℝ E]

/- Subtracting the projection from the last vector preserves the Gram determinant and makes
   the last vector orthogonal to the preceding vectors. -/
private lemma det_gram_last {n : ℕ} (v : Fin (n + 1) → E) :
    (Matrix.gram ℝ v).det =
      (Matrix.gram ℝ (fun i : Fin n => v i.castSucc)).det *
        ‖v (Fin.last n) -
          (Submodule.span ℝ (Set.range fun i : Fin n => v i.castSucc)).starProjection
            (v (Fin.last n))‖ ^ 2 := by
  let V := Submodule.span ℝ (Set.range fun i : Fin n => v i.castSucc)
  let r := v (Fin.last n) - V.starProjection (v (Fin.last n))
  let u : Fin (n+1) → E := Fin.snoc (fun i : Fin n => v i.castSucc) r
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
    (V.starProjection_apply_mem (v (Fin.last n)))
  have hu (w : Fin (n+1) → E) : (innerMatrix u w).det = (innerMatrix v w).det := by
    simpa only [u, r, ← hc] using det_innerMatrix_sub_last v w c
  have hd : (Matrix.gram ℝ v).det = (Matrix.gram ℝ u).det := by
    change (innerMatrix v v).det = (innerMatrix u u).det
    calc
      _ = (innerMatrix u v).det := (hu v).symm
      _ = (innerMatrix v u).det := by rw [← innerMatrix_transpose u v, Matrix.det_transpose]
      _ = _ := (hu u).symm
  have hz (i : Fin n) : Matrix.gram ℝ u (Fin.last n) i.castSucc = 0 := by
    simp only [Matrix.gram_apply, u, Fin.snoc_last, Fin.snoc_castSucc, r]
    exact V.starProjection_inner_eq_zero _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hs : (Matrix.gram ℝ u).submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
      Matrix.gram ℝ (fun i : Fin n => v i.castSucc) := by
    ext i j
    simp [Matrix.gram_apply, u]
  have hsign : (-1 : ℝ) ^ (n + n) = 1 := by rw [← two_mul, pow_mul]; norm_num
  rw [hd, Matrix.det_succ_row _ (Fin.last n), Fin.sum_univ_castSucc, hs]
  simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.val_last, hsign,
    one_mul, Matrix.gram_apply, u, Fin.snoc_last, real_inner_self_eq_norm_sq]
  exact mul_comm _ _

private lemma norm_sub_projection_le_of_mem (V : Submodule ℝ E) (x y : E) (hy : y ∈ V) :
    ‖x - V.starProjection x‖ ≤ ‖x - y‖ := by
  rw [Submodule.starProjection_minimal]
  refine ciInf_le (f := fun z : V => ‖x - (z : E)‖) ?_ ⟨y, hy⟩
  exact ⟨0, by rintro _ ⟨z, rfl⟩; positivity⟩

private lemma norm_sub_projection_le (V : Submodule ℝ E) (x : E) :
    ‖x - V.starProjection x‖ ≤ ‖x‖ := by
  simpa only [sub_zero] using norm_sub_projection_le_of_mem V x 0 V.zero_mem

private lemma det_gram_le_prod {n : ℕ} (v : Fin n → E) :
    (Matrix.gram ℝ v).det ≤ ∏ i, ‖v i‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [det_gram_last, Fin.prod_univ_castSucc]
    exact mul_le_mul (ih _) (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_projection_le _ _) 2)
      (sq_nonneg _) (Finset.prod_nonneg fun _ _ => sq_nonneg _)

end Gram

private lemma eval_entry {d m : ℕ} (g : Samples d m) (i j : Fin (m+1)) :
    MvPolynomial.aeval g (entryPoly i j) = ⟪column g i, column g j⟫_ℝ := by
  simp only [entryPoly, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    PiLp.inner_apply, RCLike.inner_apply', RCLike.conj_to_real]
  apply Finset.sum_congr rfl
  intro k _
  change (((1 / ((k.val : ℚ) + 1) : ℚ) : ℝ) * g (i,k) * g (j,k)) =
    (g (i,k) / Real.sqrt ((k.val : ℝ)+1)) * (g (j,k) / Real.sqrt ((k.val : ℝ)+1))
  push_cast
  have h : 0 < (k.val : ℝ) + 1 := by positivity
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt h.le]
  ring

private lemma eval_subGram {d m k : ℕ} (g : Samples d m) (p : Fin k → Fin (m+1)) :
    MvPolynomial.aeval g (subGramPoly (d := d) p).det =
      (Matrix.gram ℝ (fun i => column g (p i))).det := by
  change (MvPolynomial.aeval g).toRingHom _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact eval_entry g (p i) (p j)

private def sampleResidual {d m : ℕ} (g : Samples d m) : ℝ :=
  let v := column g (Fin.last m)
  let x := ‖v‖⁻¹ • v
  ‖x - (spanBefore g).starProjection x‖ ^ 2

private lemma mean_eq_integral (d m : ℕ) :
    meanResidual d m = ∫ g : Samples d m, sampleResidual g ∂gaussianPi (Fin (m+1) × Fin d) := rfl

private lemma residual_nonneg {d m : ℕ} (g : Samples d m) : 0 ≤ sampleResidual g := by
  unfold sampleResidual
  positivity

private lemma residual_le_one {d m : ℕ} (g : Samples d m) : sampleResidual g ≤ 1 := by
  let v := column g (Fin.last m)
  have hx : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    by_cases h : ‖v‖ = 0 <;> simp [h]
  change ‖‖v‖⁻¹ • v - (spanBefore g).starProjection (‖v‖⁻¹ • v)‖ ^ 2 ≤ 1
  simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_projection_le (spanBefore g) (‖v‖⁻¹ • v)).trans hx) 2

private def gramNum {d m : ℕ} (g : Samples d m) : ℝ :=
  MvPolynomial.aeval g (numPoly d m)

private def gramDen {d m : ℕ} (g : Samples d m) : ℝ :=
  MvPolynomial.aeval g (denPoly d m)

private lemma gramDen_eq {d m : ℕ} (g : Samples d m) :
    gramDen g = (Matrix.gram ℝ (fun i : Fin m => column g i.castSucc)).det *
      ‖column g (Fin.last m)‖ ^ 2 := by
  rw [gramDen, denPoly, map_mul, eval_subGram, eval_entry, real_inner_self_eq_norm_sq]

private lemma gramNum_eq_mul_residual {d m : ℕ} (g : Samples d m) :
    gramNum g = gramDen g * sampleResidual g := by
  rw [gramNum, numPoly, eval_subGram, det_gram_last, gramDen_eq, mul_assoc]
  congr 1
  let v := column g (Fin.last m)
  change ‖v - (spanBefore g).starProjection v‖ ^ 2 = ‖v‖ ^ 2 * sampleResidual g
  by_cases hv : v = 0
  · rw [hv]; simp
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  change _ = ‖v‖ ^ 2 * ‖‖v‖⁻¹ • v - (spanBefore g).starProjection (‖v‖⁻¹ • v)‖ ^ 2
  rw [map_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

private lemma column_sq_le_sum {d m : ℕ} (g : Samples d m) (i : Fin (m+1)) :
    ‖column g i‖ ^ 2 ≤ ∑ t, g t ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← eval_entry, entryPoly, map_sum]
  calc
    _ ≤ ∑ j : Fin d, g (i,j) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
      change (((1 / ((j.val : ℚ) + 1) : ℚ) : ℝ) * g (i,j) * g (i,j)) ≤ _
      push_cast
      suffices g (i,j) ^ 2 / ((j.val : ℝ) + 1) ≤ g (i,j) ^ 2 by
        convert this using 1; ring
      exact div_le_self (sq_nonneg _) (by linarith [show (0 : ℝ) ≤ j.val by positivity])
    _ ≤ _ := by
      rw [Fintype.sum_prod_type]
      exact Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg (g (k,j)))
        (Finset.mem_univ i)

private lemma gramDen_nonneg {d m : ℕ} (g : Samples d m) : 0 ≤ gramDen g := by
  rw [gramDen_eq]
  exact mul_nonneg (Matrix.posSemidef_gram ℝ _).det_nonneg (sq_nonneg _)

private lemma damped_den_le_one {d m : ℕ} (g : Samples d m) :
    gramDen g * weight (m+1) g ≤ 1 := by
  let s : ℝ := ∑ t, g t ^ 2
  have h (i : Fin (m+1)) : ‖column g i‖ ^ 2 ≤ Real.exp s :=
    (column_sq_le_sum g i).trans (by linarith [Real.add_one_le_exp s])
  have hb : gramDen g ≤ Real.exp ((m+1 : ℕ) * s) := calc
    _ ≤ ∏ i : Fin (m+1), ‖column g i‖ ^ 2 := by
      rw [gramDen_eq, Fin.prod_univ_castSucc]
      exact mul_le_mul_of_nonneg_right (det_gram_le_prod _) (sq_nonneg _)
    _ ≤ ∏ _i : Fin (m+1), Real.exp s :=
      Finset.prod_le_prod (fun _ _ => sq_nonneg _) (fun i _ => h i)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
  calc
    _ ≤ Real.exp ((m+1 : ℕ) * s) * weight (m+1) g :=
      mul_le_mul_of_nonneg_right hb (Real.exp_nonneg _)
    _ = 1 := by rw [weight, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]

private lemma gaussianPi_absolutelyContinuous (n : ℕ) :
    gaussianPi (Fin n) ≪ (volume : Measure (Fin n → ℝ)) := by
  induction n with
  | zero =>
    rw [gaussianPi, Measure.pi_of_empty, Measure.volume_pi_eq_dirac]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hg : MeasurePreserving e (gaussianPi (Fin (n+1)))
        ((gaussianReal 0 1).prod (gaussianPi (Fin n))) :=
      measurePreserving_piFinSuccAbove (fun _ => gaussianReal 0 1) 0
    have hv : MeasurePreserving e (volume : Measure (Fin (n+1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
    have ha := ((gaussianReal_absolutelyContinuous 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0)).prod ih).map
      e.symm.measurable
    simpa only [(hg.symm e).map_eq, (hv.symm e).map_eq] using ha

private def scaleColumn (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] Ambient d where
  toFun x := WithLp.toLp 2 fun j => x j / Real.sqrt ((j.val : ℝ) + 1)
  map_add' x y := by
    ext j
    change (x j + y j) / _ = x j / _ + y j / _
    rw [add_div]
  map_smul' c x := by
    ext j
    change (c * x j) / _ = c * (x j / _)
    rw [mul_div_assoc]

private lemma scaleColumn_surjective (d : ℕ) : Function.Surjective (scaleColumn d) := by
  intro x
  refine ⟨fun j => x j * Real.sqrt ((j.val : ℝ) + 1), ?_⟩
  ext j
  change x j * Real.sqrt ((j.val : ℝ) + 1) / Real.sqrt ((j.val : ℝ) + 1) = x j
  exact mul_div_cancel_right₀ _ (by positivity)

private lemma ae_scaleColumn_not_mem {d : ℕ} (V : Submodule ℝ (Ambient d)) (hV : V ≠ ⊤) :
    ∀ᵐ x ∂gaussianPi (Fin d), scaleColumn d x ∉ V := by
  rw [ae_iff]
  push Not
  change gaussianPi (Fin d) (V.comap (scaleColumn d) : Set (Fin d → ℝ)) = 0
  apply gaussianPi_absolutelyContinuous d
  apply Measure.addHaar_submodule
  intro h
  apply hV
  rw [Submodule.eq_top_iff']
  intro y
  obtain ⟨x, rfl⟩ := scaleColumn_surjective d y
  change x ∈ V.comap (scaleColumn d)
  simp [h]

private def columnsLaw (d n : ℕ) : Measure (Fin n → Fin d → ℝ) :=
  Measure.pi fun _ => gaussianPi (Fin d)

private instance (d n : ℕ) : IsProbabilityMeasure (columnsLaw d n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n => gaussianPi (Fin d)))

private lemma curry_preserving (d n : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin d) ℝ)
      (gaussianPi (Fin n × Fin d)) (columnsLaw d n) := by
  let e := MeasurableEquiv.curry (Fin n) (Fin d) ℝ
  apply MeasurePreserving.symm e.symm
  refine ⟨e.symm.measurable, ?_⟩
  symm
  unfold gaussianPi
  apply Measure.pi_eq
  intro s hs
  rw [e.symm.map_apply]
  have hpre : e.symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun i : Fin n => Set.univ.pi (fun j : Fin d => s (i,j))) := by
    ext f
    simp [e, MeasurableEquiv.coe_curry_symm, Set.mem_pi, Prod.forall]
  rw [hpre, columnsLaw, Measure.pi_pi]
  simp_rw [gaussianPi, Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun x : Fin n × Fin d => gaussianReal 0 1 (s x))).symm

private lemma restrict_pi_preserving {ι κ A : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ] (f : ι ↪ κ) :
    MeasurePreserving (fun (g : κ → A) i => g (f i))
      (Measure.pi fun _ : κ => μ) (Measure.pi fun _ : ι => μ) := by
  classical
  refine ⟨by fun_prop, ?_⟩
  have hi : iIndepFun (fun (i : κ) (g : κ → A) => g i) (Measure.pi fun _ : κ => μ) :=
    iIndepFun_pi (μ := fun _ : κ => μ) (X := fun _ => id)
      (fun _ => measurable_id.aemeasurable)
  have he (i : ι) : (Measure.pi fun _ : κ => μ).map (fun g : κ → A => g (f i)) = μ :=
    (measurePreserving_eval (fun _ : κ => μ) (f i)).map_eq
  convert (hi.precomp f.injective).map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (f i)).aemeasurable) using 1
  simp only [he]

private lemma measurableSet_independent (d n : ℕ) :
    MeasurableSet {g : Fin n → Fin d → ℝ |
      LinearIndependent ℝ (fun i => scaleColumn d (g i))} := by
  classical
  have hc : Continuous (fun g : Fin n → Fin d → ℝ =>
      (Matrix.gram ℝ (fun i => scaleColumn d (g i))).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [Matrix.gram_apply]
    have h (k : Fin n) : Continuous (fun g : Fin n → Fin d → ℝ => scaleColumn d (g k)) :=
      (scaleColumn d).continuous_of_finiteDimensional.comp (continuous_apply k)
    exact (h i).inner (h j)
  have hz : IsClosed ({0} : Set ℝ) := isClosed_singleton
  simpa only [Set.preimage, Set.mem_singleton_iff, Set.compl_ofPred,
    Matrix.det_gram_ne_zero_iff_linearIndependent] using
    (hz.preimage hc).isOpen_compl.measurableSet

/- Conditional on an independent prefix, a fresh column avoids its proper span almost surely. -/
private lemma ae_independent_cols (d n : ℕ) (hnd : n ≤ d) :
    ∀ᵐ g ∂columnsLaw d n, LinearIndependent ℝ (fun i => scaleColumn d (g i)) := by
  induction n with
  | zero =>
    exact ae_of_all _ fun _ => linearIndependent_empty_type
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Fin d → ℝ) (Fin.last n)
    have he : MeasurePreserving e (columnsLaw d (n+1)) ((gaussianPi (Fin d)).prod (columnsLaw d n)) :=
      measurePreserving_piFinSuccAbove (fun _ => gaussianPi (Fin d)) (Fin.last n)
    let p : (Fin d → ℝ) × (Fin n → Fin d → ℝ) → Prop := fun z =>
      LinearIndependent ℝ (fun i => scaleColumn d (e.symm z i))
    have hm : MeasurableSet {z | p z} :=
      (measurableSet_independent d (n+1)).preimage e.symm.measurable
    have hp : ∀ᵐ z ∂(gaussianPi (Fin d)).prod (columnsLaw d n), p z := by
      apply (Measure.ae_prod_iff_ae_ae hm).2
      apply (Measure.ae_ae_comm hm).2
      filter_upwards [ih (by omega)] with g hg
      let V := Submodule.span ℝ (Set.range fun i => scaleColumn d (g i))
      have hV : V ≠ ⊤ := by
        intro h
        have hr : Module.finrank ℝ V = n := by
          dsimp only [V]
          rw [finrank_span_eq_card hg, Fintype.card_fin]
        rw [h, finrank_top, finrank_euclideanSpace_fin] at hr
        omega
      filter_upwards [ae_scaleColumn_not_mem V hV] with x hx
      have hl : e.symm (x,g) (Fin.last n) = x :=
        congrArg Prod.fst (e.apply_symm_apply (x,g))
      have hi (i : Fin n) : e.symm (x,g) i.castSucc = g i := by
        have h := congrFun (congrArg Prod.snd (e.apply_symm_apply (x,g))) i
        change e.symm (x,g) ((Fin.last n).succAbove i) = g i at h
        simpa using h
      change LinearIndependent ℝ (fun i => scaleColumn d (e.symm (x,g) i))
      rw [linearIndependent_finSucc']
      change LinearIndependent ℝ (fun i : Fin n => scaleColumn d (e.symm (x,g) i.castSucc)) ∧
        scaleColumn d (e.symm (x,g) (Fin.last n)) ∉
          Submodule.span ℝ (Set.range fun i : Fin n => scaleColumn d (e.symm (x,g) i.castSucc))
      simp only [hi, hl]
      exact ⟨hg, hx⟩
    simpa only [p, e.symm_apply_apply] using he.quasiMeasurePreserving.ae hp

private lemma ae_independent_columns {d m n : ℕ} (hnd : n ≤ d) (f : Fin n ↪ Fin (m+1)) :
    ∀ᵐ g : Samples d m ∂gaussianPi (Fin (m+1) × Fin d),
      LinearIndependent ℝ (fun i => column g (f i)) := by
  have h := (restrict_pi_preserving (gaussianPi (Fin d)) f).comp (curry_preserving d (m+1))
  exact h.quasiMeasurePreserving.ae (ae_independent_cols d n hnd)

private lemma ae_gramDen_pos {d m : ℕ} (h : m < d) :
    ∀ᵐ g : Samples d m ∂gaussianPi (Fin (m+1) × Fin d), 0 < gramDen g := by
  filter_upwards [ae_independent_columns (Nat.succ_le_of_lt h) (Function.Embedding.refl (Fin (m+1)))]
    with g hg
  have hprev : LinearIndependent ℝ (fun i : Fin m => column g i.castSucc) :=
    hg.comp Fin.castSucc (Fin.castSucc_injective m)
  have hdet := (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)).2 hprev
  rw [gramDen_eq]
  exact mul_pos (lt_of_le_of_ne (Matrix.posSemidef_gram ℝ _).det_nonneg hdet.symm)
    (pow_pos (norm_pos_iff.mpr (hg.ne_zero (Fin.last m))) _)

private lemma ae_residual_eq_zero {d m : ℕ} (h : d ≤ m) :
    ∀ᵐ g : Samples d m ∂gaussianPi (Fin (m+1) × Fin d), sampleResidual g = 0 := by
  let f : Fin d ↪ Fin (m+1) := (Fin.castLEEmb h).trans Fin.castSuccEmb
  filter_upwards [ae_independent_columns (le_refl d) f] with g hg
  have hs : Submodule.span ℝ (Set.range fun i => column g (f i)) = ⊤ :=
    hg.span_eq_top_of_card_eq_finrank' (by simp)
  have ht : spanBefore g = ⊤ := by
    rw [← top_le_iff, ← hs]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castLE h i, rfl⟩
  simp [sampleResidual, ht, Submodule.starProjection_top]

private lemma mean_zero_of_le {d m : ℕ} (h : d ≤ m) : meanResidual d m = 0 := by
  rw [mean_eq_integral, integral_congr_ae (ae_residual_eq_zero h), integral_zero]

private lemma mean_first {d : ℕ} (hd : 0 < d) : meanResidual d 0 = 1 := by
  have hs (g : Samples d 0) : spanBefore g = ⊥ := by simp [spanBefore]
  have hr : ∀ᵐ g : Samples d 0 ∂gaussianPi (Fin (0+1) × Fin d), sampleResidual g = 1 := by
    filter_upwards [ae_gramDen_pos hd] with g hg
    let v := column g (Fin.last 0)
    have hv : ‖v‖ ≠ 0 := by
      intro h
      rw [gramDen_eq] at hg
      change 0 < _ * ‖v‖ ^ 2 at hg
      simp [h] at hg
    change ‖‖v‖⁻¹ • v - (spanBefore g).starProjection (‖v‖⁻¹ • v)‖ ^ 2 = 1
    rw [hs, Submodule.starProjection_bot]
    simp only [zero_apply, sub_zero, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ ‖v‖⁻¹), inv_mul_cancel₀ hv, one_pow]
  rw [mean_eq_integral, integral_congr_ae hr]
  simp

private lemma integrable_residual (d m : ℕ) :
    Integrable (fun g : Samples d m => sampleResidual g) (gaussianPi (Fin (m+1) × Fin d)) := by
  by_cases h : m < d
  · have hm : Measurable (fun g : Samples d m => gramNum g / gramDen g) :=
      (continuous_aeval (numPoly d m)).measurable.div (continuous_aeval (denPoly d m)).measurable
    have he : (fun g : Samples d m => gramNum g / gramDen g)
        =ᵐ[gaussianPi (Fin (m+1) × Fin d)] fun g => sampleResidual g := by
      filter_upwards [ae_gramDen_pos h] with g hg
      rw [gramNum_eq_mul_residual, mul_comm, mul_div_cancel_right₀ _ hg.ne']
    apply (integrable_const (1 : ℝ)).mono' (hm.aestronglyMeasurable.congr he)
    exact ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg (residual_nonneg g)]
      exact residual_le_one g
  · have he : (fun g : Samples d m => sampleResidual g)
        =ᵐ[gaussianPi (Fin (m+1) × Fin d)] fun _ => 0 :=
      ae_residual_eq_zero (Nat.le_of_not_gt h)
    exact (integrable_const (0 : ℝ)).congr he.symm

/- Dropping the first predecessor couples consecutive ranks with the same test column. -/
private lemma mean_antitone (d : ℕ) : Antitone (meanResidual d) := by
  apply antitone_nat_of_succ_le
  intro m
  let e : (Fin (m+1) × Fin d) ↪ (Fin (m+2) × Fin d) :=
    (Fin.succEmb (m+1)).prodMap (Function.Embedding.refl (Fin d))
  let drop : Samples d (m+1) → Samples d m := fun g j => g (e j)
  have hp : MeasurePreserving drop (gaussianPi (Fin (m+2) × Fin d))
      (gaussianPi (Fin (m+1) × Fin d)) := restrict_pi_preserving (gaussianReal 0 1) e
  have hr (g : Samples d (m+1)) : sampleResidual g ≤ sampleResidual (drop g) := by
    have hs : spanBefore (drop g) ≤ spanBefore g := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨i.succ, rfl⟩
    let v := column g (Fin.last (m+1))
    let x := ‖v‖⁻¹ • v
    change ‖x - (spanBefore g).starProjection x‖ ^ 2 ≤
      ‖x - (spanBefore (drop g)).starProjection x‖ ^ 2
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_projection_le_of_mem (spanBefore g) x _ (hs (Submodule.starProjection_apply_mem _ _))) 2
  have hi := integrable_residual d m
  have hmap := integral_map hp.measurable.aemeasurable
    (show AEStronglyMeasurable (fun g : Samples d m => sampleResidual g) _ from
      hp.map_eq.symm ▸ hi.aestronglyMeasurable)
  rw [hp.map_eq] at hmap
  rw [mean_eq_integral, mean_eq_integral, hmap]
  exact integral_mono_ae (integrable_residual d (m+1)) (hp.integrable_comp_of_integrable hi)
    (ae_of_all _ hr)

/- The exponentially damped Gram denominator lies in the unit interval and is positive
   almost surely below full rank. -/
private def decay {d m : ℕ} (g : Samples d m) : ℝ :=
  1 - gramDen g * weight (m+1) g

private lemma decay_nonneg {d m : ℕ} (g : Samples d m) : 0 ≤ decay g :=
  sub_nonneg.mpr (damped_den_le_one g)

private lemma decay_le_one {d m : ℕ} (g : Samples d m) : decay g ≤ 1 :=
  sub_le_self _ (mul_nonneg (gramDen_nonneg g) (Real.exp_nonneg _))

private lemma eval_error {d m : ℕ} (g : Samples d m) (K : ℕ) :
    seriesEval (m+1) g (errorPoly (denPoly d m) K) = decay g ^ K := by
  simp only [errorPoly, map_pow, map_sub, map_one, map_mul, decay, gramDen]
  simp [seriesEval]

private lemma eval_lower {d m : ℕ} (g : Samples d m) (K : ℕ) :
    seriesEval (m+1) g (lowerPoly (numPoly d m) (denPoly d m) K) =
      sampleResidual g * (1 - decay g ^ K) := by
  have hC (p : MvPolynomial (Fin (m+1) × Fin d) ℚ) :
      seriesEval (m+1) g (C p) = MvPolynomial.aeval g p := by simp [seriesEval]
  have hX : seriesEval (m+1) g X = weight (m+1) g := by simp [seriesEval]
  simp only [lowerPoly, map_mul, map_sum, map_pow, map_sub, map_one, hC, hX]
  change gramNum g * weight (m+1) g * (∑ k ∈ Finset.range K, decay g ^ k) = _
  rw [gramNum_eq_mul_residual, ← geom_sum_mul_neg (decay g) K]
  unfold decay
  ring

private lemma mean_bounds {d m : ℕ} (K : ℕ) :
    lowerValue d m K ≤ meanResidual d m ∧
      meanResidual d m ≤ lowerValue d m K + errorValue d m K := by
  have hL := integral_series (m+1) (lowerPoly (numPoly d m) (denPoly d m) K)
  have hE := integral_series (m+1) (errorPoly (denPoly d m) K)
  have hR := integrable_residual d m
  have hl (g : Samples d m) :
      seriesEval (m+1) g (lowerPoly (numPoly d m) (denPoly d m) K) ≤ sampleResidual g := by
    rw [eval_lower]
    have hp : 0 ≤ decay g ^ K := pow_nonneg (decay_nonneg g) _
    exact mul_le_of_le_one_right (residual_nonneg g) (sub_le_self 1 hp)
  have hu (g : Samples d m) :
      sampleResidual g ≤ seriesEval (m+1) g (lowerPoly (numPoly d m) (denPoly d m) K) +
        seriesEval (m+1) g (errorPoly (denPoly d m) K) := by
    rw [eval_lower, eval_error]
    have hp := mul_le_of_le_one_left (pow_nonneg (decay_nonneg g) K) (residual_le_one g)
    nlinarith only [hp]
  change polySeriesValue _ _ ≤ meanResidual d m ∧
    meanResidual d m ≤ polySeriesValue _ _ + polySeriesValue _ _
  rw [← hL.2, ← hE.2, mean_eq_integral]
  refine ⟨integral_mono_ae hL.1 hR (ae_of_all _ hl), ?_⟩
  rw [← integral_add hL.1 hE.1]
  exact integral_mono_ae hR (hL.1.add hE.1) (ae_of_all _ hu)

private lemma errors_tendsto_zero {d m : ℕ} (h : m < d) :
    Tendsto (errorValue d m) atTop (𝓝 0) := by
  have hi (K : ℕ) :=
    integral_series (m+1) (errorPoly (denPoly d m) K)
  have hI (K : ℕ) : (∫ g : Samples d m, decay g ^ K ∂gaussianPi (Fin (m+1) × Fin d)) =
      errorValue d m K := by
    simpa only [eval_error, errorValue] using (hi K).2
  have hlim := tendsto_integral_of_dominated_convergence
    (μ := gaussianPi (Fin (m+1) × Fin d))
    (F := fun K (g : Samples d m) => decay g ^ K) (f := fun _ => (0 : ℝ))
    (fun _ => 1)
    (fun K => by simpa only [eval_error] using (hi K).1.aestronglyMeasurable)
    (integrable_const _)
    (fun K => ae_of_all _ fun g => by
      rw [Real.norm_of_nonneg (pow_nonneg (decay_nonneg g) _)]
      exact pow_le_one₀ (decay_nonneg g) (decay_le_one g))
    (by
      filter_upwards [ae_gramDen_pos h] with g hg
      have hh : decay g < 1 := sub_lt_self _ (mul_pos hg (Real.exp_pos _))
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (decay_nonneg g) hh)
  simpa only [hI, integral_zero] using hlim

theorem OMA.solution : type_of% @OMA.S_mo_427468.main := by
  exact ⟨fun _ => mean_first, fun _ _ => mean_zero_of_le, mean_antitone,
    fun _ _ h => ⟨mean_bounds, errors_tendsto_zero h⟩⟩
