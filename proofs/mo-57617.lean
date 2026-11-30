import OMAStatements.S_mo_57617

/-!
Proof of the Toeplitz-determinant formula for the Laplace transform of the
unitary eigenangle squared-distance distribution via the Vandermonde identity
and Fubini's theorem, together with the fractional Laplace integral formula
for odd moments and the rank-one SU(2) and SO(2) evaluations.
-/

namespace MO57617Proof

open OMA.S_mo_57617 MeasureTheory Set Filter Topology Real

/-! ### Part A: Rank-one SU(2) and SO(2) moments -/

private lemma specialOrthogonalTwoMoment_eq (k : ℕ) :
    specialOrthogonalTwoMoment k = (Real.sqrt 2 * Real.pi) ^ k / (k + 1 : ℝ) := by
  unfold specialOrthogonalTwoMoment
  have hpow : (fun θ : ℝ => (Real.sqrt 2 * θ) ^ k) = fun θ : ℝ => Real.sqrt 2 ^ k * θ ^ k := by
    ext θ
    exact mul_pow (Real.sqrt 2) θ k
  rw [hpow, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
    sub_zero]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [mul_pow]
  field_simp
  ring

private lemma specialUnitaryTwoMoment_one_eq :
    specialUnitaryTwoMoment 1 = Real.pi / Real.sqrt 2 := by
  unfold specialUnitaryTwoMoment
  simp only [pow_one]
  have hmul : (fun θ : ℝ => Real.sqrt 2 * θ * Real.sin θ ^ 2) =
      fun θ : ℝ => Real.sqrt 2 * (θ * Real.sin θ ^ 2) := by
    ext θ
    ring
  rw [hmul, intervalIntegral.integral_const_mul]
  let F : ℝ → ℝ := fun θ => θ ^ 2 / 4 - θ * Real.sin (2 * θ) / 4 - Real.cos (2 * θ) / 8
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt F (θ * Real.sin θ ^ 2) θ := by
    intro θ _
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 4) (2 * θ / 4) θ := by
      simpa using ((hasDerivAt_pow 2 θ).div_const 4)
    have hsin2 : HasDerivAt (fun x : ℝ => Real.sin (2 * x)) (Real.cos (2 * θ) * 2) θ := by
      simpa using ((hasDerivAt_id θ).const_mul 2).sin
    have h2 : HasDerivAt (fun x : ℝ => x * Real.sin (2 * x) / 4)
        ((1 * Real.sin (2 * θ) + θ * (Real.cos (2 * θ) * 2)) / 4) θ := by
      exact ((hasDerivAt_id θ).mul hsin2).div_const 4
    have hcos2 : HasDerivAt (fun x : ℝ => Real.cos (2 * x)) (-Real.sin (2 * θ) * 2) θ := by
      simpa using ((hasDerivAt_id θ).const_mul 2).cos
    have h3 : HasDerivAt (fun x : ℝ => Real.cos (2 * x) / 8) ((-Real.sin (2 * θ) * 2) / 8) θ :=
      hcos2.div_const 8
    have hcomb := (h1.sub h2).sub h3
    refine hcomb.congr_deriv ?_
    have hcos_double : Real.cos (2 * θ) = 1 - 2 * Real.sin θ ^ 2 := by
      rw [Real.cos_two_mul', Real.cos_sq']
      ring
    rw [hcos_double]
    ring
  have hint : IntervalIntegrable (fun θ : ℝ => θ * Real.sin θ ^ 2) volume 0 Real.pi :=
    (Continuous.mul continuous_id (Real.continuous_sin.pow 2)).intervalIntegrable 0 Real.pi
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [heval]
  have hF0 : F 0 = -1 / 8 := by simp [F]; norm_num
  have hFpi : F Real.pi = Real.pi ^ 2 / 4 - 1 / 8 := by
    simp [F, Real.sin_two_mul, Real.cos_two_mul]
    ring
  rw [hFpi, hF0]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrt2 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  nlinarith [hsq2]

/-! ### Part B: Heine / Andréief Toeplitz determinant identity -/

private lemma complex_vandermonde_pair (a b : ℝ) :
    (Complex.exp (Complex.I * b) - Complex.exp (Complex.I * a)) *
      (Complex.exp (-Complex.I * b) - Complex.exp (-Complex.I * a)) =
    ((2 - 2 * Real.cos (a - b) : ℝ) : ℂ) := by
  have hmul1 : Complex.exp (Complex.I * b) * Complex.exp (-Complex.I * b) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hmul2 : Complex.exp (Complex.I * a) * Complex.exp (-Complex.I * a) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hmul3 : Complex.exp (Complex.I * b) * Complex.exp (-Complex.I * a) =
      Complex.exp (-Complex.I * (a - b)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hmul4 : Complex.exp (Complex.I * a) * Complex.exp (-Complex.I * b) =
      Complex.exp (Complex.I * (a - b)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hcos : Complex.exp (Complex.I * ↑(a - b)) + Complex.exp (-Complex.I * ↑(a - b)) =
      2 * ((Real.cos (a - b) : ℝ) : ℂ) := by
    have hp := Complex.exp_mul_I (a - b : ℝ)
    have hm := Complex.exp_mul_I (-(a - b) : ℝ)
    have hp' : Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) =
        Complex.cos ((a - b : ℝ) : ℂ) + Complex.sin ((a - b : ℝ) : ℂ) * Complex.I := by
      simpa [mul_comm] using hp
    have hm' : Complex.exp (-Complex.I * ((a - b : ℝ) : ℂ)) =
        Complex.cos ((a - b : ℝ) : ℂ) - Complex.sin ((a - b : ℝ) : ℂ) * Complex.I := by
      have harg : -Complex.I * ((a - b : ℝ) : ℂ) = ((-(a - b) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [harg, hm, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      ring
    rw [hp', hm']
    simp [Complex.ofReal_cos]
    ring
  calc
    (Complex.exp (Complex.I * b) - Complex.exp (Complex.I * a)) *
        (Complex.exp (-Complex.I * b) - Complex.exp (-Complex.I * a))
      = Complex.exp (Complex.I * b) * Complex.exp (-Complex.I * b) -
          Complex.exp (Complex.I * b) * Complex.exp (-Complex.I * a) -
          Complex.exp (Complex.I * a) * Complex.exp (-Complex.I * b) +
          Complex.exp (Complex.I * a) * Complex.exp (-Complex.I * a) := by ring
    _ = 2 - (Complex.exp (Complex.I * ↑(a - b)) + Complex.exp (-Complex.I * ↑(a - b))) := by
        rw [hmul1, hmul2, hmul3, hmul4]
        push_cast
        ring
    _ = ((2 - 2 * Real.cos (a - b) : ℝ) : ℂ) := by
        rw [hcos]
        push_cast
        ring

private lemma ofReal_eigenangleWeight_eq_vandermonde {n : ℕ} (θ : Fin n → ℝ) :
    ((eigenangleWeight θ : ℝ) : ℂ) =
      (Matrix.vandermonde (fun i : Fin n => Complex.exp (Complex.I * θ i))).det *
      (Matrix.vandermonde (fun i : Fin n => Complex.exp (-Complex.I * θ i))).det := by
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, ← Finset.prod_mul_distrib]
  have hIoi : ∀ i : Fin n, Finset.Ioi i = Finset.univ.filter (i < ·) := by
    intro i
    ext j
    simp
  simp_rw [hIoi, eigenangleWeight, Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (complex_vandermonde_pair (θ i) (θ j)).symm

private lemma ofReal_eigenangleWeight_eq_sum {n : ℕ} (θ : Fin n → ℝ) :
    ((eigenangleWeight θ : ℝ) : ℂ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ j : Fin n, Complex.exp (Complex.I * (((σ j).val : ℝ) - (τ j).val) * θ j) := by
  rw [ofReal_eigenangleWeight_eq_vandermonde]
  rw [← Matrix.det_transpose (Matrix.vandermonde (fun i : Fin n => Complex.exp (Complex.I * θ i))),
    ← Matrix.det_transpose (Matrix.vandermonde (fun i : Fin n => Complex.exp (-Complex.I * θ i)))]
  rw [Matrix.det_apply, Matrix.det_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, Units.smul_def, zsmul_eq_mul]
  simp_rw [← Complex.exp_nat_mul]
  have hprod : (∏ i : Fin n, Complex.exp (((σ i).val : ℂ) * (Complex.I * θ i))) *
      (∏ i : Fin n, Complex.exp (((τ i).val : ℂ) * (-Complex.I * θ i))) =
      ∏ j : Fin n, Complex.exp (Complex.I * (((σ j).val : ℝ) - (τ j).val) * θ j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have heq : (((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : Fin n, Complex.exp (((σ i).val : ℂ) * (Complex.I * θ i))) *
      (((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ i : Fin n, Complex.exp (((τ i).val : ℂ) * (-Complex.I * θ i))) =
      ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℂ) *
        ((∏ i : Fin n, Complex.exp (((σ i).val : ℂ) * (Complex.I * θ i))) *
          ∏ i : Fin n, Complex.exp (((τ i).val : ℂ) * (-Complex.I * θ i))) := by
    ring
  rw [heq, hprod]

private lemma integral_Icc_exp_mul_exp_I (t a : ℝ) :
    ∫ u in Icc (-Real.pi) Real.pi,
      ((Real.exp (-t * u ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * a * u) =
    ((∫ u in (-Real.pi)..Real.pi, Real.exp (-t * u ^ 2) * Real.cos (a * u) : ℝ) : ℂ) := by
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  have hsplit : (fun u : ℝ => ((Real.exp (-t * u ^ 2) : ℝ) : ℂ) * Complex.exp (Complex.I * a * u)) =
      fun u : ℝ => ((Real.exp (-t * u ^ 2) * Real.cos (a * u) : ℝ) : ℂ) +
        Complex.I * ((Real.exp (-t * u ^ 2) * Real.sin (a * u) : ℝ) : ℂ) := by
    ext u
    have hmul : Complex.I * (a : ℂ) * (u : ℂ) = ((a * u : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hmul, Complex.exp_mul_I]
    push_cast
    ring
  rw [hsplit]
  have hcont1 : Continuous (fun u : ℝ => ((Real.exp (-t * u ^ 2) * Real.cos (a * u) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))
  have hcont2 : Continuous (fun u : ℝ => Complex.I * ((Real.exp (-t * u ^ 2) * Real.sin (a * u) : ℝ) : ℂ)) :=
    continuous_const.mul (Complex.continuous_ofReal.comp
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
  rw [intervalIntegral.integral_add (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul]
  have hodd : ∫ u in (-Real.pi)..Real.pi, Real.exp (-t * u ^ 2) * Real.sin (a * u) = 0 := by
    have hneg := intervalIntegral.integral_comp_neg
      (fun u : ℝ => Real.exp (-t * u ^ 2) * Real.sin (a * u)) (a := -Real.pi) (b := Real.pi)
    simp only [neg_neg, even_two, Even.neg_pow, mul_neg, Real.sin_neg,
      intervalIntegral.integral_neg] at hneg
    linarith
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hodd]
  simp

private lemma isCompact_angleBox (n : ℕ) : IsCompact (angleBox n) :=
  isCompact_univ_pi fun _ => isCompact_Icc

private lemma isFiniteMeasure_angleBox (n : ℕ) :
    IsFiniteMeasure (volume.restrict (angleBox n)) :=
  isFiniteMeasure_restrict.mpr (isCompact_angleBox n).measure_lt_top.ne

private lemma restrict_angleBox_eq_pi (n : ℕ) :
    (volume.restrict (angleBox n) : Measure (Fin n → ℝ)) =
      Measure.pi (fun _ : Fin n => volume.restrict (Icc (-Real.pi) Real.pi)) := by
  change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
    (Set.univ.pi fun _ => Icc (-Real.pi) Real.pi) = _
  exact Measure.restrict_pi_pi _ _

private lemma continuous_eigenangleWeight {n : ℕ} :
    Continuous (eigenangleWeight (n := n)) := by
  unfold eigenangleWeight
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  refine continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp ?_))
  exact (continuous_apply i).sub (continuous_apply j)

private lemma continuous_squaredDistance {n : ℕ} :
    Continuous (squaredDistance (n := n)) := by
  unfold squaredDistance
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

private lemma unitaryMean_exp_eq_toeplitzLaplace (n : ℕ) (t : ℝ) :
    unitaryMean n (fun θ => Real.exp (-t * squaredDistance θ)) = toeplitzLaplace n t := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    ∫ u in (-Real.pi)..Real.pi, Real.exp (-t * u ^ 2) * Real.cos (((i.val : ℝ) - j.val) * u)
  have hC :
      (∫ θ in angleBox n, ((Real.exp (-t * squaredDistance θ) * eigenangleWeight θ : ℝ) : ℂ)) =
        (n.factorial : ℂ) * ((Matrix.det A : ℝ) : ℂ) := by
    have hfun : (fun θ : Fin n → ℝ => ((Real.exp (-t * squaredDistance θ) * eigenangleWeight θ : ℝ) : ℂ)) =
        fun θ : Fin n → ℝ => ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ j : Fin n, ((Real.exp (-t * (θ j) ^ 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((σ j).val : ℝ) - (τ j).val) * θ j) := by
      ext θ
      have hexp_prod : Real.exp (-t * squaredDistance θ) =
          ∏ j : Fin n, Real.exp (-t * (θ j) ^ 2) := by
        unfold squaredDistance
        rw [Finset.mul_sum, Real.exp_sum]
      rw [Complex.ofReal_mul, hexp_prod, ofReal_eigenangleWeight_eq_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [mul_left_comm]
      congr 1
      rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    rw [hfun]
    have hint_term : ∀ σ τ : Equiv.Perm (Fin n),
        IntegrableOn (fun θ : Fin n → ℝ =>
          ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ j : Fin n, ((Real.exp (-t * (θ j) ^ 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((σ j).val : ℝ) - (τ j).val) * θ j))
          (angleBox n) := by
      intro σ τ
      refine ContinuousOn.integrableOn_compact (isCompact_angleBox n) ?_
      refine Continuous.continuousOn ?_
      refine continuous_const.mul (continuous_finsetProd _ fun j _ => ?_)
      refine (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul ((continuous_apply j).pow 2)))).mul ?_
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply j)))
    rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hint_term σ τ]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        (∫ θ in angleBox n, ∑ τ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ j : Fin n, ((Real.exp (-t * (θ j) ^ 2) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (((σ j).val : ℝ) - (τ j).val) * θ j)) =
        ∑ τ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ j : Fin n, ((A (σ j) (τ j) : ℝ) : ℂ) := by
      intro σ
      rw [integral_finsetSum _ fun τ _ => hint_term σ τ]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [integral_const_mul, restrict_angleBox_eq_pi]
      have _ : ∀ _ : Fin n, SigmaFinite (volume.restrict (Icc (-Real.pi) Real.pi)) :=
        fun _ => inferInstance
      rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun j (x : ℝ) =>
        ((Real.exp (-t * x ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((σ j).val : ℝ) - (τ j).val) * x))]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      have h1 := integral_Icc_exp_mul_exp_I t (((σ j).val : ℝ) - (τ j).val)
      simpa [A] using h1
    simp_rw [hinner]
    rw [Finset.sum_comm]
    have hreindex : ∀ τ : Equiv.Perm (Fin n),
        (∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ j : Fin n, ((A (σ j) (τ j) : ℝ) : ℂ)) =
        ((Matrix.det A : ℝ) : ℂ) := by
      intro τ
      let e := Equiv.mulRight τ
      rw [← Equiv.sum_comp e]
      have hterm : ∀ ρ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign (e ρ) : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ j : Fin n, ((A ((e ρ) j) (τ j) : ℝ) : ℂ) =
          ((Equiv.Perm.sign ρ : ℤ) : ℂ) * ∏ i : Fin n, ((A (ρ i) i : ℝ) : ℂ) := by
        intro ρ
        have hsign : ((Equiv.Perm.sign (e ρ) : ℤ) * (Equiv.Perm.sign τ : ℤ) : ℂ) =
            ((Equiv.Perm.sign ρ : ℤ) : ℂ) := by
          have hz : (Equiv.Perm.sign (e ρ) : ℤ) * (Equiv.Perm.sign τ : ℤ) =
              (Equiv.Perm.sign ρ : ℤ) := by
            change (Equiv.Perm.sign (ρ * τ) : ℤ) * (Equiv.Perm.sign τ : ℤ) = (Equiv.Perm.sign ρ : ℤ)
            rw [map_mul, Units.val_mul, mul_assoc]
            rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
          exact_mod_cast hz
        have hprod : (∏ j : Fin n, ((A ((e ρ) j) (τ j) : ℝ) : ℂ)) =
            ∏ i : Fin n, ((A (ρ i) i : ℝ) : ℂ) := by
          have heval : ∀ j : Fin n, (e ρ) j = ρ (τ j) := fun j => rfl
          simp_rw [heval]
          exact Equiv.prod_comp τ (fun i => ((A (ρ i) i : ℝ) : ℂ))
        exact congr_arg₂ (· * ·) hsign hprod
      simp_rw [hterm]
      rw [Matrix.det_apply]
      push_cast
      refine Finset.sum_congr rfl fun ρ _ => ?_
      simp [Units.smul_def, zsmul_eq_mul]
    simp_rw [hreindex, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  have hR : ∫ θ in angleBox n, Real.exp (-t * squaredDistance θ) * eigenangleWeight θ =
      (n.factorial : ℝ) * Matrix.det A := by
    apply Complex.ofReal_injective
    have hC' : ((∫ θ in angleBox n, Real.exp (-t * squaredDistance θ) * eigenangleWeight θ : ℝ) : ℂ) =
        (n.factorial : ℂ) * ((Matrix.det A : ℝ) : ℂ) := by
      rw [← hC]
      exact (integral_ofReal (𝕜 := ℂ) (f := fun θ : Fin n → ℝ =>
        Real.exp (-t * squaredDistance θ) * eigenangleWeight θ)).symm
    exact_mod_cast hC'
  unfold unitaryMean toeplitzLaplace
  rw [hR]
  have hdet_smul : Matrix.det (fun i j : Fin n => A i j / (2 * Real.pi)) =
      (2 * Real.pi)⁻¹ ^ n * Matrix.det A := by
    have heq : (fun i j : Fin n => A i j / (2 * Real.pi)) = (2 * Real.pi)⁻¹ • A := by
      ext i j
      simp [div_eq_inv_mul]
    rw [heq, Matrix.det_smul, Fintype.card_fin]
  rw [show (fun i j : Fin n =>
      (∫ θ in (-Real.pi)..Real.pi,
        Real.exp (-t * θ ^ 2) * Real.cos (((i.val : ℝ) - j.val) * θ)) / (2 * Real.pi)) =
      (fun i j : Fin n => A i j / (2 * Real.pi)) from rfl]
  rw [hdet_smul]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_eq_mul_inv, mul_inv, ← inv_pow, ← mul_assoc _ ((2 * Real.pi)⁻¹ ^ n) _]
  field_simp [hpi, hfac]

/-! ### Part C: Repeated differentiation under the integral sign -/

private noncomputable def unitWeight (n : ℕ) (θ : Fin n → ℝ) : ℝ :=
  eigenangleWeight θ / ((2 * Real.pi) ^ n * (n.factorial : ℝ))

private lemma eigenangleWeight_nonneg {n : ℕ} (θ : Fin n → ℝ) : 0 ≤ eigenangleWeight θ := by
  unfold eigenangleWeight
  refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_
  linarith [Real.cos_le_one (θ i - θ j)]

private lemma eigenangleWeight_le {n : ℕ} (θ : Fin n → ℝ) :
    eigenangleWeight θ ≤ (4 : ℝ) ^ (n * n) := by
  unfold eigenangleWeight
  have hterm : ∀ i j : Fin n, 2 - 2 * Real.cos (θ i - θ j) ≤ 4 := by
    intro i j
    linarith [Real.neg_one_le_cos (θ i - θ j)]
  have hinner : ∀ i : Fin n,
      (∏ j ∈ Finset.univ.filter (i < ·), (2 - 2 * Real.cos (θ i - θ j))) ≤ (4 : ℝ) ^ n := by
    intro i
    have hle := Finset.prod_le_prod (s := Finset.univ.filter (i < ·))
      (f := fun j => 2 - 2 * Real.cos (θ i - θ j)) (g := fun _ => (4 : ℝ))
      (fun j _ => by linarith [Real.cos_le_one (θ i - θ j)])
      (fun j _ => hterm i j)
    rw [Finset.prod_const] at hle
    have hcard : (Finset.univ.filter (i < ·)).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (i < ·)
    exact hle.trans (pow_le_pow_right₀ (by norm_num) hcard)
  have houter := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin n)))
    (f := fun i => ∏ j ∈ Finset.univ.filter (i < ·), (2 - 2 * Real.cos (θ i - θ j)))
    (g := fun _ => (4 : ℝ) ^ n)
    (fun i _ => Finset.prod_nonneg fun j _ => by linarith [Real.cos_le_one (θ i - θ j)])
    (fun i _ => hinner i)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at houter
  exact houter

private lemma unitWeight_nonneg {n : ℕ} (θ : Fin n → ℝ) : 0 ≤ unitWeight n θ := by
  unfold unitWeight
  have hden : 0 ≤ (2 * Real.pi) ^ n * (n.factorial : ℝ) := by positivity
  exact div_nonneg (eigenangleWeight_nonneg θ) hden

private lemma unitWeight_le {n : ℕ} (θ : Fin n → ℝ) :
    unitWeight n θ ≤ (4 : ℝ) ^ (n * n) / ((2 * Real.pi) ^ n * (n.factorial : ℝ)) := by
  unfold unitWeight
  have hden : 0 ≤ (2 * Real.pi) ^ n * (n.factorial : ℝ) := by positivity
  exact div_le_div_of_nonneg_right (eigenangleWeight_le θ) hden

private lemma squaredDistance_nonneg {n : ℕ} (θ : Fin n → ℝ) : 0 ≤ squaredDistance θ :=
  Finset.sum_nonneg fun i _ => sq_nonneg (θ i)

private lemma squaredDistance_le {n : ℕ} {θ : Fin n → ℝ} (hθ : θ ∈ angleBox n) :
    squaredDistance θ ≤ (n : ℝ) * Real.pi ^ 2 := by
  unfold squaredDistance
  have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), (θ i) ^ 2 ≤ Real.pi ^ 2 := by
    intro i _
    have hi : θ i ∈ Icc (-Real.pi) Real.pi := hθ i (Set.mem_univ i)
    have habs : |θ i| ≤ Real.pi := abs_le.mpr hi
    nlinarith [sq_abs (θ i), abs_nonneg (θ i), Real.pi_pos]
  calc
    ∑ i : Fin n, (θ i) ^ 2 ≤ ∑ _i : Fin n, Real.pi ^ 2 := Finset.sum_le_sum hle
    _ = (n : ℝ) * Real.pi ^ 2 := by simp [Fintype.card_fin]

private noncomputable def laplaceDeriv (n m : ℕ) (t : ℝ) : ℝ :=
  ∫ θ in angleBox n, (-squaredDistance θ) ^ m * Real.exp (-t * squaredDistance θ) * unitWeight n θ

private lemma toeplitzLaplace_eq_laplaceDeriv_zero (n : ℕ) (t : ℝ) :
    toeplitzLaplace n t = laplaceDeriv n 0 t := by
  rw [← unitaryMean_exp_eq_toeplitzLaplace]
  unfold unitaryMean laplaceDeriv unitWeight
  rw [← integral_div]
  congr 1
  ext θ
  simp only [pow_zero, one_mul]
  ring

private lemma hasDerivAt_laplaceDeriv (n m : ℕ) (t₀ : ℝ) :
    HasDerivAt (laplaceDeriv n m) (laplaceDeriv n (m + 1) t₀) t₀ := by
  let μ : Measure (Fin n → ℝ) := volume.restrict (angleBox n)
  have _ : IsFiniteMeasure μ := isFiniteMeasure_angleBox n
  let F : ℝ → (Fin n → ℝ) → ℝ := fun t θ =>
    (-squaredDistance θ) ^ m * Real.exp (-t * squaredDistance θ) * unitWeight n θ
  let F' : ℝ → (Fin n → ℝ) → ℝ := fun t θ =>
    (-squaredDistance θ) ^ (m + 1) * Real.exp (-t * squaredDistance θ) * unitWeight n θ
  let Cw : ℝ := (4 : ℝ) ^ (n * n) / ((2 * Real.pi) ^ n * (n.factorial : ℝ))
  let B : ℝ := ((n : ℝ) * Real.pi ^ 2) ^ (m + 1) *
    Real.exp ((|t₀| + 1) * ((n : ℝ) * Real.pi ^ 2)) * Cw
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) μ := by
    refine Filter.Eventually.of_forall fun t => ?_
    refine (Continuous.aestronglyMeasurable ?_)
    refine ((continuous_squaredDistance.neg.pow m).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_squaredDistance))).mul ?_
    exact continuous_eigenangleWeight.div_const _
  have hF_int : Integrable (F t₀) μ := by
    refine ContinuousOn.integrableOn_compact (isCompact_angleBox n) (Continuous.continuousOn ?_)
    refine ((continuous_squaredDistance.neg.pow m).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_squaredDistance))).mul ?_
    exact continuous_eigenangleWeight.div_const _
  have hF'_meas : AEStronglyMeasurable (F' t₀) μ := by
    refine Continuous.aestronglyMeasurable ?_
    refine ((continuous_squaredDistance.neg.pow (m + 1)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_squaredDistance))).mul ?_
    exact continuous_eigenangleWeight.div_const _
  have h_bound : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball t₀ 1, ‖F' t θ‖ ≤ B := by
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc)] with θ hθ
    intro t ht
    have ht_abs : |t| ≤ |t₀| + 1 := by
      have hdist : |t - t₀| < 1 := by simpa [Real.dist_eq] using ht
      linarith [abs_sub_abs_le_abs_sub t t₀]
    have hsd0 : 0 ≤ squaredDistance θ := squaredDistance_nonneg θ
    have hsd_le : squaredDistance θ ≤ (n : ℝ) * Real.pi ^ 2 := squaredDistance_le hθ
    have hexp_le : Real.exp (-t * squaredDistance θ) ≤
        Real.exp ((|t₀| + 1) * ((n : ℝ) * Real.pi ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      calc
        -t * squaredDistance θ ≤ |t| * squaredDistance θ :=
          mul_le_mul_of_nonneg_right (neg_le_abs t) hsd0
        _ ≤ (|t₀| + 1) * ((n : ℝ) * Real.pi ^ 2) :=
          mul_le_mul ht_abs hsd_le hsd0 (by positivity)
    have hpow_norm : ‖(-squaredDistance θ) ^ (m + 1)‖ ≤ ((n : ℝ) * Real.pi ^ 2) ^ (m + 1) := by
      rw [Real.norm_eq_abs, abs_pow, abs_neg, abs_of_nonneg hsd0]
      exact pow_le_pow_left₀ hsd0 hsd_le (m + 1)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (unitWeight_nonneg θ)]
    have h1 : |(-squaredDistance θ) ^ (m + 1)| * Real.exp (-t * squaredDistance θ) ≤
        ((n : ℝ) * Real.pi ^ 2) ^ (m + 1) * Real.exp ((|t₀| + 1) * ((n : ℝ) * Real.pi ^ 2)) :=
      mul_le_mul hpow_norm hexp_le (Real.exp_pos _).le (by positivity)
    exact mul_le_mul h1 (unitWeight_le θ) (unitWeight_nonneg θ) (by positivity)
  have h_diff : ∀ᵐ θ ∂μ, ∀ t ∈ Metric.ball t₀ 1, HasDerivAt (fun s => F s θ) (F' t θ) t := by
    refine Filter.Eventually.of_forall fun θ t _ => ?_
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (-s * squaredDistance θ))
        (Real.exp (-t * squaredDistance θ) * (-squaredDistance θ)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -s * squaredDistance θ) (-squaredDistance θ) t := by
        simpa using ((hasDerivAt_id t).neg.mul_const (squaredDistance θ))
      exact hlin.exp
    have hmul := (hexp.const_mul ((-squaredDistance θ) ^ m)).mul_const (unitWeight n θ)
    refine hmul.congr_deriv ?_
    simp only [F', pow_succ]
    ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound
    (integrable_const B) h_diff).2

private lemma iteratedDeriv_toeplitzLaplace (n : ℕ) :
    ∀ (m : ℕ) (t : ℝ), iteratedDeriv m (toeplitzLaplace n) t = laplaceDeriv n m t
  | 0, t => by
    rw [iteratedDeriv_zero]
    exact toeplitzLaplace_eq_laplaceDeriv_zero n t
  | m + 1, t => by
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv m (toeplitzLaplace n) = laplaceDeriv n m := by
      ext s
      exact iteratedDeriv_toeplitzLaplace n m s
    rw [hfun]
    exact (hasDerivAt_laplaceDeriv n m t).deriv

private lemma oddMomentIntegrand_eq_integral (n m : ℕ) (t : ℝ) :
    oddMomentIntegrand n m t =
      ∫ θ in angleBox n, (squaredDistance θ) ^ m *
        ((1 - Real.exp (-t * squaredDistance θ)) / t ^ (3 / 2 : ℝ)) * unitWeight n θ := by
  unfold oddMomentIntegrand
  rw [iteratedDeriv_toeplitzLaplace n m 0, iteratedDeriv_toeplitzLaplace n m t]
  have hint0 : IntegrableOn
      (fun θ : Fin n → ℝ => (-squaredDistance θ) ^ m * Real.exp (-0 * squaredDistance θ) * unitWeight n θ)
      (angleBox n) := by
    refine ContinuousOn.integrableOn_compact (isCompact_angleBox n) (Continuous.continuousOn ?_)
    refine ((continuous_squaredDistance.neg.pow m).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_squaredDistance))).mul ?_
    exact continuous_eigenangleWeight.div_const _
  have hintt : IntegrableOn
      (fun θ : Fin n → ℝ => (-squaredDistance θ) ^ m * Real.exp (-t * squaredDistance θ) * unitWeight n θ)
      (angleBox n) := by
    refine ContinuousOn.integrableOn_compact (isCompact_angleBox n) (Continuous.continuousOn ?_)
    refine ((continuous_squaredDistance.neg.pow m).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_squaredDistance))).mul ?_
    exact continuous_eigenangleWeight.div_const _
  unfold laplaceDeriv
  rw [← integral_sub hint0 hintt, ← integral_const_mul, ← integral_div]
  congr 1
  ext θ
  have hneg : (-1 : ℝ) ^ m * (-squaredDistance θ) ^ m = (squaredDistance θ) ^ m := by
    rw [← mul_pow]
    ring
  have hexp0 : Real.exp (-0 * squaredDistance θ) = 1 := by simp
  rw [hexp0]
  calc
    (-1 : ℝ) ^ m * ((-squaredDistance θ) ^ m * 1 * unitWeight n θ -
        (-squaredDistance θ) ^ m * Real.exp (-t * squaredDistance θ) * unitWeight n θ) /
        t ^ (3 / 2 : ℝ)
      = ((-1 : ℝ) ^ m * (-squaredDistance θ) ^ m) *
          ((1 - Real.exp (-t * squaredDistance θ)) / t ^ (3 / 2 : ℝ)) * unitWeight n θ := by
        ring
    _ = (squaredDistance θ) ^ m * ((1 - Real.exp (-t * squaredDistance θ)) / t ^ (3 / 2 : ℝ)) *
          unitWeight n θ := by
        rw [hneg]

/-! ### Part D: Fractional Laplace identity and Fubini for odd moments -/

private lemma integrableOn_Ioc_rpow_neg_half :
    IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Ioc 0 1) := by
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hi

private lemma integrableOn_Ioi_rpow_neg_three_halves :
    IntegrableOn (fun t : ℝ => t ^ (-3 / 2 : ℝ)) (Ioi 1) :=
  integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)

private noncomputable def fracDom (M t : ℝ) : ℝ :=
  if t ≤ 1 then M * t ^ (-1 / 2 : ℝ) else t ^ (-3 / 2 : ℝ)

private lemma integrableOn_fracDom (M : ℝ) : IntegrableOn (fracDom M) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro ht
      by_cases h : t ≤ 1
      · left; exact ⟨ht, h⟩
      · right; exact lt_of_not_ge h
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · linarith
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have h1 : IntegrableOn (fun t : ℝ => M * t ^ (-1 / 2 : ℝ)) (Ioc 0 1) :=
      integrableOn_Ioc_rpow_neg_half.const_mul M
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioc
    simp [fracDom, ht.2]
  · refine integrableOn_Ioi_rpow_neg_three_halves.congr_fun ?_ measurableSet_Ioi
    intro t ht
    rw [mem_Ioi] at ht
    simp [fracDom, not_le.mpr ht]

private lemma frac_integrand_nonneg {a t : ℝ} (_ha : 0 ≤ a) (ht : 0 < t) :
    0 ≤ (1 - Real.exp (-t * a)) / t ^ (3 / 2 : ℝ) := by
  have hexp : Real.exp (-t * a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  exact div_nonneg (by linarith) (Real.rpow_nonneg ht.le _)

private lemma frac_integrand_le_fracDom {a M t : ℝ} (_ha : 0 ≤ a) (haM : a ≤ M) (ht : 0 < t) :
    (1 - Real.exp (-t * a)) / t ^ (3 / 2 : ℝ) ≤ fracDom M t := by
  unfold fracDom
  split_ifs with h1
  · have hlin : 1 - Real.exp (-t * a) ≤ t * a := by
      linarith [Real.add_one_le_exp (-t * a)]
    have hdiv : (t * a) / t ^ (3 / 2 : ℝ) = a * t ^ (-1 / 2 : ℝ) := by
      have h32 : t ^ (3 / 2 : ℝ) = t * t ^ (1 / 2 : ℝ) := by
        calc
          t ^ (3 / 2 : ℝ) = t ^ ((1 : ℝ) + 1 / 2) := by norm_num
          _ = t ^ (1 : ℝ) * t ^ (1 / 2 : ℝ) := Real.rpow_add ht 1 (1 / 2)
          _ = t * t ^ (1 / 2 : ℝ) := by simp
      rw [h32, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg ht.le]
      have ht0 : t ≠ 0 := ht.ne'
      have hrt0 : t ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
      field_simp
    calc
      (1 - Real.exp (-t * a)) / t ^ (3 / 2 : ℝ) ≤ (t * a) / t ^ (3 / 2 : ℝ) :=
        div_le_div_of_nonneg_right hlin (Real.rpow_nonneg ht.le _)
      _ = a * t ^ (-1 / 2 : ℝ) := hdiv
      _ ≤ M * t ^ (-1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right haM (Real.rpow_nonneg ht.le _)
  · have hexp : 0 ≤ Real.exp (-t * a) := (Real.exp_pos _).le
    have hnum : 1 - Real.exp (-t * a) ≤ 1 := by linarith
    have hdiv : (1 : ℝ) / t ^ (3 / 2 : ℝ) = t ^ (-3 / 2 : ℝ) := by
      rw [show (-3 / 2 : ℝ) = -(3 / 2) by norm_num, Real.rpow_neg ht.le, one_div]
    calc
      (1 - Real.exp (-t * a)) / t ^ (3 / 2 : ℝ) ≤ 1 / t ^ (3 / 2 : ℝ) :=
        div_le_div_of_nonneg_right hnum (Real.rpow_nonneg ht.le _)
      _ = t ^ (-3 / 2 : ℝ) := hdiv

private lemma integral_Ioi_rpow_neg_half_mul_exp :
    ∫ u in Ioi (0 : ℝ), u ^ (-1 / 2 : ℝ) * Real.exp (-u) = Real.sqrt Real.pi := by
  have himg : (fun x : ℝ => x ^ 2) '' Ioi 0 = Ioi 0 := by
    ext u
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact sq_pos_of_pos hx
    · intro hu
      refine ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun y : ℝ => y ^ 2) (2 * x) (Ioi 0) x := by
    intro x _
    simpa using (hasDerivAt_pow 2 x).hasDerivWithinAt
  have hinj : InjOn (fun x : ℝ => x ^ 2) (Ioi (0 : ℝ)) := by
    intro x hx y hy hxy
    have hx0 : 0 ≤ x := le_of_lt hx
    have hy0 : 0 ≤ y := le_of_lt hy
    nlinarith [sq_nonneg (x - y)]
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj (fun u : ℝ => u ^ (-1 / 2 : ℝ) * Real.exp (-u))
  rw [himg] at hchg
  rw [hchg]
  have heq : Set.EqOn
      (fun x : ℝ => |2 * x| • ((x ^ 2) ^ (-1 / 2 : ℝ) * Real.exp (-(x ^ 2))))
      (fun x : ℝ => 2 * Real.exp (-1 * x ^ 2)) (Ioi 0) := by
    intro x hx
    have hxpos : 0 < x := hx
    have h2x : |2 * x| = 2 * x := abs_of_pos (by linarith)
    have hrpow : (x ^ 2) ^ (-1 / 2 : ℝ) = x⁻¹ := by
      rw [show x ^ 2 = x ^ (2 : ℝ) by norm_cast]
      rw [← Real.rpow_mul hxpos.le]
      norm_num
      exact Real.rpow_neg_one x
    dsimp only
    rw [smul_eq_mul, h2x, hrpow]
    have hxne : x ≠ 0 := hxpos.ne'
    calc
      2 * x * (x⁻¹ * Real.exp (-(x ^ 2))) = 2 * (x * x⁻¹) * Real.exp (-1 * x ^ 2) := by
        ring_nf
      _ = 2 * Real.exp (-1 * x ^ 2) := by rw [mul_inv_cancel₀ hxne, mul_one]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, integral_gaussian_Ioi 1]
  simp
  ring

private lemma integrableOn_rpow_neg_half_mul_exp :
    IntegrableOn (fun u : ℝ => u ^ (-1 / 2 : ℝ) * Real.exp (-u)) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro ht
      by_cases h : t ≤ 1
      · left; exact ⟨ht, h⟩
      · right; exact lt_of_not_ge h
    · rintro (⟨ht, _⟩ | ht)
      · exact ht
      · linarith
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · refine integrableOn_Ioc_rpow_neg_half.mono' ?_ ?_
    · refine ((Measurable.pow_const measurable_id _).mul
        (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 < u := hu.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le _),
        abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      simpa using mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hu0.le _)
  · refine integrableOn_Ioi_rpow_neg_three_halves.mono' ?_ ?_
    · refine ((Measurable.pow_const measurable_id _).mul
        (Real.continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu1 : 1 < u := hu
      have hu0 : 0 < u := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le _),
        abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-u) ≤ u⁻¹ := by
        have hle : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
        rw [Real.exp_neg, inv_eq_one_div, inv_eq_one_div]
        exact one_div_le_one_div_of_le hu0 hle
      have hrpow_eq : u ^ (-1 / 2 : ℝ) * u⁻¹ = u ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_neg_one u, ← Real.rpow_add hu0]
        congr 1
        norm_num
      calc
        u ^ (-1 / 2 : ℝ) * Real.exp (-u) ≤ u ^ (-1 / 2 : ℝ) * u⁻¹ :=
          mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hu0.le _)
        _ = u ^ (-3 / 2 : ℝ) := hrpow_eq

private lemma integral_Ioi_frac_one :
    ∫ u in Ioi (0 : ℝ), (1 - Real.exp (-u)) / u ^ (3 / 2 : ℝ) = 2 * Real.sqrt Real.pi := by
  let F : ℝ → ℝ := fun u => if u = 0 then 0 else -2 * u ^ (-1 / 2 : ℝ) * (1 - Real.exp (-u))
  let f1 : ℝ → ℝ := fun u => (1 - Real.exp (-u)) / u ^ (3 / 2 : ℝ)
  let f2 : ℝ → ℝ := fun u => 2 * (u ^ (-1 / 2 : ℝ) * Real.exp (-u))
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min 1 ((ε / 2) ^ 2), lt_min zero_lt_one (sq_pos_of_pos (half_pos hε)), ?_⟩
    intro u hu hdist
    have hu0 : 0 ≤ u := hu
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, Real.dist_eq, sub_zero]
    rcases eq_or_lt_of_le hu0 with rfl | hupos
    · simpa [F] using hε
    · have hF_eq : F u = -2 * u ^ (-1 / 2 : ℝ) * (1 - Real.exp (-u)) := if_neg hupos.ne'
      have h1exp : 0 ≤ 1 - Real.exp (-u) := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu0)]
      have h1exp_le : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
      have hrpow_mul : u ^ (-1 / 2 : ℝ) * u = u ^ (1 / 2 : ℝ) := by
        conv_rhs => rw [show (1 / 2 : ℝ) = (-1 / 2 : ℝ) + 1 by norm_num]
        rw [Real.rpow_add hupos, Real.rpow_one]
      have habs : |F u| ≤ 2 * u ^ (1 / 2 : ℝ) := by
        rw [hF_eq, abs_mul, abs_mul, abs_neg, abs_two,
          abs_of_nonneg (Real.rpow_nonneg hu0 _), abs_of_nonneg h1exp, mul_assoc]
        calc
          2 * (u ^ (-1 / 2 : ℝ) * (1 - Real.exp (-u))) ≤ 2 * (u ^ (-1 / 2 : ℝ) * u) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1exp_le (Real.rpow_nonneg hu0 _)) (by norm_num)
          _ = 2 * u ^ (1 / 2 : ℝ) := by rw [hrpow_mul]
      have hudist : u < (ε / 2) ^ 2 := by
        have hlt := lt_of_lt_of_le hdist (min_le_right _ _)
        rwa [Real.dist_eq, sub_zero, abs_of_pos hupos] at hlt
      have hsqrt : u ^ (1 / 2 : ℝ) < ε / 2 := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_lt' (half_pos hε)).mpr hudist
      linarith
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt F (f1 u - f2 u) u := by
    intro u hu
    have hupos : 0 < u := hu
    have hF_nhds : F =ᶠ[𝓝 u] fun x : ℝ => -2 * x ^ (-1 / 2 : ℝ) * (1 - Real.exp (-x)) := by
      filter_upwards [Ioi_mem_nhds hupos] with x hx
      exact if_neg (ne_of_gt hx)
    have hrpow : HasDerivAt (fun x : ℝ => x ^ (-1 / 2 : ℝ)) ((-1 / 2 : ℝ) * u ^ ((-1 / 2 : ℝ) - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hupos.ne')
    have hexp : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-u)) u :=
      ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u).neg.exp).congr_deriv (by simp)
    have hprod := (hrpow.const_mul (-2 : ℝ)).mul hexp
    refine hprod.congr_of_eventuallyEq hF_nhds |>.congr_deriv ?_
    have hexp32 : u ^ ((-1 / 2 : ℝ) - 1) = (u ^ (3 / 2 : ℝ))⁻¹ := by
      rw [show (-1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num, Real.rpow_neg hupos.le]
    rw [hexp32]
    simp only [f1, f2]
    ring
  have hf1_int : IntegrableOn f1 (Ioi 0) := by
    refine (integrableOn_fracDom 1).mono' ?_ ?_
    · refine (((continuous_const.sub (Real.continuous_exp.comp continuous_neg)).measurable).div
        (Measurable.pow_const measurable_id _)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      dsimp only [f1]
      rw [Real.norm_eq_abs, abs_of_nonneg (by
        simpa [mul_one] using frac_integrand_nonneg zero_le_one hu0)]
      simpa [mul_one] using frac_integrand_le_fracDom (a := 1) (M := 1) (t := u) zero_le_one le_rfl hu0
  have hf2_int : IntegrableOn f2 (Ioi 0) := integrableOn_rpow_neg_half_mul_exp.const_mul 2
  have htend : Tendsto F atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    refine ⟨max 1 ((2 / ε) ^ 2 + 1), fun u hu => ?_⟩
    have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu
    have hupos : 0 < u := by linarith
    have hF_eq : F u = -2 * u ^ (-1 / 2 : ℝ) * (1 - Real.exp (-u)) := if_neg hupos.ne'
    have h1exp0 : 0 ≤ 1 - Real.exp (-u) := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hupos.le)]
    have h1exp1 : 1 - Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
    have habs : |F u| ≤ 2 * u ^ (-1 / 2 : ℝ) := by
      rw [hF_eq, abs_mul, abs_mul, abs_neg, abs_two,
        abs_of_nonneg (Real.rpow_nonneg hupos.le _), abs_of_nonneg h1exp0]
      simpa using mul_le_mul_of_nonneg_left h1exp1 (by positivity : 0 ≤ 2 * u ^ (-1 / 2 : ℝ))
    have hbig : (2 / ε) ^ 2 < u := by
      have hle := le_trans (le_max_right _ _) hu
      linarith
    have hsqrt : 2 / ε < Real.sqrt u := (Real.lt_sqrt (by positivity)).mpr hbig
    have hrpow : u ^ (-1 / 2 : ℝ) = (Real.sqrt u)⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hupos.le, ← Real.sqrt_eq_rpow]
    have hlt : 2 * u ^ (-1 / 2 : ℝ) < ε := by
      rw [hrpow]
      have hrt0 : 0 < Real.sqrt u := Real.sqrt_pos.mpr hupos
      calc
        2 * (Real.sqrt u)⁻¹ = 2 / Real.sqrt u := by rw [div_eq_mul_inv]
        _ < 2 / (2 / ε) := div_lt_div_of_pos_left (by norm_num) (by positivity) hsqrt
        _ = ε := by field_simp
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt habs hlt
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv (hf1_int.sub hf2_int) htend
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc
  rw [integral_sub hf1_int hf2_int] at hftc
  have hf2_eval : ∫ u in Ioi (0 : ℝ), f2 u = 2 * Real.sqrt Real.pi := by
    simp only [f2]
    rw [integral_const_mul, integral_Ioi_rpow_neg_half_mul_exp]
  linarith

private lemma integral_Ioi_frac {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t * a)) / t ^ (3 / 2 : ℝ) =
      2 * Real.sqrt Real.pi * Real.sqrt a := by
  rcases eq_or_lt_of_le ha with rfl | hapos
  · simp
  · have himg : (fun t : ℝ => a * t) '' Ioi 0 = Ioi 0 := by
      ext u
      simp only [mem_image, mem_Ioi]
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact mul_pos hapos ht
      · intro hu
        refine ⟨u / a, div_pos hu hapos, ?_⟩
        field_simp [hapos.ne']
    have hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => a * x) a (Ioi 0) t := by
      intro t _
      simpa using ((hasDerivAt_id t).const_mul a).hasDerivWithinAt
    have hinj : InjOn (fun t : ℝ => a * t) (Ioi (0 : ℝ)) := by
      intro x _ y _ hxy
      exact mul_left_cancel₀ hapos.ne' hxy
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hderiv hinj (fun u : ℝ => (1 - Real.exp (-u)) / u ^ (3 / 2 : ℝ))
    rw [himg, integral_Ioi_frac_one] at hchg
    have heq : Set.EqOn
        (fun t : ℝ => |a| • ((1 - Real.exp (-(a * t))) / (a * t) ^ (3 / 2 : ℝ)))
        (fun t : ℝ => a ^ (-1 / 2 : ℝ) * ((1 - Real.exp (-t * a)) / t ^ (3 / 2 : ℝ))) (Ioi 0) := by
      intro t ht
      have htpos : 0 < t := ht
      dsimp only
      rw [smul_eq_mul, abs_of_pos hapos, Real.mul_rpow hapos.le htpos.le]
      have ha_pow : a / a ^ (3 / 2 : ℝ) = a ^ (-1 / 2 : ℝ) := by
        have h32 : a ^ (3 / 2 : ℝ) = a * a ^ (1 / 2 : ℝ) := by
          conv_lhs => rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num]
          rw [Real.rpow_add hapos, Real.rpow_one]
        rw [h32, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hapos.le]
        field_simp [hapos.ne']
      rw [mul_comm a t]
      calc
        a * ((1 - Real.exp (-(t * a))) / (a ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ)))
          = (a / a ^ (3 / 2 : ℝ)) * ((1 - Real.exp (-t * a)) / t ^ (3 / 2 : ℝ)) := by ring
        _ = a ^ (-1 / 2 : ℝ) * ((1 - Real.exp (-t * a)) / t ^ (3 / 2 : ℝ)) := by rw [ha_pow]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul] at hchg
    have ha_pos_pow : (a ^ (-1 / 2 : ℝ))⁻¹ = Real.sqrt a := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hapos.le, inv_inv,
        ← Real.sqrt_eq_rpow]
    have hmul := congrArg (fun x => (a ^ (-1 / 2 : ℝ))⁻¹ * x) hchg
    have hcancel : (a ^ (-1 / 2 : ℝ))⁻¹ *
        (a ^ (-1 / 2 : ℝ) * ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t * a)) / t ^ (3 / 2 : ℝ)) =
        ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-t * a)) / t ^ (3 / 2 : ℝ) := by
      rw [← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos hapos _).ne', one_mul]
    rw [hcancel, ← mul_assoc, ha_pos_pow] at hmul
    linarith

private lemma oddMoment_part (n m : ℕ) :
    IntegrableOn (oddMomentIntegrand n m) (Ioi 0) ∧
      unitaryMean n (fun θ => Real.sqrt (squaredDistance θ) ^ (2 * m + 1)) =
        (∫ t in Ioi (0 : ℝ), oddMomentIntegrand n m t) / (2 * Real.sqrt Real.pi) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let ν : Measure (Fin n → ℝ) := volume.restrict (angleBox n)
  have _ : IsFiniteMeasure ν := isFiniteMeasure_angleBox n
  let M : ℝ := (n : ℝ) * Real.pi ^ 2
  let Cw : ℝ := (4 : ℝ) ^ (n * n) / ((2 * Real.pi) ^ n * (n.factorial : ℝ))
  have hM : 0 ≤ M := by positivity
  have hCw : 0 ≤ Cw := by positivity
  let G : ℝ × (Fin n → ℝ) → ℝ := fun p =>
    (squaredDistance p.2) ^ m * ((1 - Real.exp (-p.1 * squaredDistance p.2)) / p.1 ^ (3 / 2 : ℝ)) *
      unitWeight n p.2
  have hG_meas : AEStronglyMeasurable G (μ.prod ν) := by
    refine Measurable.aestronglyMeasurable ?_
    have hsd : Measurable (fun p : ℝ × (Fin n → ℝ) => squaredDistance p.2) :=
      continuous_squaredDistance.measurable.comp measurable_snd
    have hnum : Measurable (fun p : ℝ × (Fin n → ℝ) => 1 - Real.exp (-p.1 * squaredDistance p.2)) :=
      measurable_const.sub (Real.continuous_exp.measurable.comp (measurable_fst.neg.mul hsd))
    have hden : Measurable (fun p : ℝ × (Fin n → ℝ) => p.1 ^ (3 / 2 : ℝ)) :=
      measurable_fst.pow_const (3 / 2 : ℝ)
    have hw : Measurable (fun p : ℝ × (Fin n → ℝ) => unitWeight n p.2) :=
      (continuous_eigenangleWeight.div_const _).measurable.comp measurable_snd
    exact ((hsd.pow_const m).mul (hnum.div hden)).mul hw
  have hdom_int : Integrable (fun p : ℝ × (Fin n → ℝ) => (M ^ m * Cw * fracDom M p.1) * (1 : ℝ)) (μ.prod ν) :=
    ((integrableOn_fracDom M).const_mul (M ^ m * Cw)).mul_prod (integrable_const (1 : ℝ))
  have hG_int : Integrable G (μ.prod ν) := by
    refine hdom_int.mono' hG_meas ?_
    have hae : ∀ᵐ p ∂(μ.prod ν), p ∈ Ioi (0 : ℝ) ×ˢ angleBox n := by
      have hprod : μ.prod ν = (volume.prod volume).restrict (Ioi (0 : ℝ) ×ˢ angleBox n) :=
        Measure.prod_restrict (Ioi (0 : ℝ)) (angleBox n)
      rw [hprod]
      exact ae_restrict_mem (measurableSet_Ioi.prod (MeasurableSet.univ_pi fun _ => measurableSet_Icc))
    filter_upwards [hae] with p hp
    rcases hp with ⟨hp1, hp2⟩
    have hsd0 : 0 ≤ squaredDistance p.2 := squaredDistance_nonneg p.2
    have hsd_le : squaredDistance p.2 ≤ M := squaredDistance_le hp2
    have hfrac0 : 0 ≤ (1 - Real.exp (-p.1 * squaredDistance p.2)) / p.1 ^ (3 / 2 : ℝ) :=
      frac_integrand_nonneg hsd0 hp1
    have hfrac_le : (1 - Real.exp (-p.1 * squaredDistance p.2)) / p.1 ^ (3 / 2 : ℝ) ≤ fracDom M p.1 :=
      frac_integrand_le_fracDom hsd0 hsd_le hp1
    have hw0 : 0 ≤ unitWeight n p.2 := unitWeight_nonneg p.2
    have hw_le : unitWeight n p.2 ≤ Cw := unitWeight_le p.2
    have hG0 : 0 ≤ G p := by
      dsimp only [G]
      exact mul_nonneg (mul_nonneg (pow_nonneg hsd0 m) hfrac0) hw0
    rw [Real.norm_eq_abs, abs_of_nonneg hG0, mul_one]
    have hpow_le : (squaredDistance p.2) ^ m ≤ M ^ m := pow_le_pow_left₀ hsd0 hsd_le m
    have hfracDom0 : 0 ≤ fracDom M p.1 := le_trans hfrac0 hfrac_le
    calc
      (squaredDistance p.2) ^ m * ((1 - Real.exp (-p.1 * squaredDistance p.2)) / p.1 ^ (3 / 2 : ℝ)) *
          unitWeight n p.2
        ≤ M ^ m * fracDom M p.1 * Cw :=
          mul_le_mul (mul_le_mul hpow_le hfrac_le hfrac0 (pow_nonneg hM m)) hw_le hw0
            (mul_nonneg (pow_nonneg hM m) hfracDom0)
      _ = M ^ m * Cw * fracDom M p.1 := by ring
  refine ⟨?_, ?_⟩
  · have hint_left : Integrable (fun t : ℝ => ∫ θ, G (t, θ) ∂ν) μ := hG_int.integral_prod_left
    have heq : (fun t : ℝ => ∫ θ, G (t, θ) ∂ν) = oddMomentIntegrand n m := by
      ext t
      exact (oddMomentIntegrand_eq_integral n m t).symm
    change Integrable (oddMomentIntegrand n m) μ
    rwa [← heq]
  · have hswap : (∫ t in Ioi (0 : ℝ), oddMomentIntegrand n m t) =
        ∫ θ in angleBox n, ∫ t in Ioi (0 : ℝ), G (t, θ) := by
      have heq : oddMomentIntegrand n m = fun t : ℝ => ∫ θ, G (t, θ) ∂ν := by
        ext t
        exact oddMomentIntegrand_eq_integral n m t
      rw [heq]
      exact MeasureTheory.integral_integral_swap hG_int
    have hinner : ∀ θ : Fin n → ℝ,
        (∫ t in Ioi (0 : ℝ), G (t, θ)) =
          2 * Real.sqrt Real.pi * (Real.sqrt (squaredDistance θ) ^ (2 * m + 1) * unitWeight n θ) := by
      intro θ
      have hGθ : (fun t : ℝ => G (t, θ)) =
          fun t : ℝ => ((squaredDistance θ) ^ m * unitWeight n θ) *
            ((1 - Real.exp (-t * squaredDistance θ)) / t ^ (3 / 2 : ℝ)) := by
        ext t
        dsimp only [G]
        ring
      rw [hGθ, integral_const_mul, integral_Ioi_frac (squaredDistance_nonneg θ)]
      have hpow_sqrt : (squaredDistance θ) ^ m * Real.sqrt (squaredDistance θ) =
          Real.sqrt (squaredDistance θ) ^ (2 * m + 1) := by
        rw [pow_succ, pow_mul, Real.sq_sqrt (squaredDistance_nonneg θ)]
      calc
        (squaredDistance θ) ^ m * unitWeight n θ *
            (2 * Real.sqrt Real.pi * Real.sqrt (squaredDistance θ))
          = 2 * Real.sqrt Real.pi *
              (((squaredDistance θ) ^ m * Real.sqrt (squaredDistance θ)) * unitWeight n θ) := by
            ring
        _ = 2 * Real.sqrt Real.pi * (Real.sqrt (squaredDistance θ) ^ (2 * m + 1) * unitWeight n θ) := by
            rw [hpow_sqrt]
    rw [hswap]
    simp_rw [hinner]
    rw [integral_const_mul]
    have hsqrt_pi : 2 * Real.sqrt Real.pi ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hsqrt_pi]
    unfold unitaryMean unitWeight
    rw [← integral_div]
    congr 1
    ext θ
    ring

end MO57617Proof

theorem OMA.solution : type_of% @OMA.S_mo_57617.main :=
  ⟨MO57617Proof.unitaryMean_exp_eq_toeplitzLaplace,
   MO57617Proof.oddMoment_part,
   MO57617Proof.specialUnitaryTwoMoment_one_eq,
   MO57617Proof.specialOrthogonalTwoMoment_eq⟩
