import OMAStatements.S_mo_423852
import Mathlib

open scoped BigOperators Matrix
open Matrix MeasureTheory

namespace OMA.S_mo_423852

private lemma orthogonal_diagonalization {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A.IsHermitian) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℝ,
      Uᵀ * U = 1 ∧ Uᵀ * A * U = diagonal hA.eigenvalues := by
  let U := hA.eigenvectorUnitary
  refine ⟨U, ?_, ?_⟩
  · simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self U
  · have hd := hA.conjStarAlgAut_star_eigenvectorUnitary
    simpa [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, mul_assoc, Function.comp_def] using hd

private lemma simultaneous_diagonalization (G F : Matrix (Fin 2) (Fin 2) ℝ)
    (hG : G.PosDef) (hF : F.IsSymm) :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → ℝ),
      Pᵀ * G * P = 1 ∧ Pᵀ * F * P = diagonal lam := by
  obtain ⟨U, _, hU⟩ := orthogonal_diagonalization hG.isHermitian
  let d : Fin 2 → ℝ := fun i => (Real.sqrt (hG.isHermitian.eigenvalues i))⁻¹
  let D := diagonal d
  let W := U * D
  have hD : Dᵀ = D := diagonal_transpose _
  have hW : Wᵀ * G * W = 1 := by
    calc
      Wᵀ * G * W = D * (Uᵀ * G * U) * D := by
        simp only [W, transpose_mul, hD, mul_assoc]
      _ = 1 := by
        rw [hU]
        simp only [D, diagonal_mul_diagonal]
        rw [← diagonal_one]
        congr 1
        funext i
        have hp := hG.eigenvalues_pos i
        have hs : Real.sqrt (hG.isHermitian.eigenvalues i) ≠ 0 :=
          (Real.sqrt_pos.2 hp).ne'
        dsimp [d]
        field_simp
        nlinarith only [Real.sq_sqrt hp.le]
  have hB : (Wᵀ * F * W).IsHermitian := by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_conjTranspose_mul_mul W (show F.IsHermitian from by
        simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hF.eq)
  obtain ⟨V, hV, hVF⟩ := orthogonal_diagonalization hB
  refine ⟨W * V, hB.eigenvalues, ?_, ?_⟩
  · calc
      (W * V)ᵀ * G * (W * V) = Vᵀ * (Wᵀ * G * W) * V := by
        simp only [transpose_mul, mul_assoc]
      _ = 1 := by rw [hW, mul_one, hV]
  · simpa only [transpose_mul, mul_assoc] using hVF

private lemma jacobian {G P : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : Pᵀ * G * P = 1) : P.det ≠ 0 ∧ |P.det| = 1 / Real.sqrt G.det := by
  have hd : P.det * G.det * P.det = 1 := by
    simpa only [det_mul, det_transpose, det_one] using congrArg det hP
  have hne : P.det ≠ 0 := by
    intro hz
    simp [hz] at hd
  refine ⟨hne, ?_⟩
  have hG : 0 < G.det := by
    have hh : P.det ^ 2 * G.det = 1 := by nlinarith only [hd]
    exact pos_of_mul_pos_right (hh ▸ zero_lt_one) (sq_nonneg _)
  have he : (|P.det| * Real.sqrt G.det) ^ 2 = 1 ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt hG.le]
    nlinarith only [hd]
  apply (eq_div_iff (Real.sqrt_pos.2 hG).ne').2
  exact (sq_eq_sq₀ (by positivity) zero_le_one).1 he

private lemma integral_mulVec (P : Matrix (Fin 2) (Fin 2) ℝ) (hP : P.det ≠ 0)
    (f : (Fin 2 → ℝ) → ℝ) (hf : Measurable f) :
    (∫ x, f x) = |P.det| * ∫ x, f (P *ᵥ x) := by
  have hm : Measurable (toLin' P) := (toLin' P).continuous_of_finiteDimensional.measurable
  have hmap := integral_map hm.aemeasurable hf.aestronglyMeasurable
    (μ := (volume : Measure (Fin 2 → ℝ)))
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hP, integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_inv] at hmap
  change |P.det|⁻¹ • (∫ x, f x) = ∫ x, f (P *ᵥ x) at hmap
  rw [← hmap, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hP), one_mul]

private lemma centered_integrable (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-x ^ 2)) := by
  simpa only [Real.rpow_natCast, neg_one_mul] using
    (integrable_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one
      (s := (n : ℝ)) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)))

private lemma centered_recurrence (n : ℕ) :
    (∫ x : ℝ, x ^ (n + 2) * Real.exp (-x ^ 2)) =
      ((n : ℝ) + 1) / 2 * ∫ x : ℝ, x ^ n * Real.exp (-x ^ 2) := by
  have h₁ (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ (n + 1))
      (((n : ℝ) + 1) * x ^ n) x := by
    simpa using hasDerivAt_pow (n + 1) x
  have h₂ (x : ℝ) : HasDerivAt (fun y : ℝ => Real.exp (-y ^ 2))
      (-2 * x * Real.exp (-x ^ 2)) x := by
    convert ((hasDerivAt_pow 2 x).neg.exp) using 1 <;> simp
    ring
  have he₁ : (fun x : ℝ => x ^ (n + 1) * (-2 * x * Real.exp (-x ^ 2))) =
      fun x : ℝ => -2 * (x ^ (n + 2) * Real.exp (-x ^ 2)) := by
    funext x
    rw [show n + 2 = (n + 1) + 1 by rfl, pow_succ]
    ring
  have he₂ : (fun x : ℝ => (((n : ℝ) + 1) * x ^ n) * Real.exp (-x ^ 2)) =
      fun x : ℝ => ((n : ℝ) + 1) * (x ^ n * Real.exp (-x ^ 2)) := by
    funext x
    rw [mul_assoc]
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => h₁ x) (fun x _ => h₂ x)
    (show Integrable (fun x : ℝ => x ^ (n + 1) * (-2 * x * Real.exp (-x ^ 2))) by
      rw [he₁]
      exact (centered_integrable (n + 2)).const_mul _)
    (show Integrable (fun x : ℝ => (((n : ℝ) + 1) * x ^ n) * Real.exp (-x ^ 2)) by
      rw [he₂]
      exact (centered_integrable n).const_mul _)
    (centered_integrable (n + 1))
  rw [he₁, he₂, integral_const_mul, integral_const_mul] at h
  linarith

private lemma centered_even (m : ℕ) :
    (∫ x : ℝ, x ^ (2 * m) * Real.exp (-x ^ 2)) =
      Real.sqrt Real.pi * (∏ i ∈ Finset.range m, (2 * (i : ℝ) + 1)) / (2 : ℝ) ^ m := by
  induction m with
  | zero =>
    simpa using integral_gaussian 1
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, centered_recurrence, ih,
      Finset.prod_range_succ, pow_succ]
    push_cast
    ring

private lemma centered_odd (m : ℕ) :
    (∫ x : ℝ, x ^ (2 * m + 1) * Real.exp (-x ^ 2)) = 0 := by
  let f : ℝ → ℝ := fun x => x ^ (2 * m + 1) * Real.exp (-x ^ 2)
  have hf (x : ℝ) : f (-x) = -f x := by
    simp [f, pow_succ, pow_mul]
  change (∫ x, f x) = 0
  have h := integral_neg_eq_self f volume
  simp_rw [hf, integral_neg] at h
  linarith

private lemma sum_even_indices (f : ℕ → ℝ) (hz : ∀ j, f (2 * j + 1) = 0) (m : ℕ) :
    (∑ k ∈ Finset.range (2 * m + 1), f k) =
      ∑ j ∈ Finset.range (m + 1), f (2 * j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = ((2 * m + 1) + 1) + 1 by omega,
      Finset.sum_range_succ f ((2 * m + 1) + 1), Finset.sum_range_succ f (2 * m + 1),
      hz, add_zero, ih]
    rw [Finset.sum_range_succ (fun j => f (2 * j)) (m + 1)]
    rfl

private lemma centered_binomial (n : ℕ) (a : ℝ) :
    (fun x : ℝ => (x + a) ^ n * Real.exp (-x ^ 2)) =
      fun x : ℝ => ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℝ) * a ^ (n - j)) * (x ^ j * Real.exp (-x ^ 2)) := by
  funext x
  rw [add_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma centered_binomial_integrable (n : ℕ) (a : ℝ) :
    Integrable (fun x : ℝ => (x + a) ^ n * Real.exp (-x ^ 2)) := by
  rw [centered_binomial]
  exact integrable_finsetSum _ (fun j _ => (centered_integrable j).const_mul _)

private lemma centered_binomial_even (m : ℕ) (a : ℝ) :
    (∫ x : ℝ, (x + a) ^ (2 * m) * Real.exp (-x ^ 2)) =
      Real.sqrt Real.pi * ∑ j ∈ Finset.range (m + 1),
        ((2 * m).choose (2 * j) : ℝ) *
          (∏ i ∈ Finset.range j, (2 * (i : ℝ) + 1)) / (2 : ℝ) ^ j *
          a ^ (2 * (m - j)) := by
  rw [centered_binomial, integral_finsetSum _
    (fun j _ => (centered_integrable j).const_mul _)]
  simp_rw [integral_const_mul]
  rw [sum_even_indices _ (fun j => by rw [centered_odd, mul_zero]), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [centered_even, Nat.mul_sub]
  ring

private noncomputable def momentIntegrand (m : ℕ) (c x : ℝ) : ℝ :=
  x ^ (2 * m) * Real.exp (-x ^ 2 + c * x)

private lemma complete_square (m : ℕ) (c x : ℝ) :
    momentIntegrand m c x =
      Real.exp (c ^ 2 / 4) * ((x + -(c / 2) + c / 2) ^ (2 * m) *
        Real.exp (-(x + -(c / 2)) ^ 2)) := by
  unfold momentIntegrand
  rw [show -x ^ 2 + c * x = c ^ 2 / 4 + -(x + -(c / 2)) ^ 2 by ring, Real.exp_add,
    neg_add_cancel_right]
  ring

private lemma moment_integrable (m : ℕ) (c : ℝ) : Integrable (momentIntegrand m c) := by
  rw [show momentIntegrand m c = _ from funext (complete_square m c)]
  apply Integrable.const_mul
  exact ((measurePreserving_add_right volume (-(c / 2))).integrable_comp_emb
    (MeasurableEquiv.addRight (-(c / 2))).measurableEmbedding).2
    (centered_binomial_integrable (2 * m) (c / 2))

private lemma integral_moment (m : ℕ) (c : ℝ) :
    (∫ x, momentIntegrand m c x) = gaussianMomentEven m c := by
  simp_rw [complete_square]
  rw [integral_const_mul, integral_add_right_eq_self
    (fun x : ℝ => (x + c / 2) ^ (2 * m) * Real.exp (-x ^ 2)),
    centered_binomial_even, gaussianMomentEven]
  ring

private lemma two_factor {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x : Fin 2 → ℝ => f (x 0) * g (x 1)) ∧
      (∫ x : Fin 2 → ℝ, f (x 0) * g (x 1)) = (∫ x, f x) * ∫ x, g x := by
  let a : Fin 2 → ℝ → ℝ := ![f, g]
  have ha (i : Fin 2) : Integrable (a i) := by
    fin_cases i
    · exact hf
    · exact hg
  constructor
  · change Integrable (fun x : Fin 2 → ℝ => f (x 0) * g (x 1))
      (Measure.pi fun _ => (volume : Measure ℝ))
    simpa [a, Fin.prod_univ_two] using
      Integrable.fintype_prod (μ := fun _ => (volume : Measure ℝ)) ha
  · simpa [a, Fin.prod_univ_two] using integral_fintype_prod_volume_eq_prod a

private lemma diagonal_integral (lam c : Fin 2 → ℝ) (n : ℕ) :
    (∫ x : Fin 2 → ℝ, (lam 0 * (x 0) ^ 2 + lam 1 * (x 1) ^ 2) ^ n *
        Real.exp (-(x 0) ^ 2 + c 0 * x 0 + (-(x 1) ^ 2 + c 1 * x 1))) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (lam 0) ^ k * (lam 1) ^ (n - k) *
          gaussianMomentEven k (c 0) * gaussianMomentEven (n - k) (c 1) := by
  let coeff (k : ℕ) := (n.choose k : ℝ) * (lam 0) ^ k * (lam 1) ^ (n - k)
  let f (k : ℕ) (x : Fin 2 → ℝ) :=
    momentIntegrand k (c 0) (x 0) * momentIntegrand (n - k) (c 1) (x 1)
  have hbin (x : Fin 2 → ℝ) :
      (lam 0 * (x 0) ^ 2 + lam 1 * (x 1) ^ 2) ^ n *
          Real.exp (-(x 0) ^ 2 + c 0 * x 0 + (-(x 1) ^ 2 + c 1 * x 1)) =
        ∑ k ∈ Finset.range (n + 1), coeff k * f k x := by
    rw [add_pow, Finset.sum_mul, Real.exp_add]
    apply Finset.sum_congr rfl
    intro k _
    simp only [coeff, f, momentIntegrand, mul_pow, pow_mul]
    ring
  simp_rw [hbin]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [integral_const_mul]
    change coeff k * (∫ x : Fin 2 → ℝ, momentIntegrand k (c 0) (x 0) *
        momentIntegrand (n - k) (c 1) (x 1)) = _
    rw [(two_factor (moment_integrable k (c 0))
      (moment_integrable (n - k) (c 1))).2, integral_moment, integral_moment]
    exact (mul_assoc _ _ _).symm
  · intro k _
    exact ((two_factor (moment_integrable k (c 0)) (moment_integrable (n - k) (c 1))).1).const_mul _

private lemma quadratic_congruence (P A : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ) :
    dotProduct (P *ᵥ x) (A *ᵥ (P *ᵥ x)) =
      dotProduct x ((Pᵀ * A * P) *ᵥ x) := by
  rw [dotProduct_comm (P *ᵥ x), ← dotProduct_transpose_mulVec (A := P) (x := x)]
  simp only [← mulVec_mulVec]

private lemma evaluate (G F P : Matrix (Fin 2) (Fin 2) ℝ) (lam h : Fin 2 → ℝ) (n : ℕ)
    (hPG : Pᵀ * G * P = 1) (hPF : Pᵀ * F * P = diagonal lam) :
    (∫ x : Fin 2 → ℝ, (dotProduct x (F *ᵥ x)) ^ n *
      Real.exp (-dotProduct x (G *ᵥ x) + dotProduct x h)) =
        (1 / Real.sqrt G.det) * ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (lam 0) ^ k * (lam 1) ^ (n - k) *
            gaussianMomentEven k ((Pᵀ *ᵥ h) 0) *
            gaussianMomentEven (n - k) ((Pᵀ *ᵥ h) 1) := by
  let c := Pᵀ *ᵥ h
  let f (x : Fin 2 → ℝ) :=
    (dotProduct x (F *ᵥ x)) ^ n * Real.exp (-dotProduct x (G *ᵥ x) + dotProduct x h)
  have hf : Measurable f := by
    apply Continuous.measurable
    simp only [f, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fun_prop
  obtain ⟨hP, hdet⟩ := jacobian hPG
  change (∫ x, f x) = _
  rw [integral_mulVec P hP f hf, hdet]
  congr 1
  calc
    (∫ x, f (P *ᵥ x)) =
        ∫ x : Fin 2 → ℝ, (lam 0 * (x 0) ^ 2 + lam 1 * (x 1) ^ 2) ^ n *
          Real.exp (-(x 0) ^ 2 + c 0 * x 0 + (-(x 1) ^ 2 + c 1 * x 1)) := by
      apply integral_congr_ae
      filter_upwards [] with x
      have hlinear : dotProduct (P *ᵥ x) h = dotProduct x c := by
        rw [dotProduct_comm, dotProduct_transpose_mulVec]
      dsimp only [f]
      rw [quadratic_congruence P F x, quadratic_congruence P G x, hPG, hPF, one_mulVec, hlinear]
      simp only [dotProduct, Fin.sum_univ_two, mulVec_diagonal]
      congr 1
      · congr 1
        ring
      · congr 1
        ring
    _ = _ := diagonal_integral lam c n

end OMA.S_mo_423852

theorem OMA.solution : type_of% @OMA.S_mo_423852.main := by
  intro G F hG hF
  exact ⟨S_mo_423852.simultaneous_diagonalization G F hG hF, S_mo_423852.evaluate G F⟩
