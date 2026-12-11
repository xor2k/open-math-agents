import OMAStatements.S_mo_30306
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace OMA.S_mo_30306

private theorem normSq_ne_zero {n : ℕ} {b : Fin n → ℝ} (hb : b ≠ 0) :
    normSq b ≠ 0 := by
  intro h
  apply hb
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin n))) => mul_self_nonneg (b j))).mp h
      i (Finset.mem_univ i)
  simpa using hi

private theorem dot_line {n : ℕ} (a b q : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ => dot a (fun i => q i + t * b i)) (dot a b) 0 := by
  unfold dot
  apply HasDerivAt.fun_sum
  intro i _
  simpa using
    (((hasDerivAt_id (0 : ℝ)).mul_const (b i)).const_add (q i)).const_mul (a i)

private theorem chirp_line {n : ℕ} (a b q : Fin n → ℝ) (hb : b ≠ 0) :
    HasDerivAt (fun t : ℝ => chirpPhase a b (fun i => q i + t * b i)) (dot a q) 0 := by
  have h :=
    (((dot_line a b q).fun_mul (dot_line b b q)).div_const (normSq b)).fun_sub
      ((((dot_line b b q).fun_pow 2).const_mul (dot a b)).div_const (2 * normSq b ^ 2))
  have hs := normSq_ne_zero hb
  have hbb : dot b b = normSq b := rfl
  convert h using 1 <;> try rfl
  simp only [zero_mul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, hbb]
  field_simp <;> ring

private theorem phase_deriv {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d x) :
    HasDerivAt (fun t => Complex.exp ((f t : ℂ) * Complex.I))
      (Complex.exp ((f x : ℂ) * Complex.I) * ((d : ℂ) * Complex.I)) x :=
  (h.ofReal_comp.mul_const Complex.I).cexp

private theorem phase_cancel (s : ℝ) :
    Complex.exp ((-(s : ℂ)) * Complex.I) * Complex.exp ((s : ℂ) * Complex.I) = 1 := by
  rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]

private theorem momentum_phase (z d : ℂ) :
    -Complex.I * (z * (d * Complex.I)) = z * d := by
  calc
    _ = -(z * d) * (Complex.I * Complex.I) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

private theorem gauge {n : ℕ} (a b : Fin n → ℝ) (ψ : (Fin n → ℝ) → ℂ)
    (q : Fin n → ℝ) (hb : b ≠ 0)
    (hψ : DifferentiableAt ℝ (fun t : ℝ => ψ (fun i => q i + t * b i)) 0) :
    phiOp a b ψ q = chirpUnitaryInv a b (dirMom b (chirpUnitary a b ψ)) q := by
  have h := (phase_deriv (chirp_line a b q hb)).fun_mul hψ.hasDerivAt
  unfold phiOp chirpUnitaryInv dirMom chirpUnitary
  rw [h.deriv]
  simp only [zero_mul, add_zero, Complex.ofReal_neg]
  rw [mul_add (-Complex.I), ← mul_assoc (-Complex.I) (_ * (_ * Complex.I)),
    momentum_phase]
  let e := Complex.exp ((chirpPhase a b q : ℂ) * Complex.I)
  let ei := Complex.exp (-(chirpPhase a b q : ℂ) * Complex.I)
  let d := deriv (fun t : ℝ => ψ (fun i => q i + t * b i)) 0
  change (dot a q : ℂ) * ψ q + -Complex.I * d =
    ei * (e * (dot a q : ℂ) * ψ q + -Complex.I * (e * d))
  calc
    _ = (ei * e) * ((dot a q : ℂ) * ψ q + -Complex.I * d) := by
      rw [show ei * e = 1 from phase_cancel _, one_mul]
    _ = _ := by ring

private theorem eigen_eq {n : ℕ} (a b k q : Fin n → ℝ) (hb : b ≠ 0) :
    phiOp a b (eigenFn a b k) q = (dot b k : ℂ) * eigenFn a b k q := by
  have h := phase_deriv ((dot_line k b q).fun_sub (chirp_line a b q hb))
  have hsymm : dot k b = dot b k := by
    unfold dot
    simp only [mul_comm (k _) (b _)]
  unfold phiOp dirMom eigenFn
  rw [h.deriv]
  simp only [zero_mul, add_zero, momentum_phase, Complex.ofReal_sub, hsymm]
  ring

private theorem spectral_integral (R : ℝ) (ψ₁ ψ₂ : ℝ → ℂ)
    (h₁ : Continuous ψ₁) (h₂ : Continuous ψ₂) :
    (∀ x : ℝ, HasDerivAt (spectralCDF R ψ₁ ψ₂) (starRingEnd ℂ (ψ₁ x) * ψ₂ x) x) ∧
    (∫ t in (-R)..R, (t : ℂ) * (starRingEnd ℂ (ψ₁ t) * ψ₂ t)) =
      (R : ℂ) * spectralCDF R ψ₁ ψ₂ R - ∫ x in (-R)..R, spectralCDF R ψ₁ ψ₂ x := by
  let f : ℝ → ℂ := fun t => starRingEnd ℂ (ψ₁ t) * ψ₂ t
  have hf : Continuous f := (continuous_star.comp h₁).mul h₂
  have hF (x : ℝ) : HasDerivAt (spectralCDF R ψ₁ ψ₂) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  refine ⟨hF, ?_⟩
  have hId (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
    simpa using (hasDerivAt_id x).ofReal_comp
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -R) (b := R) (u := fun t : ℝ => (t : ℂ)) (v := spectralCDF R ψ₁ ψ₂)
    (u' := fun _ => 1) (v' := f) Complex.continuous_ofReal.continuousOn
    (continuous_iff_continuousAt.mpr fun x => (hF x).continuousAt).continuousOn
    (fun x _ => hId x) (fun x _ => hF x)
    (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hzero : spectralCDF R ψ₁ ψ₂ (-R) = 0 := by simp [spectralCDF]
  simpa only [hzero, mul_zero, sub_zero, one_mul] using h

end OMA.S_mo_30306

open OMA.S_mo_30306 in
theorem OMA.solution : type_of% @OMA.S_mo_30306.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a b ψ q hb hψ
    refine ⟨?_, ?_, ?_, gauge a b ψ q hb hψ⟩
    · simp only [chirpUnitaryInv, chirpUnitary, Complex.ofReal_neg, ← mul_assoc,
        phase_cancel, one_mul]
    · simp only [chirpUnitaryInv, chirpUnitary, Complex.ofReal_neg, ← mul_assoc,
        mul_comm (Complex.exp ((chirpPhase a b q : ℂ) * Complex.I))
          (Complex.exp (-(chirpPhase a b q : ℂ) * Complex.I)), phase_cancel, one_mul]
    · simp [chirpUnitary, Complex.norm_exp_ofReal_mul_I]
  · intro n a b k q hb
    exact ⟨Complex.norm_exp_ofReal_mul_I _, eigen_eq a b k q hb⟩
  · intro n v x y ψ₁ ψ₂ k p₁ p₂
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hx : dot v k < x <;> by_cases hy : dot v k < y <;>
        simp [specProj, hx, hy]
    · by_cases hx : dot v k < x <;> simp [specProj, hx]
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    · rw [Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]
  · exact spectral_integral
