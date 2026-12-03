import OMAStatements.S_mo_310284

open MeasureTheory

/-- Christian Remling's comment on https://mathoverflow.net/questions/310284
identifies `-1` as the eigenvalue that would obstruct uniqueness.
The finite Gram representation yields a sum of weighted squares in the
quadratic form of the integral operator. -/
theorem OMA.solution : type_of% @OMA.S_mo_310284.main := by
  intro D ι _ _ _ _ _ μ _ w hw u f heq
  let c (i : ι) : ℝ := ∫ y, u i y * f y ∂μ
  have hc (i : ι) : Integrable (fun y => u i y * f y) μ :=
    ((u i).continuous.mul f.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum (a : ι → ℝ) :
      (∫ y, ∑ i, a i * (u i y * f y) ∂μ) = ∑ i, a i * c i := by
    rw [integral_finsetSum Finset.univ (fun i _ => (hc i).const_mul (a i))]
    simp only [integral_const_mul, c]
  have hpoint (x : D) : f x + (∑ i, (w i * c i) * u i x) = 0 := by
    have hkernel : (∫ y, (∑ i, w i * u i x * u i y) * f y ∂μ) =
        ∑ i, (w i * c i) * u i x := by
      calc
        _ = ∑ i, (w i * u i x) * c i := by
          simpa only [Finset.sum_mul, mul_assoc] using hsum (fun i => w i * u i x)
        _ = _ := Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
    simpa only [hkernel] using heq x
  have hprod (x : D) : f x ^ 2 + (∑ i, (w i * c i) * (u i x * f x)) = 0 := by
    simpa only [add_mul, Finset.sum_mul, mul_assoc, pow_two, zero_mul] using
      congrArg (fun t : ℝ => t * f x) (hpoint x)
  have hsq : Integrable (fun x => f x ^ 2) μ :=
    (f.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsumInt : Integrable (fun x => ∑ i, (w i * c i) * (u i x * f x)) μ :=
    integrable_finsetSum Finset.univ (fun i _ => (hc i).const_mul (w i * c i))
  have henergy : (∫ x, f x ^ 2 ∂μ) + (∑ i, w i * c i ^ 2) = 0 := by
    have hint : (∫ x, f x ^ 2 + (∑ i, (w i * c i) * (u i x * f x)) ∂μ) = 0 := by
      simp only [hprod, integral_zero]
    rw [integral_add hsq hsumInt, hsum] at hint
    simpa only [pow_two, mul_assoc] using hint
  have hterm_nonneg (i : ι) : 0 ≤ w i * c i ^ 2 := mul_nonneg (hw i) (sq_nonneg _)
  have hsum_zero : (∑ i, w i * c i ^ 2) = 0 := by
    have hsq_nonneg : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg (fun x => sq_nonneg (f x))
    exact le_antisymm (by linarith only [henergy, hsq_nonneg])
      (Finset.sum_nonneg fun i _ => hterm_nonneg i)
  have hcoeff (i : ι) : w i * c i = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hterm_nonneg j).mp
      hsum_zero i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hi with hwi | hci
    · rw [hwi, zero_mul]
    · rw [sq_eq_zero_iff.mp hci, mul_zero]
  apply ContinuousMap.ext
  intro x
  simpa only [hcoeff, zero_mul, Finset.sum_const_zero, add_zero, ContinuousMap.zero_apply]
    using hpoint x
