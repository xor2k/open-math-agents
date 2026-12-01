import OMAStatements.S_arxiv_2112_11672

open PowerSeries OMA.S_arxiv_2112_11672

private theorem exponential_constantCoeff {L : PowerSeries ℂ} (hL : constantCoeff L = 0) :
    constantCoeff (exponential L) = 1 := by
  have hs := HasSubst.of_constantCoeff_zero' hL
  have h : constantCoeff (substAlgHom (R := ℂ) hs (exp ℂ - 1)) = 0 := by
    rw [coe_substAlgHom]
    exact constantCoeff_subst_eq_zero hL (exp ℂ - 1) (by simp)
  simpa only [map_sub, map_one, coe_substAlgHom, sub_eq_zero, exponential] using h

private theorem derivative_exponential {L : PowerSeries ℂ} (hL : constantCoeff L = 0) :
    derivative ℂ (exponential L) = exponential L * derivative ℂ L := by
  unfold exponential
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hL), derivative_exp]

private theorem exponential_mul_neg {L : PowerSeries ℂ} (hL : constantCoeff L = 0) :
    exponential L * exponential (-L) = 1 := by
  have hneg : constantCoeff (-L) = 0 := by simp [hL]
  apply derivative.ext
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_exponential hL,
      derivative_exponential hneg, map_neg, Derivation.map_one_eq_zero]
    ring
  · simp only [map_mul, exponential_constantCoeff hL, exponential_constantCoeff hneg,
      map_one, mul_one]

private theorem coeff_X_mul_derivative (F : PowerSeries ℂ) (n : ℕ) :
    coeff n (X * derivative ℂ F) = coeff n F * (n : ℂ) := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_11672.main := by
  intro a b L hL
  let F := exponential (-L)
  have hneg : constantCoeff (-L) = 0 := by simp [hL]
  have hF0 : constantCoeff F = 1 := exponential_constantCoeff hneg
  have hFne : F ≠ 0 := by
    intro h
    rw [h, map_zero] at hF0
    exact zero_ne_one hF0
  have hDF : derivative ℂ F = -(F * derivative ℂ L) := by
    change derivative ℂ (exponential (-L)) = _
    rw [derivative_exponential hneg, map_neg, mul_neg]
  have hinv : exponential L * F = 1 := exponential_mul_neg hL
  let p : ℕ → ℂ := fun n => (-1 : ℂ) ^ n * ∏ m ∈ Finset.range n, (a + b * (m : ℂ))
  have hp (n : ℕ) : p (n + 1) = -(a + b * (n : ℂ)) * p n := by
    dsimp only [p]
    rw [pow_succ, Finset.prod_range_succ]
    ring
  change _ ↔ ∀ n : ℕ, coeff n F = p n
  calc
    _ ↔ (1 + C a * X - C b * X ^ 2 * derivative ℂ L) * F = 1 := by
      constructor
      · intro h
        rw [← h, hinv]
      · intro h
        exact mul_right_cancel₀ hFne (hinv.trans h.symm)
    _ ↔ F + X * (C a * F + C b * (X * derivative ℂ F)) = 1 := by
      have hlinear : (1 + C a * X - C b * X ^ 2 * derivative ℂ L) * F =
          F + X * (C a * F + C b * (X * derivative ℂ F)) := by
        rw [hDF]
        ring
      rw [hlinear]
    _ ↔ ∀ n : ℕ, coeff (n + 1) F = -(a + b * (n : ℂ)) * coeff n F := by
      have hcoeff (n : ℕ) :
          coeff (n + 1) (F + X * (C a * F + C b * (X * derivative ℂ F))) =
            coeff (n + 1) F + (a * coeff n F + b * (coeff n F * (n : ℂ))) := by
        simp only [map_add, coeff_succ_X_mul, coeff_C_mul, coeff_X_mul_derivative]
      constructor
      · intro h n
        have hn := congrArg (coeff (n + 1)) h
        rw [hcoeff, coeff_one, if_neg (Nat.succ_ne_zero n)] at hn
        linear_combination hn
      · intro h
        apply PowerSeries.ext
        intro n
        cases n with
        | zero =>
          simp only [coeff_zero_eq_constantCoeff_apply, map_add, map_mul, constantCoeff_X,
            zero_mul, add_zero, hF0, map_one]
        | succ n =>
          rw [hcoeff, coeff_one, if_neg (Nat.succ_ne_zero n)]
          linear_combination h n
    _ ↔ ∀ n : ℕ, coeff n F = p n := by
      constructor
      · intro h n
        induction n with
        | zero => simpa [p] using hF0
        | succ n ih => rw [h n, ih, hp]
      · intro h n
        rw [h (n + 1), h n, hp]
