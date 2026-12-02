import OMAStatements.S_mo_326000
import Mathlib

open OMA.S_mo_326000
open Polynomial MeasureTheory
open scoped Interval

private lemma poch_pos (j : ℕ) :
    0 < (ascPochhammer ℝ j).eval (1/2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by positivity)

private lemma amplitude_step (σ : ℝ) (k j : ℕ) :
    (2 * (j : ℝ) + 2) * (2 * (j : ℝ) + 1) * amplitude σ k (j+1) =
      (2 * (j : ℝ) * (2 * (j : ℝ) + (2 * σ + 2) - 1) -
        2 * (k : ℝ) * (2 * (k : ℝ) + (2 * σ + 2) - 1)) * amplitude σ k j := by
  by_cases hj : j ≤ k
  · have hc : (k.choose (j+1) : ℝ) * ((j : ℝ) + 1) =
        (k.choose j : ℝ) * ((k : ℝ) - (j : ℝ)) := by
      exact_mod_cast Nat.choose_succ_right_eq k j
    simp only [amplitude, ascPochhammer_succ_eval, pow_succ]
    have hp := (poch_pos j).ne'
    have hq : (1 / 2 : ℝ) + (j : ℝ) ≠ 0 := by positivity
    generalize (ascPochhammer ℝ j).eval ((k : ℝ) + σ + 1/2) = u
    generalize (ascPochhammer ℝ j).eval (1/2) = d at hp ⊢
    generalize (-1 : ℝ)^j = s
    field_simp
    linear_combination
      (-(2 * (j : ℝ) + 1) * s * u * (2 * ((k : ℝ) + σ) + 1 + 2 * (j : ℝ))) * hc
  · have h₀ : k.choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h₁ : k.choose (j+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [amplitude, h₀, h₁]

private lemma phi_coeff_even (σ : ℝ) (k j : ℕ) :
    (phi σ k).coeff (2*j) = amplitude σ k j := by
  classical
  simp only [phi, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro l _ hl
    have h : 2 * l ≠ 2 * j := by omega
    simp [h]
  · intro h
    have hj : k < j := by simpa [Finset.mem_range] using h
    simp [amplitude, Nat.choose_eq_zero_of_lt hj]

private lemma phi_coeff_odd (σ : ℝ) (k j : ℕ) :
    (phi σ k).coeff (2*j+1) = 0 := by
  classical
  simp only [phi, finsetSum_coeff, coeff_monomial]
  apply Finset.sum_eq_zero
  intro l _
  have h : 2 * l ≠ 2 * j + 1 := by omega
  simp [h]

private lemma coeff_euler (P : ℝ[X]) (n : ℕ) :
    (X * P.derivative).coeff n = P.coeff n * n := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative]; norm_cast

private lemma coeff_euler₂ (P : ℝ[X]) (n : ℕ) :
    (X^2 * P.derivative.derivative).coeff n = P.coeff n * n * ((n : ℝ) - 1) := by
  rcases n with _ | _ | n
  · simp
  · norm_num [coeff_X_pow_mul']
  · change (X^2 * P.derivative.derivative).coeff (n+2) = _
    rw [coeff_X_pow_mul, coeff_derivative, coeff_derivative]
    push_cast
    ring

private lemma phi_ode (σ : ℝ) (k : ℕ) :
    (1 - X^2) * (phi σ k).derivative.derivative =
      C (2 * σ + 2) * (X * (phi σ k).derivative) -
      C (2 * (k : ℝ) * (2 * (k : ℝ) + (2 * σ + 2) - 1)) * phi σ k := by
  ext n
  rw [sub_mul, one_mul, coeff_sub, coeff_sub, coeff_euler₂, coeff_C_mul, coeff_euler,
    coeff_C_mul, coeff_derivative, coeff_derivative]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show 2*j+1+1 = 2*(j+1) by omega, phi_coeff_even, phi_coeff_even]
    push_cast
    have h := amplitude_step σ k j
    linear_combination h
  · rw [show 2*j+1+1+1 = 2*(j+1)+1 by omega, phi_coeff_odd, phi_coeff_odd]
    ring

private lemma phi_eval_zero (σ : ℝ) (k : ℕ) : (phi σ k).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, show (0 : ℕ) = 2*0 by rfl, phi_coeff_even]
  simp [amplitude]

/-- The energy of a normalized solution is minimized at the origin. -/
private lemma energy_lower (P : ℝ[X]) (β μ : ℝ) (hβ : 1 ≤ β) (hP : P.eval 0 = 1)
    (hode : ∀ x : ℝ, (1-x^2) * P.derivative.derivative.eval x =
      β * x * P.derivative.eval x - μ * P.eval x) (x : ℝ) :
    μ ≤ μ * (P.eval x)^2 + (1-x^2) * (P.derivative.eval x)^2 := by
  let E : ℝ[X] := C μ * P^2 + (1-X^2) * P.derivative^2
  have hd (t : ℝ) : deriv (fun z => E.eval z) t =
      2 * (β - 1) * t * (P.derivative.eval t)^2 := by
    rw [(E.hasDerivAt t).deriv]
    simp only [E, derivative_add, derivative_mul, derivative_C, derivative_sq,
      derivative_sub, derivative_one, derivative_X, eval_add, eval_sub, eval_mul,
      eval_pow, eval_C, eval_zero, eval_one, eval_X]
    linear_combination (2 * P.derivative.eval t) * hode t
  have h₀ : μ ≤ E.eval 0 := by
    simpa [E, hP] using (sq_nonneg (P.derivative.eval 0))
  have hmin : E.eval 0 ≤ E.eval x := by
    rcases le_total 0 x with hx | hx
    · have hm : MonotoneOn (fun t => E.eval t) (Set.Ici (0 : ℝ)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici _) E.continuous.continuousOn
          E.differentiableOn
        intro t ht
        rw [hd]
        have ht' : 0 ≤ t := interior_subset ht
        positivity
      exact hm (by simp) hx hx
    · have hm : AntitoneOn (fun t => E.eval t) (Set.Iic (0 : ℝ)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic _) E.continuous.continuousOn
          E.differentiableOn
        intro t ht
        rw [hd]
        have ht' : t ∈ Set.Iic (0 : ℝ) := interior_subset ht
        have h : 0 ≤ 2 * (β - 1) := by linarith
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h ht')
          (sq_nonneg _)
      exact hm hx (by simp) hx
  simpa only [E, eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
    using h₀.trans hmin

/-- A fixed cutoff with double zeros at the endpoints converts the energy bound
to a uniform bound for the integral of the square of the solution. -/
private lemma uniform_integral (β : ℝ) (hβ : 1 ≤ β) (a b : ℝ) (hab : a < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P : ℝ[X]) (μ : ℝ), 1 ≤ μ → P.eval 0 = 1 →
      (∀ x : ℝ, (1-x^2) * P.derivative.derivative.eval x =
        β * x * P.derivative.eval x - μ * P.eval x) →
      c ≤ ∫ x in a..b, (P.eval x)^2 := by
  let Q : ℝ[X] := 1 - X^2
  let W : ℝ[X] := (X - C a)^2 * (X - C b)^2
  let B : ℝ[X] := (W * Q).derivative + W * (C β * X)
  let A : ℝ[X] := C 2 * W + B.derivative^2 + 1
  have hW (x : ℝ) : 0 ≤ W.eval x := by
    simp only [W, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    positivity
  have hWpos : 0 < ∫ x in a..b, W.eval x := by
    apply intervalIntegral.integral_pos hab W.continuous.continuousOn (fun x _ => hW x)
    refine ⟨(a+b)/2, ⟨by linarith, by linarith⟩, ?_⟩
    simp only [W, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    exact mul_pos (sq_pos_of_ne_zero (by linarith)) (sq_pos_of_ne_zero (by linarith))
  obtain ⟨m, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hab.le) A.continuous.continuousOn
  let M := A.eval m
  have hM : 0 < M := by
    simp only [M, A, eval_add, eval_mul, eval_pow, eval_C, eval_one]
    have := hW m
    positivity
  refine ⟨(∫ x in a..b, W.eval x) / M, div_pos hWpos hM, ?_⟩
  intro P μ hμ hP hode
  let D : ℝ[X] := W * Q * P * P.derivative - C (1/2) * B * P^2
  have hDa : D.eval a = 0 := by
    simp [D, B, W, derivative_mul, derivative_sq, derivative_sub]
  have hDb : D.eval b = 0 := by
    simp [D, B, W, derivative_mul, derivative_sq, derivative_sub]
  have hd (x : ℝ) : D.derivative.eval x =
      W.eval x * ((1-x^2) * (P.derivative.eval x)^2 - μ * (P.eval x)^2) -
        B.derivative.eval x / 2 * (P.eval x)^2 := by
    have hB (t : ℝ) : B.eval t = (W * Q).derivative.eval t + W.eval t * (β * t) := by
      simp only [B, eval_add, eval_mul, eval_X, eval_C]
    simp only [D, derivative_sub, derivative_mul, derivative_C, derivative_sq,
      eval_sub, eval_add, eval_mul, eval_C, eval_zero, eval_pow, hB]
    simp only [Q, eval_sub, eval_one, eval_pow, eval_X, derivative_sub, derivative_one,
      derivative_sq, derivative_X, eval_mul, eval_zero, eval_C, eval_one]
    linear_combination (W.eval x * P.eval x) * hode x
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc a b) :
      μ * W.eval x ≤ (μ * M) * (P.eval x)^2 + D.derivative.eval x := by
    have hweight := mul_le_mul_of_nonneg_left (energy_lower P β μ hβ hP hode x) (hW x)
    have hbound : 2 * W.eval x + B.derivative.eval x ^ 2 + 1 ≤ M := by
      simpa only [M, A, eval_add, eval_mul, eval_C, eval_pow, eval_one] using (isMaxOn_iff.mp hmax x hx)
    have hBnonneg : 0 ≤ B.derivative.eval x ^ 2 + 1 := by positivity
    have hcoeff : 2 * μ * W.eval x + B.derivative.eval x / 2 ≤ μ * M := by
      have h₁ : B.derivative.eval x / 2 ≤ B.derivative.eval x ^ 2 + 1 := by
        nlinarith [sq_nonneg (B.derivative.eval x - 1/4)]
      have h₂ := mul_le_mul_of_nonneg_right hμ hBnonneg
      have h₃ := mul_le_mul_of_nonneg_left hbound (by linarith : 0 ≤ μ)
      nlinarith only [h₁, h₂, h₃]
    have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (P.eval x))
    rw [hd]
    nlinarith only [hweight, hmul]
  have hDint : (∫ x in a..b, D.derivative.eval x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => D.hasDerivAt x)
      (D.derivative.continuous.intervalIntegrable a b), hDa, hDb, sub_zero]
  have cint : Continuous (fun x : ℝ => (μ * M) * (P.eval x)^2) :=
    continuous_const.mul (P.continuous.pow 2)
  have hi : (∫ x in a..b, μ * W.eval x) ≤
      ∫ x in a..b, (μ * M) * (P.eval x)^2 + D.derivative.eval x :=
    intervalIntegral.integral_mono_on hab.le
      ((continuous_const.mul W.continuous).intervalIntegrable a b)
      ((cint.add D.derivative.continuous).intervalIntegrable a b) hpoint
  rw [intervalIntegral.integral_add (cint.intervalIntegrable a b)
    (D.derivative.continuous.intervalIntegrable a b), hDint, add_zero,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  apply (div_le_iff₀ hM).2
  apply (mul_le_mul_iff_of_pos_left (by linarith : 0 < μ)).1
  simpa only [mul_assoc, mul_comm, mul_left_comm] using hi

theorem OMA.solution : type_of% @OMA.S_mo_326000.main := by
  intro σ hσ a b _ hab _
  obtain ⟨c, hc, hbound⟩ := uniform_integral (2*σ+2) (by linarith) a b hab
  refine ⟨min c (b-a), lt_min hc (sub_pos.mpr hab), ?_⟩
  intro k _
  simp only [sq_abs]
  by_cases hk : k = 0
  · subst k
    simp [phi, amplitude]
  · apply (min_le_left c (b-a)).trans
    let μ := 2 * (k : ℝ) * (2 * (k : ℝ) + (2 * σ + 2) - 1)
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hμ : 1 ≤ μ := by
      dsimp [μ]
      nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) hσ.le, sq_nonneg (k : ℝ)]
    apply hbound (phi σ k) μ hμ (phi_eval_zero σ k)
    intro x
    have h := congrArg (eval x) (phi_ode σ k)
    simpa only [eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C, μ, mul_assoc]
      using h
