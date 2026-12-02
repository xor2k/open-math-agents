import OMAStatements.S_mo_353541

open scoped InnerProductSpace BigOperators
open ZerothOrderProximal

namespace OMA.S_mo_353541

private theorem centered_error (L h δ f0 fp fm g ηp ηm : ℝ)
    (hpos : 0 < h)
    (plusTaylor : |fp - f0 - h * g| ≤ L / 2 * h ^ 2)
    (minusTaylor : |fm - f0 + h * g| ≤ L / 2 * h ^ 2)
    (plusObs : |ηp| ≤ δ) (minusObs : |ηm| ≤ δ) :
    |centered h (fp + ηp) (fm + ηm) - g| ≤ L * h / 2 + δ / h := by
  have numerator : |(fp - f0 - h * g) - (fm - f0 + h * g) + ηp - ηm| ≤
      L * h ^ 2 + 2 * δ := by
    obtain ⟨hp₁, hp₂⟩ := abs_le.mp plusTaylor
    obtain ⟨hm₁, hm₂⟩ := abs_le.mp minusTaylor
    obtain ⟨hep₁, hep₂⟩ := abs_le.mp plusObs
    obtain ⟨hem₁, hem₂⟩ := abs_le.mp minusObs
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have split : centered h (fp + ηp) (fm + ηm) - g =
      ((fp - f0 - h * g) - (fm - f0 + h * g) + ηp - ηm) / (2 * h) := by
    unfold centered
    field_simp
    ring
  have denom : 0 < 2 * h := mul_pos (by norm_num) hpos
  rw [split, abs_div, abs_of_pos denom]
  calc
    _ ≤ (L * h ^ 2 + 2 * δ) / (2 * h) := div_le_div_of_nonneg_right numerator denom.le
    _ = L * h / 2 + δ / h := by
      field_simp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem proximal_certificate (f regularizer : E → ℝ) (μ L : ℝ) (hL : 0 < L)
    (y p r e gradient subgrad : E) (primal : p = y - L⁻¹ • r)
    (balance : gradient + subgrad = r - e)
    (strong : ∀ u, f y + ⟪gradient, u - y⟫_ℝ + (μ / 2) * ‖u - y‖ ^ 2 ≤ f u)
    (smooth : f p ≤ f y + ⟪gradient, p - y⟫_ℝ + (L / 2) * ‖p - y‖ ^ 2)
    (support : ∀ u, regularizer p + ⟪subgrad, u - p⟫_ℝ ≤ regularizer u) :
    certified (fun x => f x + regularizer x) μ L y p r e := by
  intro u
  have inner_balance : ⟪gradient, u - y⟫_ℝ - ⟪gradient, p - y⟫_ℝ +
      ⟪subgrad, u - p⟫_ℝ = ⟪r, u - p⟫_ℝ - ⟪e, u - p⟫_ℝ := by
    rw [← inner_sub_right, show u - y - (p - y) = u - p by abel,
      ← inner_add_left, balance, inner_sub_left]
  have norm_step : (L / 2) * ‖p - y‖ ^ 2 = ‖r‖ ^ 2 / (2 * L) := by
    rw [show p - y = -(L⁻¹ • r) by rw [primal]; abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
    field_simp
  have inner_step : ⟪r, u - p⟫_ℝ = -⟪r, y - u⟫_ℝ + 2 * (‖r‖ ^ 2 / (2 * L)) := by
    rw [show u - p = -(y - u) + L⁻¹ • r by rw [primal]; abel,
      inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  change f p + regularizer p ≤ f u + regularizer u + ⟪r, y - u⟫_ℝ -
    ‖r‖ ^ 2 / (2 * L) - (μ / 2) * ‖u - y‖ ^ 2 + ⟪e, u - p⟫_ℝ
  linarith only [strong u, smooth, support u, inner_balance, norm_step, inner_step]

private theorem potential_step (F : E → ℝ) (μ L θ : ℝ) (hμ : 0 < μ) (hL : 0 < L)
    (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (scale : θ ^ 2 * L = μ) (x y v z p r e : E)
    (mix : x = (1 + θ) • y - θ • v) (primal : p = y - L⁻¹ • r)
    (hcert : certified F μ L y p r e) :
    let w := (1 - θ) • v + θ • y
    let v' := w - (θ / μ) • r
    potential F μ z p v' ≤ (1 - θ) * potential F μ z x v - θ * ⟪e, v' - z⟫_ℝ := by
  intro w v'
  have a0 : 0 ≤ 1 - θ := sub_nonneg.mpr θ1
  have residual_scale : θ * (θ / μ) = L⁻¹ := by
    field_simp
    linarith only [scale]
  have weighted_sub : (1 - θ) • (y - x) + θ • (y - z) = θ • (w - z) := by
    rw [mix]
    dsimp [w]
    module
  have weighted_r :
      (1 - θ) * ⟪r, y - x⟫_ℝ + θ * ⟪r, y - z⟫_ℝ = θ * ⟪w - z, r⟫_ℝ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, weighted_sub,
      real_inner_smul_right, real_inner_comm r (w - z)]
  have weighted_error : (1 - θ) • (x - p) + θ • (z - p) = (-θ) • (v' - z) := by
    calc
      _ = (y - p) - ((1 - θ) • (y - x) + θ • (y - z)) := by module
      _ = L⁻¹ • r - θ • (w - z) := by
        rw [weighted_sub, show y - p = L⁻¹ • r by rw [primal]; abel]
      _ = _ := by
        dsimp [v']
        rw [← residual_scale]
        module
  have weighted_e :
      (1 - θ) * ⟪e, x - p⟫_ℝ + θ * ⟪e, z - p⟫_ℝ = (-θ) * ⟪e, v' - z⟫_ℝ := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, weighted_error,
      real_inner_smul_right]
  have w_sq : ‖w - z‖ ^ 2 ≤ (1 - θ) * ‖v - z‖ ^ 2 + θ * ‖z - y‖ ^ 2 := by
    have w_shift : w - z = (1 - θ) • (v - z) + θ • (y - z) := by
      dsimp [w]
      module
    have identity : ‖w - z‖ ^ 2 =
        (1 - θ) * ‖v - z‖ ^ 2 + θ * ‖y - z‖ ^ 2 -
          ((1 - θ) * θ) * ‖(v - z) - (y - z)‖ ^ 2 := by
      rw [norm_sub_sq_real (v - z) (y - z), w_shift, norm_add_sq_real]
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg a0, abs_of_nonneg θ0,
        real_inner_smul_left, real_inner_smul_right]
      ring
    rw [identity, norm_sub_rev z y]
    exact sub_le_self _ (mul_nonneg (mul_nonneg a0 θ0) (sq_nonneg _))
  have aux_sq : (μ / 2) * ‖v' - z‖ ^ 2 =
      (μ / 2) * ‖w - z‖ ^ 2 - θ * ⟪w - z, r⟫_ℝ + ‖r‖ ^ 2 / (2 * L) := by
    rw [show v' - z = (w - z) - (θ / μ) • r by dsimp [v']; abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg θ0 hμ.le)]
    calc
      _ = (μ / 2) * ‖w - z‖ ^ 2 - θ * ⟪w - z, r⟫_ℝ +
          (θ * (θ / μ) / 2) * ‖r‖ ^ 2 := by
        field_simp
      _ = _ := by rw [residual_scale]; field_simp
  have hx := mul_le_mul_of_nonneg_left (hcert x) a0
  have hz := mul_le_mul_of_nonneg_left (hcert z) θ0
  have hw := mul_le_mul_of_nonneg_left w_sq (half_pos hμ).le
  have hx_sq : 0 ≤ (1 - θ) * ((μ / 2) * ‖x - y‖ ^ 2) :=
    mul_nonneg a0 (mul_nonneg (half_pos hμ).le (sq_nonneg _))
  unfold potential
  linarith only [hx, hz, hw, hx_sq, weighted_r, weighted_e, aux_sq]

private theorem sqrt_step (F : E → ℝ) (μ L θ : ℝ) (hμ : 0 < μ) (hL : 0 < L)
    (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (scale : θ ^ 2 * L = μ) (x y v z p r e : E)
    (minimizer : ∀ u, F z ≤ F u)
    (mix : x = (1 + θ) • y - θ • v) (primal : p = y - L⁻¹ • r)
    (hcert : certified F μ L y p r e) :
    let v' := (1 - θ) • v + θ • y - (θ / μ) • r
    Real.sqrt (potential F μ z p v') ≤
      Real.sqrt (1 - θ) * Real.sqrt (potential F μ z x v) + Real.sqrt (2 / L) * ‖e‖ := by
  intro v'
  have step : potential F μ z p v' ≤ (1 - θ) * potential F μ z x v - θ * ⟪e, v' - z⟫_ℝ :=
    potential_step F μ L θ hμ hL θ0 θ1 scale x y v z p r e mix primal hcert
  have aux_le_potential (u s : E) : (μ / 2) * ‖s - z‖ ^ 2 ≤ potential F μ z u s :=
    le_add_of_nonneg_left (sub_nonneg.mpr (minimizer u))
  have potential_nonneg (u s : E) : 0 ≤ potential F μ z u s :=
    (mul_nonneg (half_pos hμ).le (sq_nonneg _)).trans (aux_le_potential u s)
  let Q := Real.sqrt (potential F μ z p v')
  let A := Real.sqrt (1 - θ) * Real.sqrt (potential F μ z x v)
  let C := Real.sqrt (2 / L) * ‖e‖
  change Q ≤ A + C
  have q_sq : Q ^ 2 = potential F μ z p v' := Real.sq_sqrt (potential_nonneg p v')
  have a_sq : A ^ 2 = (1 - θ) * potential F μ z x v := by
    dsimp [A]
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr θ1), Real.sq_sqrt (potential_nonneg x v)]
  have hscale : 0 ≤ 2 / L := div_nonneg (by norm_num) hL.le
  have norm_bound : θ * ‖v' - z‖ ≤ Real.sqrt (2 / L) * Q := by
    dsimp [Q]
    rw [← Real.sqrt_mul hscale]
    apply Real.le_sqrt_of_sq_le
    calc
      _ = (2 / L) * ((μ / 2) * ‖v' - z‖ ^ 2) := by
        rw [mul_pow, ← scale]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (aux_le_potential p v') hscale
  have error_bound : -θ * ⟪e, v' - z⟫_ℝ ≤ C * Q := calc
    _ = θ * (-⟪e, v' - z⟫_ℝ) := by ring
    _ ≤ θ * (‖e‖ * ‖v' - z‖) :=
      mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)) θ0
    _ = ‖e‖ * (θ * ‖v' - z‖) := by ring
    _ ≤ ‖e‖ * (Real.sqrt (2 / L) * Q) := mul_le_mul_of_nonneg_left norm_bound (norm_nonneg _)
    _ = C * Q := by dsimp [C]; ring
  have quadratic : Q ^ 2 ≤ A ^ 2 + C * Q := by
    rw [q_sq, a_sq]
    linarith only [step, error_bound]
  have a0 : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have c0 : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  by_contra! h
  have a_le_q : A ≤ Q := le_trans (le_add_of_nonneg_right c0) h.le
  have first := mul_le_mul_of_nonneg_left a_le_q a0
  have second := mul_lt_mul_of_pos_right h ((add_nonneg a0 c0).trans_lt h)
  nlinarith only [quadratic, first, second]

end OMA.S_mo_353541

open OMA.S_mo_353541 in
theorem OMA.solution : type_of% @OMA.S_mo_353541.main := by
  refine ⟨centered_error, ?_, ?_, fun _ _ _ => proximal_certificate,
    fun _ _ _ => potential_step, fun _ _ _ => sqrt_step, ?_, ?_⟩
  · intro c g q h hn
    unfold centered
    field_simp
    ring
  · intro I _ errors b h
    calc
      (∑ i, errors i ^ 2) ≤ ∑ _i : I, b ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = (Fintype.card I : ℝ) * b ^ 2 := by simp
  · intro E _ _ F μ L θ hμ hL θ0 θ1 scale z minimizer x v y r error B B0 bounded mix
      primal auxiliary certificate
    let P (k : ℕ) := Real.sqrt (potential F μ z (x k) (v k))
    let a := Real.sqrt (1 - θ)
    let d := Real.sqrt (2 / L) * B
    change ∀ k, P k ≤ a ^ k * P 0 + d / (1 - a)
    have a0 : 0 ≤ a := Real.sqrt_nonneg _
    have a1 : a < 1 := by
      dsimp [a]
      rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)]
      linarith only [θ0]
    have d0 : 0 ≤ d := mul_nonneg (Real.sqrt_nonneg _) B0
    have one_step (k : ℕ) : P (k + 1) ≤ a * P k + d := by
      have step := sqrt_step F μ L θ hμ hL θ0.le θ1 scale
        (x k) (y k) (v k) z (x (k + 1)) (r k) (error k)
        minimizer (mix k) (primal k) (certificate k)
      dsimp only at step
      rw [← auxiliary k] at step
      exact step.trans (add_le_add (le_refl _)
        (mul_le_mul_of_nonneg_left (bounded k) (Real.sqrt_nonneg (2 / L))))
    have denom : 0 < 1 - a := sub_pos.mpr a1
    have steady : a * (d / (1 - a)) + d = d / (1 - a) := by
      field_simp
      ring
    intro k
    induction k with
    | zero =>
        rw [pow_zero, one_mul]
        exact le_add_of_nonneg_right (div_nonneg d0 denom.le)
    | succ k ih =>
        calc
          P (k + 1) ≤ a * P k + d := one_step k
          _ ≤ a * (a ^ k * P 0 + d / (1 - a)) + d :=
            add_le_add (mul_le_mul_of_nonneg_left ih a0) (le_refl d)
          _ = a ^ (k + 1) * P 0 + d / (1 - a) := by
            rw [mul_add, add_assoc, steady, pow_succ]
            ring
  · intro θ θ1
    have hs := Real.sq_sqrt (sub_nonneg.mpr θ1 : 0 ≤ 1 - θ)
    nlinarith only [hs, sq_nonneg (Real.sqrt (1 - θ) - 1)]
