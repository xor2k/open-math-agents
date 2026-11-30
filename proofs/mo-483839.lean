import OMAStatements.S_mo_483839
import Mathlib


/-!
Witness: F t = φ t * (1 - i t) with the even real profile
φ t = (1 - |t|) (3 - |t|) / 4 on [-1,1], 0 elsewhere (that is (1-|t|) - (1-t^2)/4).
With E u = ∫ cos(u t) φ t dt (even, real) one has
  ∫ e^(iut) F t dt = E u - E' u,  ∫ e^(iut) F t (1 + i t) dt = E u - E'' u.
Closed form: E u = 2 (1 - cos u)/u^2 - (sin u - u cos u)/u^3 (E 0 = 2/3).
-/

namespace OMA.P_mo_483839

open MeasureTheory

noncomputable def φ (t : ℝ) : ℝ := if |t| ≤ 1 then (1 - |t|) * (3 - |t|) / 4 else 0

noncomputable def F (t : ℝ) : ℂ := (φ t : ℂ) * (1 - Complex.I * (t : ℂ))

lemma φ_eq (t : ℝ) : φ t = max (1 - |t|) 0 * (3 - |t|) / 4 := by
  unfold φ
  split_ifs with h
  · rw [max_eq_left (by linarith)]
  · rw [max_eq_right (by linarith)]; ring

lemma φ_cont : Continuous φ := by
  have : φ = fun t => max (1 - |t|) 0 * (3 - |t|) / 4 := funext φ_eq
  rw [this]; fun_prop

lemma F_cont : Continuous F := by
  unfold F
  exact (Complex.continuous_ofReal.comp φ_cont).mul (by fun_prop)

lemma F_hcs : HasCompactSupport F := by
  apply HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  intro t ht
  have h : ¬ |t| ≤ 1 := by
    rw [abs_le]; intro h; exact ht ⟨h.1, h.2⟩
  simp [F, φ, h]

lemma F_real (t : ℝ) : ∃ r : ℝ, F t * (1 + Complex.I * (t : ℂ)) = (r : ℂ) := by
  refine ⟨φ t * (1 + t ^ 2), ?_⟩
  unfold F
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma hf_φ_zero (t : ℝ) (h : 1 ≤ |t|) : φ t = 0 := by
  unfold φ
  split_ifs with h'
  · have : |t| = 1 := le_antisymm h' h
    rw [this]; ring
  · rfl

lemma hf_φ_pos (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : φ t = (3 - 4*t + t^2)/4 := by
  unfold φ
  rw [if_pos (by rw [abs_le]; constructor <;> linarith), abs_of_nonneg h0]; ring

lemma hf_φ_neg (t : ℝ) (h0 : -1 ≤ t) (h1 : t ≤ 0) : φ t = (3 + 4*t + t^2)/4 := by
  unfold φ
  rw [if_pos (by rw [abs_le]; constructor <;> linarith), abs_of_nonpos h1]; ring

lemma hf_red (g : ℝ → ℂ) (hg : Continuous g) :
    (∫ t : ℝ, g t * (φ t : ℂ)) =
      (∫ t in (-1:ℝ)..0, g t * (φ t : ℂ)) + ∫ t in (0:ℝ)..1, g t * (φ t : ℂ) := by
  have hc : Continuous (fun t => g t * (φ t : ℂ)) :=
    hg.mul (Complex.continuous_ofReal.comp φ_cont)
  rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  rw [intervalIntegral.integral_of_le (by norm_num)]
  rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro t ht
  have : 1 ≤ |t| := by
    rw [Set.mem_Ioc] at ht
    rw [← not_lt, abs_lt]
    exact fun hc => ht ⟨hc.1, hc.2.le⟩
  simp [hf_φ_zero t this]

lemma hf_poly_deriv (q0 q1 q2 q3 q4 z : ℂ) :
    HasDerivAt (fun z : ℂ => q0 + q1*z + q2*z^2 + q3*z^3 + q4*z^4)
      (q1 + 2*q2*z + 3*q3*z^2 + 4*q4*z^3) z := by
  have h1 := hasDerivAt_id z
  have h2 := hasDerivAt_pow 2 z
  have h3 := hasDerivAt_pow 3 z
  have h4 := hasDerivAt_pow 4 z
  have := ((((hasDerivAt_const z q0).add (h1.const_mul q1)).add (h2.const_mul q2)).add
    (h3.const_mul q3)).add (h4.const_mul q4)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  · norm_num
    ring
  · simp

noncomputable def hf_P (w c0 c1 c2 c3 c4 : ℂ) (z : ℂ) : ℂ :=
  Complex.exp (w*z) *
    ((c0/w - c1/w^2 + 2*c2/w^3 - 6*c3/w^4 + 24*c4/w^5)
      + (c1/w - 2*c2/w^2 + 6*c3/w^3 - 24*c4/w^4)*z
      + (c2/w - 3*c3/w^2 + 12*c4/w^3)*z^2
      + (c3/w - 4*c4/w^2)*z^3 + (c4/w)*z^4)

lemma hf_ftc (w c0 c1 c2 c3 c4 : ℂ) (hw : w ≠ 0) (a b : ℝ) :
    (∫ t in a..b, Complex.exp (w * t) * (c0 + c1*t + c2*t^2 + c3*t^3 + c4*t^4)) =
      hf_P w c0 c1 c2 c3 c4 b - hf_P w c0 c1 c2 c3 c4 a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    have h := ((((hasDerivAt_id (x:ℂ)).const_mul w).cexp).mul
      (hf_poly_deriv (c0/w - c1/w^2 + 2*c2/w^3 - 6*c3/w^4 + 24*c4/w^5)
        (c1/w - 2*c2/w^2 + 6*c3/w^3 - 24*c4/w^4) (c2/w - 3*c3/w^2 + 12*c4/w^3)
        (c3/w - 4*c4/w^2) (c4/w) (x:ℂ))).comp_ofReal
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · simp only [id]
      field_simp
      ring
    · simp [hf_P]
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _

lemma hf_ftc0 (c0 c1 c2 c3 c4 : ℂ) (a b : ℝ) :
    (∫ t in a..b, (c0 + c1*t + c2*t^2 + c3*t^3 + c4*t^4 : ℂ)) =
      ((c0*b + c1/2*b^2 + c2/3*b^3 + c3/4*b^4 + c4/5*b^5 : ℂ) -
        (c0*a + c1/2*a^2 + c2/3*a^3 + c3/4*a^4 + c4/5*a^5 : ℂ)) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x _
    have h := (hf_poly_deriv 0 c0 (c1/2) (c2/3) (c3/4) (x:ℂ)).add
      ((hasDerivAt_pow 5 (x:ℂ)).const_mul (c4/5))
    have h' := h.comp_ofReal
    refine (h'.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · norm_num
      ring
    · simp
  · exact (by fun_prop : Continuous _).intervalIntegrable _ _

lemma hf_e1 (u : ℝ) : Complex.exp ((u:ℂ) * Complex.I * ((1:ℝ):ℂ)) =
    Complex.cos u + Complex.sin u * Complex.I := by
  rw [show (u:ℂ) * Complex.I * ((1:ℝ):ℂ) = (u:ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]

lemma hf_em (u : ℝ) : Complex.exp ((u:ℂ) * Complex.I * ((-1:ℝ):ℂ)) =
    Complex.cos u - Complex.sin u * Complex.I := by
  rw [show (u:ℂ) * Complex.I * ((-1:ℝ):ℂ) = ((-u:ℝ):ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]; ring

lemma hf_e0 (u : ℝ) : Complex.exp ((u:ℂ) * Complex.I * ((0:ℝ):ℂ)) = 1 := by
  simp

lemma hf_Ipow : Complex.I^2 = -1 ∧ Complex.I^3 = -Complex.I ∧ Complex.I^4 = 1 ∧
    Complex.I^5 = Complex.I ∧ Complex.I^6 = -1 ∧ Complex.I^7 = -Complex.I ∧
    Complex.I^8 = 1 := by
  have h := Complex.I_sq
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination Complex.I * h
  · linear_combination (Complex.I^2 - 1) * h
  · linear_combination (Complex.I^3 - Complex.I) * h
  · linear_combination (Complex.I^4 - Complex.I^2 + 1) * h
  · linear_combination (Complex.I^5 - Complex.I^3 + Complex.I) * h
  · linear_combination (Complex.I^6 - Complex.I^4 + Complex.I^2 - 1) * h

lemma hf_intF (u : ℝ) (hu : u ≠ 0) :
    (∫ t : ℝ, Complex.exp ((u*t : ℝ) * Complex.I) * F t) =
      (((2*u^2 + 4*u - (u^2+u)*Real.cos u - (u^2+u+3)*Real.sin u) / u^4 : ℝ) : ℂ) := by
  have hw : (u:ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hu) Complex.I_ne_zero
  calc (∫ t : ℝ, Complex.exp ((u*t : ℝ) * Complex.I) * F t)
      = ∫ t : ℝ, (Complex.exp ((u*t : ℝ) * Complex.I) * (1 - Complex.I * t)) * (φ t : ℂ) := by
        congr 1; funext t; unfold F; ring
    _ = _ := hf_red _ (by fun_prop)
    _ = (∫ t in (-1:ℝ)..0, Complex.exp (((u:ℂ) * Complex.I) * t) *
            (3/4 + (4 - 3*Complex.I)/4*t + (1 - 4*Complex.I)/4*t^2 + (-Complex.I/4)*t^3 + 0*t^4)) +
          ∫ t in (0:ℝ)..1, Complex.exp (((u:ℂ) * Complex.I) * t) *
            (3/4 + (-4 - 3*Complex.I)/4*t + (1 + 4*Complex.I)/4*t^2 + (-Complex.I/4)*t^3 + 0*t^4) := by
        congr 1
        · apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by norm_num)] at ht
          dsimp only
          rw [hf_φ_neg t ht.1 ht.2]; push_cast; ring_nf
        · apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by norm_num)] at ht
          dsimp only
          rw [hf_φ_pos t ht.1 ht.2]; push_cast; ring_nf
    _ = _ := by
        rw [hf_ftc _ _ _ _ _ _ hw, hf_ftc _ _ _ _ _ _ hw]
        unfold hf_P
        rw [hf_e1, hf_em, hf_e0]
        push_cast
        have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu
        obtain ⟨i2, i3, i4, i5, i6, i7, i8⟩ := hf_Ipow
        field_simp
        ring_nf
        simp only [i3, i5]
        ring

lemma hf_intF0 : (∫ t : ℝ, Complex.exp (((0:ℝ)*t : ℝ) * Complex.I) * F t) = (((2/3 : ℝ)) : ℂ) := by
  calc (∫ t : ℝ, Complex.exp (((0:ℝ)*t : ℝ) * Complex.I) * F t)
      = ∫ t : ℝ, (1 - Complex.I * t) * (φ t : ℂ) := by
        congr 1; funext t; unfold F; simp; ring
    _ = _ := hf_red _ (by fun_prop)
    _ = (∫ t in (-1:ℝ)..0,
            (3/4 + (4 - 3*Complex.I)/4*t + (1 - 4*Complex.I)/4*t^2 + (-Complex.I/4)*t^3
              + 0*t^4 : ℂ)) +
          ∫ t in (0:ℝ)..1,
            (3/4 + (-4 - 3*Complex.I)/4*t + (1 + 4*Complex.I)/4*t^2 + (-Complex.I/4)*t^3
              + 0*t^4 : ℂ) := by
        congr 1
        · apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by norm_num)] at ht
          dsimp only
          rw [hf_φ_neg t ht.1 ht.2]; push_cast; ring
        · apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by norm_num)] at ht
          dsimp only
          rw [hf_φ_pos t ht.1 ht.2]; push_cast; ring
    _ = _ := by
        rw [hf_ftc0, hf_ftc0]
        push_cast
        ring

lemma hf_intG_gen (u : ℝ) (hu : u ≠ 0) :
    (∫ t : ℝ, Complex.exp ((u*t : ℝ) * Complex.I) * (F t * (1 + Complex.I * (t : ℂ)))) =
      (((2*u^3 - 2*u^3*Real.cos u + 2*u^2*Real.sin u - 12*u + 12*Real.sin u) / u^5 : ℝ) : ℂ) := by
  have hw : (u:ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hu) Complex.I_ne_zero
  calc (∫ t : ℝ, Complex.exp ((u*t : ℝ) * Complex.I) * (F t * (1 + Complex.I * (t : ℂ))))
      = ∫ t : ℝ, (Complex.exp ((u*t : ℝ) * Complex.I) * (1 + (t:ℂ)^2)) * (φ t : ℂ) := by
        congr 1; funext t; unfold F
        linear_combination (-(Complex.exp (((u*t:ℝ):ℂ) * Complex.I)) * (φ t : ℂ) * (t:ℂ)^2) *
          Complex.I_sq
    _ = _ := hf_red _ (by fun_prop)
    _ = (∫ t in (-1:ℝ)..0, Complex.exp (((u:ℂ) * Complex.I) * t) *
            (3/4 + 1*t + 1*t^2 + 1*t^3 + 1/4*t^4)) +
          ∫ t in (0:ℝ)..1, Complex.exp (((u:ℂ) * Complex.I) * t) *
            (3/4 + (-1)*t + 1*t^2 + (-1)*t^3 + 1/4*t^4) := by
        congr 1
        · apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by norm_num)] at ht
          dsimp only
          rw [hf_φ_neg t ht.1 ht.2]; push_cast; ring_nf
        · apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le (by norm_num)] at ht
          dsimp only
          rw [hf_φ_pos t ht.1 ht.2]; push_cast; ring_nf
    _ = _ := by
        rw [hf_ftc _ _ _ _ _ _ hw, hf_ftc _ _ _ _ _ _ hw]
        unfold hf_P
        rw [hf_e1, hf_em, hf_e0]
        push_cast
        have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu
        obtain ⟨i2, i3, i4, i5, i6, i7, i8⟩ := hf_Ipow
        field_simp
        ring_nf
        simp only [i3, i5]
        ring

lemma hf_intG : (∫ t : ℝ, Complex.exp (((6:ℝ)*t : ℝ) * Complex.I) *
    (F t * (1 + Complex.I * (t : ℂ)))) =
      (((360 - 432*Real.cos 6 + 84*Real.sin 6) / 6^5 : ℝ) : ℂ) := by
  rw [hf_intG_gen 6 (by norm_num)]
  congr 1
  ring

section hf_ineq_section

open Real

/-- Upper bound for cos via the half-angle formula. -/
lemma hf_cos_upper (x : ℝ) (h0 : 0 ≤ x) (h4 : x ≤ 4) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hs := Real.sin_ge_sub_cube (x := x / 2) (by linarith)
  have hp : 0 ≤ x / 2 - (x / 2) ^ 3 / 6 := by
    have : (x / 2) ^ 2 ≤ 4 := by nlinarith
    have : (x / 2) ^ 3 / 6 = (x / 2) * ((x / 2) ^ 2 / 6) := by ring
    rw [this]
    nlinarith
  have hsq : (x / 2 - (x / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (x / 2) ^ 2 :=
    pow_le_pow_left₀ hp hs 2
  have hc : Real.cos x = 2 * Real.cos (x / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; ring_nf
  have h1 := Real.sin_sq_add_cos_sq (x / 2)
  nlinarith [pow_nonneg h0 6]

/-- Circle bound: a linear combination of cos and sin. -/
lemma hf_circle (A B X c s : ℝ) (hX : 0 ≤ X) (h : A ^ 2 + B ^ 2 ≤ X ^ 2)
    (hcs : s ^ 2 + c ^ 2 = 1) : A * c + B * s ≤ X := by
  have h2 : (A * c + B * s) ^ 2 ≤ X ^ 2 := by
    nlinarith [sq_nonneg (A * s - B * c)]
  nlinarith [sq_nonneg (A * c + B * s + X)]

/-- Half-angle form of the negative-side expression. -/
lemma hf_half (v : ℝ) :
    2 * v ^ 2 - 4 * v - (v ^ 2 - v) * Real.cos v + (v ^ 2 - v + 3) * Real.sin v
      = (3 * v ^ 2 - 5 * v) * Real.sin (v / 2) ^ 2 + (v ^ 2 - 3 * v) * Real.cos (v / 2) ^ 2
        + 2 * (v ^ 2 - v + 3) * Real.sin (v / 2) * Real.cos (v / 2) := by
  have hc : Real.cos v = Real.cos (2 * (v / 2)) := by ring_nf
  have hs : Real.sin v = Real.sin (2 * (v / 2)) := by ring_nf
  rw [hc, hs, Real.cos_two_mul, Real.sin_two_mul]
  have h1 := Real.sin_sq_add_cos_sq (v / 2)
  linear_combination (5 * v - 3 * v ^ 2) * h1

/-- Quadratic form argument with S = -k C + d. -/
lemma hf_quadform (v k : ℝ)
    (hd : 0 ≤ Real.sin (v / 2) + k * Real.cos (v / 2))
    (hCl : 0 ≤ Real.cos (v / 2) * ((v ^ 2 - v + 3) - k * (3 * v ^ 2 - 5 * v)))
    (ha : 0 ≤ 3 * v ^ 2 - 5 * v)
    (hq : 0 ≤ (3 * v ^ 2 - 5 * v) * k ^ 2 - 2 * (v ^ 2 - v + 3) * k + (v ^ 2 - 3 * v)) :
    0 ≤ 2 * v ^ 2 - 4 * v - (v ^ 2 - v) * Real.cos v + (v ^ 2 - v + 3) * Real.sin v := by
  rw [hf_half]
  set S := Real.sin (v / 2)
  set C := Real.cos (v / 2)
  have key : (3 * v ^ 2 - 5 * v) * S ^ 2 + (v ^ 2 - 3 * v) * C ^ 2
        + 2 * (v ^ 2 - v + 3) * S * C
      = C ^ 2 * ((3 * v ^ 2 - 5 * v) * k ^ 2 - 2 * (v ^ 2 - v + 3) * k + (v ^ 2 - 3 * v))
        + 2 * (S + k * C) * (C * ((v ^ 2 - v + 3) - k * (3 * v ^ 2 - 5 * v)))
        + (3 * v ^ 2 - 5 * v) * (S + k * C) ^ 2 := by ring
  rw [key]
  have t1 := mul_nonneg (sq_nonneg C) hq
  have t2 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd) hCl
  have t3 := mul_nonneg ha (sq_nonneg (S + k * C))
  linarith

/-- For v in [π, v1]: sin(v/2) + k cos(v/2) ≥ 0, given a numeric certificate. -/
lemma hf_tanlow (v v1 k : ℝ) (hk : 0 ≤ k) (hv : π ≤ v) (hv1 : v ≤ v1)
    (hyl0 : 0 ≤ 3.14159 - v1 / 2) (hyl4 : 3.14159 - v1 / 2 ≤ 4)
    (hnum : k * (1 - (3.14159 - v1 / 2) ^ 2 / 2 + (3.14159 - v1 / 2) ^ 4 / 24)
      ≤ (3.14159 - v1 / 2) - (3.14159 - v1 / 2) ^ 3 / 6) :
    0 ≤ Real.sin (v / 2) + k * Real.cos (v / 2) := by
  have hpi := Real.pi_gt_d6
  set yl : ℝ := 3.14159 - v1 / 2 with hyl
  have hS : Real.sin (v / 2) = Real.sin (π - v / 2) := (Real.sin_pi_sub _).symm
  have hC : Real.cos (v / 2) = - Real.cos (π - v / 2) := by rw [Real.cos_pi_sub]; ring
  have hy1 : yl ≤ π - v / 2 := by rw [hyl]; linarith
  have hy2 : π - v / 2 ≤ π / 2 := by linarith
  have hsin : Real.sin yl ≤ Real.sin (π - v / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy2 hy1
  have hcos : Real.cos (π - v / 2) ≤ Real.cos yl :=
    Real.cos_le_cos_of_nonneg_of_le_pi hyl0 (by linarith [Real.pi_pos]) hy1
  have hs0 := Real.sin_ge_sub_cube hyl0
  have hc0 := hf_cos_upper yl hyl0 hyl4
  rw [hS, hC]
  nlinarith [mul_le_mul_of_nonneg_left hcos hk, mul_le_mul_of_nonneg_left hc0 hk]

/-- Positive side. -/
lemma hf_pos (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ 2*u^2 + 4*u - (u^2+u)*Real.cos u - (u^2+u+3)*Real.sin u := by
  rcases le_total u 1 with h1 | h1
  · have hc := hf_cos_upper u hu (by linarith)
    have hb := Real.sin_bound (x := u) (by rw [abs_of_nonneg hu]; exact h1)
    rw [abs_of_nonneg hu] at hb
    have hs := (abs_le.mp hb).2
    have hA : 0 ≤ u ^ 2 + u := by positivity
    have hB : 0 ≤ u ^ 2 + u + 3 := by positivity
    have e1 := mul_le_mul_of_nonneg_left hc hA
    have e2 := mul_le_mul_of_nonneg_left (show Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 100 by
      linarith) hB
    have hg : 0 ≤ 2 / 3 + 19 * u / 200 - 31 * u ^ 2 / 600 - u ^ 3 / 100 := by
      nlinarith [pow_le_one₀ hu h1 (n := 2), pow_le_one₀ hu h1 (n := 3)]
    have hpoly : 2*u^2 + 4*u - (u^2+u)*(1 - u ^ 2 / 2 + u ^ 4 / 24)
        - (u^2+u+3)*(u - u ^ 3 / 6 + u ^ 5 / 100)
        = u ^ 4 * (2 / 3 + 19 * u / 200 - 31 * u ^ 2 / 600 - u ^ 3 / 100) := by ring
    have := mul_nonneg (pow_nonneg hu 4) hg
    linarith
  · have hX : 0 ≤ 2 * u ^ 2 + 4 * u := by positivity
    have hw : 0 ≤ u - 1 := by linarith
    have hpol : (u ^ 2 + u) ^ 2 + (u ^ 2 + u + 3) ^ 2 ≤ (2 * u ^ 2 + 4 * u) ^ 2 := by
      nlinarith [mul_nonneg hw (pow_nonneg hu 3), mul_nonneg hw (pow_nonneg hu 2),
        mul_nonneg hw hu, pow_nonneg hu 3, pow_nonneg hu 4]
    have h := hf_circle (u ^ 2 + u) (u ^ 2 + u + 3) (2 * u ^ 2 + 4 * u)
      (Real.cos u) (Real.sin u) hX hpol (Real.sin_sq_add_cos_sq u)
    linarith

/-- Negative side, written in v = -u. -/
lemma hf_neg (v : ℝ) (hv : 0 ≤ v) :
    0 ≤ 2 * v ^ 2 - 4 * v - (v ^ 2 - v) * Real.cos v + (v ^ 2 - v + 3) * Real.sin v := by
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d2
  rcases le_total v 1 with h1 | h1
  · have hc := Real.one_sub_sq_div_two_le_cos (x := v)
    have hs := Real.sin_ge_sub_cube hv
    have hA : 0 ≤ v - v ^ 2 := by nlinarith
    have hB : 0 ≤ v ^ 2 - v + 3 := by nlinarith
    have e1 := mul_le_mul_of_nonneg_left hc hA
    have e2 := mul_le_mul_of_nonneg_left hs hB
    have hpoly : 2 * v ^ 2 - 4 * v + (v - v ^ 2) * (1 - v ^ 2 / 2)
        + (v ^ 2 - v + 3) * (v - v ^ 3 / 6) = v ^ 4 * (2 / 3 - v / 6) := by ring
    have := mul_nonneg (pow_nonneg hv 4) (show 0 ≤ 2 / 3 - v / 6 by linarith)
    nlinarith
  rcases le_total v (5 / 3) with h2 | h2
  · have hc := hf_cos_upper v hv (by linarith)
    have hs := Real.sin_ge_sub_cube hv
    have hA : 0 ≤ v ^ 2 - v := by nlinarith
    have hB : 0 ≤ v ^ 2 - v + 3 := by nlinarith
    have e1 := mul_le_mul_of_nonneg_left hc hA
    have e2 := mul_le_mul_of_nonneg_left hs hB
    have hpoly : 2 * v ^ 2 - 4 * v - (v ^ 2 - v) * (1 - v ^ 2 / 2 + v ^ 4 / 24)
        + (v ^ 2 - v + 3) * (v - v ^ 3 / 6) = v ^ 4 * (2 / 3 - v / 8 - v ^ 2 / 24) := by ring
    have := mul_nonneg (pow_nonneg hv 4) (show 0 ≤ 2 / 3 - v / 8 - v ^ 2 / 24 by nlinarith)
    nlinarith
  have ha : 0 ≤ 3 * v ^ 2 - 5 * v := by nlinarith
  rcases le_total v π with h3 | h3
  · -- tan bound: sin(v/2) ≥ (v/2) cos(v/2)
    have hC0 : 0 ≤ Real.cos (v / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hd : 0 ≤ Real.sin (v / 2) + (-(v / 2)) * Real.cos (v / 2) := by
      rcases lt_or_eq_of_le (show v / 2 ≤ π / 2 by linarith) with hlt | heq
      · have hCp : 0 < Real.cos (v / 2) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
        have ht := Real.le_tan (by linarith) hlt
        rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hCp] at ht
        linarith
      · rw [heq, Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num
    refine hf_quadform v (-(v / 2)) hd ?_ ha ?_
    · apply mul_nonneg hC0; nlinarith
    · have : (3 * v ^ 2 - 5 * v) * (-(v / 2)) ^ 2 - 2 * (v ^ 2 - v + 3) * (-(v / 2))
          + (v ^ 2 - 3 * v) = v ^ 3 * (3 * v - 1) / 4 := by ring
      rw [this]
      have : 0 ≤ v ^ 3 := by positivity
      have : 0 ≤ 3 * v - 1 := by linarith
      positivity
  rcases le_total v (26 / 5) with h4 | h4
  · have hCn : Real.cos (v / 2) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    rcases le_total v 4 with h5 | h5
    · refine hf_quadform v 2 (hf_tanlow v 4 2 (by norm_num) h3 h5
        (by norm_num) (by norm_num) (by norm_num)) ?_ ha ?_
      · exact mul_nonneg_of_nonpos_of_nonpos hCn (by nlinarith)
      · nlinarith
    rcases le_total v (23 / 5) with h6 | h6
    · refine hf_quadform v (11 / 10) (hf_tanlow v (23 / 5) (11 / 10) (by norm_num) h3 h6
        (by norm_num) (by norm_num) (by norm_num)) ?_ ha ?_
      · exact mul_nonneg_of_nonpos_of_nonpos hCn (by nlinarith)
      · nlinarith
    rcases le_total v 5 with h7 | h7
    · refine hf_quadform v (74 / 100) (hf_tanlow v 5 (74 / 100) (by norm_num) h3 h7
        (by norm_num) (by norm_num) (by norm_num)) ?_ ha ?_
      · exact mul_nonneg_of_nonpos_of_nonpos hCn (by nlinarith)
      · nlinarith
    · refine hf_quadform v (6 / 10) (hf_tanlow v (26 / 5) (6 / 10) (by norm_num) h3 h4
        (by norm_num) (by norm_num) (by norm_num)) ?_ ha ?_
      · exact mul_nonneg_of_nonpos_of_nonpos hCn (by nlinarith)
      · nlinarith
  · have hX : 0 ≤ 2 * v ^ 2 - 4 * v := by nlinarith
    have hw : 0 ≤ v - 26 / 5 := by linarith
    have h := hf_circle (v ^ 2 - v) (-(v ^ 2 - v + 3)) (2 * v ^ 2 - 4 * v)
      (Real.cos v) (Real.sin v) hX (by
        nlinarith [mul_nonneg hw (pow_nonneg hv 3), mul_nonneg hw (pow_nonneg hv 2),
          mul_nonneg hw hv, pow_nonneg hw 2, mul_nonneg (pow_nonneg hw 2) (pow_nonneg hv 2),
          pow_nonneg hw 3, pow_nonneg hw 4])
      (Real.sin_sq_add_cos_sq v)
    linarith

lemma hf_P_nonneg (u : ℝ) :
    0 ≤ 2*u^2 + 4*u - (u^2+u)*Real.cos u - (u^2+u+3)*Real.sin u := by
  rcases le_total 0 u with hu | hu
  · exact hf_pos u hu
  · have h := hf_neg (-u) (by linarith)
    rw [Real.cos_neg, Real.sin_neg] at h
    linear_combination h

end hf_ineq_section

lemma hf_G6_neg : 360 - 432*Real.cos 6 + 84*Real.sin 6 < 0 := by
  have hp1 := Real.pi_gt_d4
  have hp2 := Real.pi_lt_d4
  set d : ℝ := 2*Real.pi - 6 with hd
  have h6 : (6:ℝ) = -d + 2*Real.pi := by rw [hd]; ring
  have hc : Real.cos 6 = Real.cos d := by rw [h6, Real.cos_add_two_pi, Real.cos_neg]
  have hs : Real.sin 6 = - Real.sin d := by rw [h6, Real.sin_add_two_pi, Real.sin_neg]
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hd1 : d ≤ 0.2833 := by rw [hd]; linarith
  have hsd : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd0 (by linarith)
  have hcd := Real.one_sub_sq_div_two_le_cos (x := d)
  have hdd : d^2 ≤ 0.2833^2 := by nlinarith
  rw [hc, hs]
  nlinarith

/-- the Fourier transform of F is real and nonnegative: it equals E u - E' u. -/
lemma nice_F : OMA.S_mo_483839.Nice F := by
  intro u
  by_cases hu : u = 0
  · subst hu
    exact ⟨2/3, by norm_num, hf_intF0⟩
  · refine ⟨_, ?_, hf_intF u hu⟩
    exact div_nonneg (hf_P_nonneg u) (by positivity)

/-- at u = 6 the Fourier transform of F (1 + i t), namely E 6 - E'' 6, is negative. -/
lemma not_nice_G : ¬ OMA.S_mo_483839.Nice (fun t : ℝ => F t * (1 + Complex.I * (t : ℂ))) := by
  intro h
  obtain ⟨r, hr, hr'⟩ := h 6
  rw [hf_intG] at hr'
  have heq := Complex.ofReal_injective hr'
  have hn := hf_G6_neg
  have : (360 - 432*Real.cos 6 + 84*Real.sin 6) / 6^5 < 0 := div_neg_of_neg_of_pos hn (by norm_num)
  linarith

end OMA.P_mo_483839

open OMA.P_mo_483839 in
theorem OMA.solution : type_of% @OMA.S_mo_483839.main :=
  ⟨F, F_cont, F_hcs, nice_F, F_real, not_nice_G⟩
