import OMAStatements.S_mo_209033
import Mathlib

open OMA.S_mo_209033
open Filter Set
open scoped Topology BigOperators ComplexConjugate

namespace MO209033

noncomputable def a (n : ℕ) : ℝ := n + 1 / 2

lemma a_pos (n : ℕ) : 0 < a n := by unfold a; positivity

noncomputable def d (n : ℕ) (t : ℝ) : ℝ := t / a n - Real.arctan (t / a n)

lemma atan_error {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u - Real.arctan u ∧ u - Real.arctan u ≤ u ^ 2 := by
  rcases hu.eq_or_lt with h | h
  · simp [← h]
  let f : ℝ → ℝ := fun x => x - Real.arctan x
  have hd (x : ℝ) : HasDerivAt f (1 - 1 / (1 + x ^ 2)) x :=
    (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
  obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope f h
    (by fun_prop) (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  rw [(hd x).deriv] at he
  change _ = (u - Real.arctan u - (0 - Real.arctan 0)) / (u - 0) at he
  simp only [Real.arctan_zero, sub_zero] at he
  have he' := (eq_div_iff h.ne').mp he
  have hp : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hn : 0 ≤ 1 - 1 / (1 + x ^ 2) := by
    rw [sub_nonneg, div_le_iff₀ hp]
    nlinarith
  have hb : 1 - 1 / (1 + x ^ 2) ≤ x := by
    have hh : 1 - 1 / (1 + x ^ 2) = x ^ 2 / (1 + x ^ 2) := by field_simp; ring
    rw [hh, div_le_iff₀ hp]
    have hx0 := hx.1.le
    nlinarith [mul_nonneg hx0 (sq_nonneg (x - 1))]
  constructor
  · rw [← he']; positivity
  · rw [← he']; simpa [pow_two] using mul_le_mul_of_nonneg_right (hb.trans hx.2.le) hu

lemma d_bound (n : ℕ) {t R : ℝ} (ht : t ∈ Icc 0 R) :
    ‖d n t‖ ≤ (2 * R) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2) := by
  have h := atan_error (div_nonneg ht.1 (a_pos n).le)
  unfold d
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  refine h.2.trans ?_
  rw [mul_one_div, ← div_pow]
  apply pow_le_pow_left₀ (div_nonneg ht.1 (a_pos n).le) _ 2
  apply (div_le_div_of_nonneg_right ht.2 (a_pos n).le).trans
  rw [div_le_div_iff₀ (a_pos n) (by positivity)]
  have hR : 0 ≤ R := ht.1.trans ht.2
  unfold a
  nlinarith [mul_nonneg hR (Nat.cast_nonneg (α := ℝ) n)]

lemma majorant (R : ℝ) :
    Summable (fun n : ℕ => (2 * R) ^ 2 * (1 / ((n : ℝ) + 1) ^ 2)) := by
  have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
  exact (by simpa only [Nat.cast_add, Nat.cast_one] using
    ((summable_nat_add_iff 1).2 h).mul_left ((2 * R) ^ 2))

lemma sum_d {t : ℝ} (ht : 0 ≤ t) : Summable (fun n => d n t) :=
  Summable.of_norm_bounded (majorant t) (fun n => d_bound n ⟨ht, le_rfl⟩)

lemma half_harmonic (n : ℕ) :
    (∑ k ∈ Finset.range n, (a k)⁻¹) = 2 * (harmonic (2*n) : ℝ) - (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      harmonic_succ (2*n+1), harmonic_succ (2*n), harmonic_succ n]
    push_cast
    unfold a
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    field_simp
    ring

noncomputable def c : ℝ := Real.eulerMascheroniConstant + 2 * Real.log 2

lemma half_limit :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (n+1), (a k)⁻¹) - Real.log n)
      atTop (𝓝 c) := by
  have h₂ : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have h₃ : Tendsto (fun n : ℕ => (a n)⁻¹) atTop (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    exact tendsto_atTop_mono (fun n => by dsimp [a]; linarith)
      tendsto_natCast_atTop_atTop
  have h := (((Real.tendsto_harmonic_sub_log.comp h₂).const_mul 2).sub
      Real.tendsto_harmonic_sub_log).add (h₃.add tendsto_const_nhds :
      Tendsto (fun n => (a n)⁻¹ + 2 * Real.log 2) atTop
        (𝓝 (0 + 2 * Real.log 2)))
  have hc : 2 * Real.eulerMascheroniConstant - Real.eulerMascheroniConstant +
      (0 + 2 * Real.log 2) = c := by unfold c; ring
  rw [hc] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (n : ℝ) ≠ 0),
    Finset.sum_range_succ, half_harmonic]
  ring

noncomputable def phase (t : ℝ) : ℝ := c * t - ∑' n, d n t

lemma phase_cont (R : ℝ) : ContinuousOn phase (Icc 0 R) := by
  apply (by fun_prop : ContinuousOn (fun t : ℝ => c * t) (Icc 0 R)).sub
  exact continuousOn_tsum (fun n => by unfold d; fun_prop) (majorant R) (fun n _ ht => d_bound n ht)

lemma phase_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => -(Real.log n * t) +
      ∑ k ∈ Finset.range (n+1), Real.arctan (t / a k)) atTop (𝓝 (phase t)) := by
  have hs : Tendsto (fun n => ∑ k ∈ Finset.range (n+1), d k t)
      atTop (𝓝 (∑' k, d k t)) :=
    (sum_d ht).hasSum.tendsto_sum_nat.comp
      (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)
  refine ((half_limit.mul_const t).sub hs).congr (fun n => ?_)
  dsimp [d]
  rw [Finset.sum_sub_distrib]
  simp only [div_eq_mul_inv]
  rw [← Finset.mul_sum]
  ring

lemma phase_upper (B : ℝ) :
    ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → phase t + B * t ≤ -t + C := by
  have h := Real.tendsto_sum_range_one_div_nat_succ_atTop
  obtain ⟨N, hN⟩ := (eventually_atTop.1 ((tendsto_atTop.1 h) (c + B + 1)))
  have hH : c + B + 1 ≤ ∑ k ∈ Finset.range N, (a k)⁻¹ := by
    refine (hN N le_rfl).trans (Finset.sum_le_sum (fun k _ => ?_))
    rw [one_div]
    exact inv_anti₀ (a_pos _) (by unfold a; linarith)
  refine ⟨(N : ℝ) * (Real.pi / 2), fun t ht => ?_⟩
  have hd := (sum_d ht).sum_le_tsum (Finset.range N)
    (fun n _ => (atan_error (div_nonneg ht (a_pos n).le)).1)
  have he : (∑ k ∈ Finset.range N, Real.arctan (t / a k)) ≤
      (N : ℝ) * (Real.pi / 2) := by
    simpa using (Finset.sum_le_sum (s := Finset.range N)
      (fun k _ => (Real.arctan_lt_pi_div_two (t / a k)).le))
  unfold phase
  simp only [Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.mul_sum] at hd
  have hh := mul_le_mul_of_nonneg_left hH ht
  simp only [← div_eq_mul_inv] at hd
  change t * (∑ k ∈ Finset.range N, (a k)⁻¹) -
    (∑ k ∈ Finset.range N, Real.arctan (t / a k)) ≤ ∑' n, d n t at hd
  linarith

noncomputable def E (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

lemma E_add (x y : ℝ) : E (x+y) = E x * E y := by
  simp [E, add_mul, Complex.exp_add]

lemma E_sub (x y : ℝ) : E (x-y) = E x / E y := by
  simp [E, sub_mul, Complex.exp_sub]

lemma E_conj (x : ℝ) : conj (E x) = E (-x) := by
  simp [E, ← Complex.exp_conj]

noncomputable def P (z : ℂ) (t : ℝ) : Prop := (‖z‖ : ℂ) * E t = z

lemma P.mul {z w : ℂ} {x y : ℝ} (hz : P z x) (hw : P w y) : P (z*w) (x+y) := by
  unfold P at *
  rw [norm_mul, Complex.ofReal_mul, E_add]
  linear_combination (‖w‖ : ℂ) * E y * hz + z * hw

lemma P.div {z w : ℂ} {x y : ℝ} (hz : P z x) (hw : P w y) : P (z/w) (x-y) := by
  unfold P at *
  rw [norm_div, Complex.ofReal_div, E_sub, div_mul_div_comm, hz, hw]

lemma P.conj {z : ℂ} {x : ℝ} (hz : P z x) : P (conj z) (-x) := by
  unfold P at *
  simpa [map_mul, E_conj] using congrArg (conj : ℂ → ℂ) hz

lemma P.arg (z : ℂ) : P z z.arg := Complex.norm_mul_exp_arg_mul_I z

lemma P.real {r : ℝ} (hr : 0 ≤ r) : P (r : ℂ) 0 := by
  simp [P, E, abs_of_nonneg hr]

lemma P.cpow {r : ℝ} (hr : 0 < r) (z : ℂ) :
    P ((r : ℂ) ^ z) (Real.log r * z.im) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log hr.le]
  unfold P E
  rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add]
  convert congrArg Complex.exp (Complex.re_add_im ((Real.log r : ℂ) * z)) using 2
  simp [Complex.mul_im]

lemma P.prod {ι : Type*} (S : Finset ι) (f : ι → ℂ) (g : ι → ℝ)
    (h : ∀ i ∈ S, P (f i) (g i)) : P (∏ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [P, E]
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

noncomputable def s (t : ℝ) : ℂ := (1/2 : ℝ) + (t : ℂ) * Complex.I

@[simp] lemma s_re (t : ℝ) : (s t).re = 1/2 := by simp [s]
@[simp] lemma s_im (t : ℝ) : (s t).im = t := by simp [s]

lemma s_conj (t : ℝ) : conj (s t) = 1 - s t := by
  apply Complex.ext <;> norm_num

lemma arg_right {z : ℂ} (h : 0 < z.re) : z.arg = Real.arctan (z.im / z.re) := by
  rw [← Complex.tan_arg, Real.arctan_tan]
  · exact Complex.neg_pi_div_two_lt_arg_iff.2 (Or.inl h)
  · exact lt_of_le_of_ne (Complex.arg_le_pi_div_two_iff.2 (Or.inl h.le))
      (fun he => h.ne' (Complex.arg_eq_pi_div_two_iff.1 he).1)

lemma gamma_phase {t : ℝ} (ht : 0 ≤ t) : P (Complex.Gamma (1-s t)) (phase t) := by
  let z := 1 - s t
  have hre (k : ℕ) : (z + k).re = a k := by simp [z, a]; ring
  have him (k : ℕ) : (z + k).im = -t := by simp [z]
  have hp (k : ℕ) : P (z + k) (-Real.arctan (t / a k)) := by
    have hh := arg_right (z := z + k) (by rw [hre]; exact a_pos k)
    rw [hre, him, neg_div, Real.arctan_neg] at hh
    exact hh ▸ P.arg (z+k)
  have he : ∀ᶠ n : ℕ in atTop,
      P (Complex.GammaSeq z n) (-(Real.log n * t) +
        ∑ k ∈ Finset.range (n+1), Real.arctan (t / a k)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have h₁ := P.cpow (r := n) (by exact_mod_cast hn) z
    have h₂ : P ((n.factorial : ℕ) : ℂ) 0 := by
      exact_mod_cast P.real (r := n.factorial) (by positivity)
    have h₃ := P.prod (Finset.range (n+1)) (fun k : ℕ => z + k)
        (fun k => -Real.arctan (t / a k)) (fun k _ => hp k)
    have himz : z.im = -t := by simp [z]
    simpa [Complex.GammaSeq, Finset.sum_neg_distrib, himz, mul_neg]
      using (h₁.mul h₂).div h₃
  have hG := Complex.GammaSeq_tendsto_Gamma z
  have hE : Continuous E := by unfold E; fun_prop
  exact tendsto_nhds_unique_of_eventuallyEq
    ((Complex.continuous_ofReal.tendsto _ |>.comp hG.norm).mul
      ((hE.tendsto _).comp (phase_limit ht))) hG he

noncomputable def v (t : ℝ) : ℂ := Complex.sin ((Real.pi : ℂ) * s t / 2)
noncomputable def w (t : ℝ) : ℂ := (2 : ℂ) ^ s t
noncomputable def u (t : ℝ) : ℂ := 1 - (w t)⁻¹
noncomputable def X (t : ℝ) : ℂ :=
  w t * (Real.pi : ℂ) ^ (s t - 1) * v t * Complex.Gamma (1-s t)

lemma cpow_conjr {r : ℝ} (hr : 0 < r) (z : ℂ) :
    conj ((r : ℂ) ^ z) = (r : ℂ) ^ conj z := by
  simpa only [Complex.conj_ofReal] using
    (Complex.cpow_conj (r : ℂ) z (by
      rw [Complex.arg_ofReal_of_nonneg hr.le]; exact Real.pi_ne_zero.symm)).symm

lemma w_mul_conj (t : ℝ) : w t * conj (w t) = 2 := by
  unfold w
  have hc := cpow_conjr (r := 2) (by norm_num) (s t)
  norm_num only [Complex.ofReal_ofNat] at hc
  rw [hc, ← Complex.cpow_add _ _ (by norm_num), s_conj]
  rw [show s t + (1-s t) = 1 by ring, Complex.cpow_one]

lemma w_norm (t : ℝ) : 1 < ‖w t‖ := by
  have h := congrArg norm (w_mul_conj t)
  simp only [norm_mul, Complex.norm_conj, Complex.norm_ofNat] at h
  nlinarith [norm_nonneg (w t)]

lemma u_pos (t : ℝ) : 0 < (u t).re := by
  have h := Complex.re_le_norm ((w t)⁻¹)
  rw [norm_inv] at h
  have h' := (inv_lt_one₀ (lt_trans zero_lt_one (w_norm t))).2 (w_norm t)
  change 0 < 1 - (w t)⁻¹.re
  linarith

lemma v_pos (t : ℝ) : 0 < (v t).re := by
  have h : (Real.pi : ℂ) * s t / 2 =
      (↑(Real.pi/4) : ℂ) + (↑(Real.pi*t/2) : ℂ) * Complex.I := by
    push_cast
    unfold s
    push_cast
    ring
  rw [v, h, Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I]
  rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < Real.pi / 4)
      (by linarith [Real.pi_pos]))
    (Real.cosh_pos _)

lemma X_norm (t : ℝ) : ‖X t‖ = 1 := by
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp' : (Real.pi : ℂ) ^ (s t - 1) *
      (Real.pi : ℂ) ^ (conj (s t) - 1) = (Real.pi : ℂ)⁻¹ := by
    rw [← Complex.cpow_add _ _ hp, s_conj,
      show s t - 1 + (1 - s t - 1) = -1 by ring, Complex.cpow_neg_one]
  have hv : conj (v t) = Complex.cos ((Real.pi : ℂ) * s t / 2) := by
    unfold v
    rw [← Complex.sin_conj, map_div₀, map_mul, Complex.conj_ofReal, map_ofNat, s_conj]
    rw [show (Real.pi : ℂ) * (1 - s t) / 2 =
      (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s t / 2 by ring]
    exact Complex.sin_pi_div_two_sub _
  have hs : Complex.sin ((Real.pi : ℂ) * s t) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    have hh := congrArg Complex.re hk
    simp only [← Complex.ofReal_intCast, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, s_re, zero_mul, mul_zero, sub_zero] at hh
    have hh' : (k : ℝ) = 1/2 := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      linarith
    have hk' : (2 * k : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * k = 1 by linarith)
    omega
  have hG : conj (Complex.Gamma (1-s t)) = Complex.Gamma (s t) := by
    rw [← Complex.Gamma_conj, map_sub, map_one, s_conj]
    congr 1
    ring
  have h : X t * conj (X t) = 1 := by
    unfold X
    simp only [map_mul, cpow_conjr Real.pi_pos, map_sub, map_one, hv, hG]
    calc
      _ = (w t * conj (w t)) *
        ((Real.pi : ℂ) ^ (s t - 1) * (Real.pi : ℂ) ^ (conj (s t) - 1)) *
        (v t * Complex.cos ((Real.pi : ℂ) * s t / 2)) *
        (Complex.Gamma (s t) * Complex.Gamma (1-s t)) := by ring
      _ = 1 := by
        rw [w_mul_conj, hp', Complex.Gamma_mul_Gamma_one_sub]
        have hv' : 2 * (v t * Complex.cos ((Real.pi : ℂ) * s t / 2)) =
            Complex.sin ((Real.pi : ℂ) * s t) := by
          unfold v
          rw [← mul_assoc, ← Complex.sin_two_mul]
          congr 1
          ring
        calc
          _ = (2 * (v t * Complex.cos ((Real.pi : ℂ) * s t / 2))) *
              (Real.pi : ℂ)⁻¹ * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s t)) := by ring
          _ = 1 := by rw [hv']; field_simp
  have H := congrArg norm h
  simp only [norm_mul, Complex.norm_conj, norm_one] at H
  nlinarith [norm_nonneg (X t)]

lemma rational_identity (t : ℝ) :
    ((2 : ℂ) ^ s t - (2 : ℂ) ^ (2*s t-1)) / ((2 : ℂ) ^ s t-1) =
      conj (u t) / u t := by
  have hw : w t ≠ 0 := by
    intro h
    have hh := w_norm t
    rw [h, norm_zero] at hh
    linarith
  have hw1 : w t ≠ 1 := by
    intro h
    have hh := w_norm t
    rw [h, norm_one] at hh
    exact (lt_irrefl _ hh)
  have hc : conj (w t) ≠ 0 := by simpa using hw
  have h : (conj (w t))⁻¹ = w t / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℂ) ≠ 0)).2
    rw [← w_mul_conj t]
    field_simp
  have hp : (2 : ℂ) ^ (2*s t-1) = w t ^ 2 / 2 := by
    rw [Complex.cpow_sub _ _ (by norm_num), Complex.cpow_one,
      show 2 * s t = s t + s t by ring, Complex.cpow_add _ _ (by norm_num), w, pow_two]
  rw [hp]
  change (w t - w t ^ 2 / 2) / (w t - 1) = _
  rw [u, map_sub, map_one, map_inv₀, h]
  have hu : 1 - (w t)⁻¹ ≠ 0 := by
    change u t ≠ 0
    intro hz
    simpa [hz] using u_pos t
  field_simp [hw, sub_ne_zero.mpr hw1, hu]

noncomputable def B : ℝ := Real.log 2 + Real.log Real.pi
noncomputable def F (t : ℝ) : ℝ := ((Real.log 2 * t + Real.log Real.pi * t) +
  (v t).arg + phase t) - (-(u t).arg - (u t).arg)

lemma X_E {t : ℝ} (ht : 0 ≤ t) :
    X t = E ((Real.log 2 * t + Real.log Real.pi * t) + (v t).arg + phase t) := by
  have h₁ := P.cpow (r := 2) (by norm_num) (s t)
  have h₂ := P.cpow Real.pi_pos (s t - 1)
  have h : P (X t) ((Real.log 2 * t + Real.log Real.pi * t) +
      (v t).arg + phase t) := by
    simpa [X, w] using ((h₁.mul h₂).mul (P.arg (v t))).mul (gamma_phase ht)
  simpa [P, X_norm] using h.symm

lemma u_E (t : ℝ) : conj (u t) / u t = E (-(u t).arg - (u t).arg) := by
  have h := (P.arg (u t)).conj.div (P.arg (u t))
  have hu : ‖u t‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro hz
    simpa [hz] using u_pos t
  simpa [P, norm_div, Complex.norm_conj, div_self hu] using h.symm

lemma F_cont (R : ℝ) : ContinuousOn F (Icc 0 R) := by
  have hv : Continuous v := by unfold v s; fun_prop
  have hw : Continuous w := by
    unfold w
    rw [show (fun t => (2 : ℂ) ^ s t) = fun t =>
      Complex.exp (Complex.log 2 * s t) by
        funext t; exact Complex.cpow_def_of_ne_zero (by norm_num) _]
    unfold s
    fun_prop
  have hu : Continuous u := by
    unfold u
    exact continuous_const.sub (hw.inv₀ (fun t => by
      intro hz
      have hh := w_norm t
      rw [hz, norm_zero] at hh
      linarith))
  have harg (f : ℝ → ℂ) (hf : Continuous f) (hp : ∀ t, 0 < (f t).re) :
      Continuous (fun t => (f t).arg) := by
    exact continuous_iff_continuousAt.2 (fun t =>
      (Complex.continuousAt_arg (Or.inl (hp t))).comp hf.continuousAt)
  have hv' := harg v hv v_pos
  have hu' := harg u hu u_pos
  unfold F
  exact (((by fun_prop : ContinuousOn (fun t : ℝ =>
    Real.log 2 * t + Real.log Real.pi * t) (Icc 0 R)).add hv'.continuousOn).add
      (phase_cont R)).sub ((hu'.neg.sub hu').continuousOn)

lemma F_upper : ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → F t ≤ -t + C := by
  obtain ⟨C, hC⟩ := phase_upper B
  refine ⟨C + 3 * Real.pi, fun t ht => ?_⟩
  have hb := hC t ht
  unfold B at hb
  unfold F
  linarith [Complex.arg_le_pi (u t), Complex.arg_le_pi (v t)]

lemma E_pi : E Real.pi = -1 := by
  unfold E
  exact Complex.exp_pi_mul_I

lemma E_period (n : ℕ) : E ((n : ℝ) * (2 * Real.pi)) = 1 := by
  induction n with
  | zero => simp [E]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, E_add, ih, two_mul, E_add, E_pi]
    norm_num

lemma arbitrarily_high (L : ℝ) :
    ∃ t : ℝ, L < t ∧
      X t + ((2 : ℂ)^s t - (2 : ℂ)^(2*s t-1)) / ((2 : ℂ)^s t-1) = 0 := by
  let T := max (L+1) 0
  have hT : 0 ≤ T := le_max_right _ _
  have hTL : L < T := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨n, hn⟩ := exists_nat_gt ((Real.pi - F T) / (2 * Real.pi))
  have hn' := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).1 hn
  let k := Real.pi - (n : ℝ) * (2 * Real.pi)
  have hk : k ≤ F T := by dsimp [k]; linarith
  obtain ⟨C, hC⟩ := F_upper
  let R := max T (C-k)
  have hTR : T ≤ R := le_max_left _ _
  have hR : F R ≤ k := by
    have h := hC R (hT.trans hTR)
    have h' : C-k ≤ R := le_max_right _ _
    linarith
  have hcont : ContinuousOn F (Icc T R) :=
    (F_cont R).mono (Icc_subset_Icc_left hT)
  obtain ⟨t, ht, htk⟩ := intermediate_value_Icc' hTR hcont ⟨hR, hk⟩
  refine ⟨t, hTL.trans_le ht.1, ?_⟩
  have hE : E (F t) = -1 := by
    rw [htk]
    dsimp [k]
    rw [E_sub, E_pi, E_period, div_one]
  rw [rational_identity, X_E (hT.trans ht.1), u_E]
  unfold F at hE
  rw [E_sub, div_eq_iff (show E _ ≠ 0 from Complex.exp_ne_zero _)] at hE
  rw [hE]
  ring

end MO209033

theorem OMA.solution : type_of% @OMA.S_mo_209033.main := by
  classical
  by_contra hf
  have h := (Set.not_infinite.mp hf).image Complex.im
  obtain ⟨L, hL⟩ := h.bddAbove
  obtain ⟨t, ht, hz⟩ := MO209033.arbitrarily_high L
  have hm := hL ⟨MO209033.s t, ⟨MO209033.s_re t, hz⟩, rfl⟩
  exact ht.not_ge (by simpa using hm)
