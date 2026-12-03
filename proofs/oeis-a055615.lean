import OMAStatements.S_oeis_a055615
import Mathlib

namespace OMA.S_oeis_a055615

open Set Filter Topology Asymptotics MeasureTheory Complex

private noncomputable def damped (t : ℝ) : ℂ :=
  ∑' n : ℕ, (a n : ℂ) * (Real.exp (-(n : ℝ) * t) : ℂ)

private lemma coeff_bound (n : ℕ) : ‖(a n : ℂ)‖ ≤ (n : ℝ) := by
  have h : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  simp only [a, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg n) h

private lemma summable_exp_bound {t : ℝ} (ht : 0 < t) :
    Summable fun n : ℕ => (n : ℝ) * Real.exp (-(n : ℝ) * t) := by
  simpa [mul_comm t] using Real.summable_pow_mul_exp_neg_nat_mul 1 ht

private lemma damped_term_bound {d t : ℝ} (hdt : d ≤ t) (n : ℕ) :
    ‖(a n : ℂ) * (Real.exp (-(n : ℝ) * t) : ℂ)‖ ≤
      (n : ℝ) * Real.exp (-(n : ℝ) * d) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
  exact mul_le_mul (coeff_bound n) (Real.exp_le_exp.mpr (by
    simp only [neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left hdt (Nat.cast_nonneg n))) (by positivity)
    (Nat.cast_nonneg n)

private lemma damped_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ => (a n : ℂ) * (Real.exp (-(n : ℝ) * t) : ℂ)) (damped t) :=
  ((summable_exp_bound ht).of_norm_bounded (damped_term_bound le_rfl)).hasSum

private lemma damped_continuous : ContinuousOn damped (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  have hd : ContinuousOn damped (Ici (t / 2)) := by
    apply continuousOn_tsum (fun n => by fun_prop) (summable_exp_bound (half_pos ht'))
    exact fun n x hx => damped_term_bound hx n
  exact ((hd t (by simpa using half_le_self ht'.le)).continuousAt
    (Ici_mem_nhds (half_lt_self ht'))).continuousWithinAt

private lemma damped_decay :
    damped =O[atTop] fun t => Real.exp (-(1 / 2 : ℝ) * t) := by
  refine IsBigO.of_bound (∑' n : ℕ, (n : ℝ) * Real.exp (-(n : ℝ) * 1)) ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  rw [Real.norm_eq_abs, Real.abs_exp, ← tsum_mul_right]
  have ht' : 0 < t := by linarith
  refine (norm_tsum_le_tsum_norm ((summable_exp_bound ht').of_nonneg_of_le
    (fun n => norm_nonneg _) (damped_term_bound le_rfl))).trans
      ((damped_hasSum ht').summable.norm.tsum_le_tsum (fun n => ?_)
        ((summable_exp_bound zero_lt_one).mul_right _))
  rcases eq_or_ne n 0 with rfl | hn
  · simp [a]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp, mul_assoc, ← Real.exp_add]
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  exact mul_le_mul (coeff_bound n) (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
    (Nat.cast_nonneg n)

private lemma damped_bounded {L : ℝ}
    (h : Tendsto (fun b : ℝ => ∑' n : ℕ, (a n : ℝ) * b ^ n) (𝓝[<] 1) (𝓝 L)) :
    damped =O[𝓝[>] 0] fun _ => (1 : ℝ) := by
  have he : Tendsto (fun t : ℝ => Real.exp (-t)) (𝓝[>] 0) (𝓝[<] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : ContinuousAt (fun t : ℝ => Real.exp (-t)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (show 0 < t from ht))
  have hlim := (continuous_ofReal.tendsto L).comp (h.comp he)
  refine isBigO_const_of_tendsto (y := (L : ℂ))
    (hlim.congr' (Eventually.of_forall fun t => ?_)) (one_ne_zero : (1 : ℝ) ≠ 0)
  change ((∑' n : ℕ, (a n : ℝ) * Real.exp (-t) ^ n : ℝ) : ℂ) = damped t
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [← Real.exp_nat_mul]
  push_cast
  congr 2
  ring

-- The Mellin transform of the exponentially damped series is Γ(s)/ζ(s−1).
private lemma mellin_identity {s : ℂ} (hs : 2 < s.re) :
    riemannZeta (s - 1) * mellin damped s = Complex.Gamma s := by
  have hs' : 1 < (s - 1).re := by simp; linarith
  have hsum : Summable (fun n : ℕ => ‖(a n : ℂ)‖ / (n : ℝ) ^ s.re) := by
    have hp : Summable fun n : ℕ => 1 / (n : ℝ) ^ (s.re - 1) :=
      Real.summable_one_div_nat_rpow.mpr (by linarith)
    refine hp.of_nonneg_of_le (fun n => by positivity) fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [a, Real.rpow_nonneg]
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [Real.rpow_sub hn', Real.rpow_one, one_div_div]
    exact div_le_div_of_nonneg_right (coeff_bound n) (by positivity)
  have hm := hasSum_mellin (a := fun n => (a n : ℂ)) (p := fun n => (n : ℝ))
    (fun n => by rcases eq_or_ne n 0 with rfl | hn
                 · simp [a]
                 · exact Or.inr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
    (show 0 < s.re by linarith) (fun t ht => damped_hasSum ht) hsum
  have hL : mellin damped s =
      Complex.Gamma s * LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) (s - 1) := by
    rw [← hm.tsum_eq, LSeries, ← tsum_mul_left]
    apply tsum_congr
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [a]
    rw [LSeries.term_of_ne_zero hn]
    push_cast [a]
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [Complex.cpow_sub _ _ hn', Complex.cpow_one]
    field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hn'), hn']
  rw [hL, mul_left_comm]
  have hζ := LSeries_one_mul_Lseries_moebius hs'
  rw [LSeries_one_eq_riemannZeta hs'] at hζ
  rw [hζ, mul_one]

private noncomputable def xi (s : ℂ) : ℂ :=
  s * (s - 1) * completedRiemannZeta₀ s + 1

private lemma xi_differentiable : Differentiable ℂ xi := by
  unfold xi
  have := differentiable_completedZeta₀
  fun_prop

-- adapted from `vhe` in Erdos462.erdos_462.R1.H2.lean
private lemma xi_eq_completed {s : ℂ} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    xi s = s * (s - 1) * completedRiemannZeta s := by
  have h₁' : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr h₁.symm
  rw [xi, completedRiemannZeta_eq]
  field_simp [sub_ne_zero.mpr h₁]
  ring

-- adapted from `vef` in Erdos462.erdos_462.R1.H2.lean
section
open Real HurwitzZeta

open Real
private def HasOrderOneBound (F : ℂ → ℂ) : Prop :=
  ∃ K a b : ℝ, 0 ≤ a ∧ 3 ≤ b ∧ ∀ s, ‖F s‖ ≤ K * Real.exp (a * ((‖s‖ + b) * Real.log (‖s‖ + b)))
private lemma one_le_log_of_three_le {u : ℝ} (hu : 3 ≤ u) : 1 ≤ Real.log u := by
  have h3 : Real.exp 1 < 3 := lt_of_lt_of_le exp_one_lt_d9 (by norm_num)
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith
private lemma mul_log_mono {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) : u * Real.log u ≤ v * Real.log v :=
  mul_le_mul huv (Real.log_le_log (by linarith) huv) (Real.log_nonneg hu) (by linarith)
private lemma scaled_mul_log_mono {a a' b b' y y' : ℝ} (ha : 0 ≤ a) (haa : a ≤ a') (hb : 3 ≤ b) (hy : 0 ≤ y)
    (hle : y + b ≤ y' + b') :
    a * ((y + b) * Real.log (y + b)) ≤ a' * ((y' + b') * Real.log (y' + b')) := by
  have h1 : 1 ≤ Real.log (y + b) := one_le_log_of_three_le (by linarith)
  have h2 : (y + b) * Real.log (y + b) ≤ (y' + b') * Real.log (y' + b') :=
    mul_log_mono (by linarith) hle
  have h3 : 0 ≤ (y' + b') * Real.log (y' + b') := by nlinarith
  exact mul_le_mul haa h2 (by nlinarith) (ha.trans haa)
private lemma HasOrderOneBound.bound_const_nonneg {F : ℂ → ℂ} {K a b : ℝ}
    (h : ∀ s, ‖F s‖ ≤ K * Real.exp (a * ((‖s‖ + b) * Real.log (‖s‖ + b)))) : 0 ≤ K :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0)) (Real.exp_pos _)
private lemma HasOrderOneBound.mono {F : ℂ → ℂ} {K a b : ℝ} (ha : 0 ≤ a) (hb : 3 ≤ b)
    (h : ∀ s, ‖F s‖ ≤ K * Real.exp (a * ((‖s‖ + b) * Real.log (‖s‖ + b)))) {a' b' : ℝ} (haa : a ≤ a')
    (hbb : b ≤ b') : ∀ s, ‖F s‖ ≤ K * Real.exp (a' * ((‖s‖ + b') * Real.log (‖s‖ + b'))) := by
  intro s
  refine (h s).trans (mul_le_mul_of_nonneg_left ?_ (HasOrderOneBound.bound_const_nonneg h))
  exact Real.exp_le_exp.2 (scaled_mul_log_mono ha haa hb (norm_nonneg _) (by linarith))
private lemma HasOrderOneBound.congr {F G : ℂ → ℂ} (hF : HasOrderOneBound F) (h : ∀ s, F s = G s) : HasOrderOneBound G := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  exact ⟨K, a, b, ha, hb, fun s => h s ▸ hK s⟩
private lemma HasOrderOneBound.const (c : ℂ) : HasOrderOneBound (fun _ => c) :=
  ⟨‖c‖, 0, 3, le_rfl, le_rfl, fun s => by simp⟩
private lemma HasOrderOneBound.add {F G : ℂ → ℂ} (hF : HasOrderOneBound F) (hG : HasOrderOneBound G) :
    HasOrderOneBound (fun s => F s + G s) := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  obtain ⟨K', a', b', ha', hb', hK'⟩ := hG
  refine ⟨K + K', max a a', max b b', le_max_of_le_left ha, le_max_of_le_left hb, fun s => ?_⟩
  have h1 := HasOrderOneBound.mono ha hb hK (le_max_left a a') (le_max_left b b') s
  have h2 := HasOrderOneBound.mono ha' hb' hK' (le_max_right a a') (le_max_right b b') s
  calc ‖F s + G s‖ ≤ ‖F s‖ + ‖G s‖ := norm_add_le _ _
    _ ≤ _ := by rw [add_mul]; exact add_le_add h1 h2
private lemma HasOrderOneBound.mul {F G : ℂ → ℂ} (hF : HasOrderOneBound F) (hG : HasOrderOneBound G) :
    HasOrderOneBound (fun s => F s * G s) := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  obtain ⟨K', a', b', ha', hb', hK'⟩ := hG
  refine ⟨K * K', a + a', max b b', add_nonneg ha ha', le_max_of_le_left hb, fun s => ?_⟩
  have h1 := HasOrderOneBound.mono ha hb hK le_rfl (le_max_left b b') s
  have h2 := HasOrderOneBound.mono ha' hb' hK' le_rfl (le_max_right b b') s
  rw [norm_mul]
  calc ‖F s‖ * ‖G s‖ ≤ _ := mul_le_mul h1 h2 (norm_nonneg _)
        (mul_nonneg (HasOrderOneBound.bound_const_nonneg hK) (Real.exp_pos _).le)
    _ = _ := by rw [add_mul a a', Real.exp_add]; ring
private lemma HasOrderOneBound.comp {F : ℂ → ℂ} (hF : HasOrderOneBound F) {g : ℂ → ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hg : ∀ s, ‖g s‖ ≤ ‖s‖ + d) : HasOrderOneBound (fun s => F (g s)) := by
  obtain ⟨K, a, b, ha, hb, hK⟩ := hF
  refine ⟨K, a, b + d, ha, by linarith, fun s => (hK (g s)).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (HasOrderOneBound.bound_const_nonneg hK)
  exact scaled_mul_log_mono ha le_rfl hb (norm_nonneg _) (by linarith [hg s])
open Real Set MeasureTheory
open scoped Nat
private lemma exp_neg_le_factorial {y : ℝ} (hy : 0 < y) (m : ℕ) : Real.exp (-y) ≤ m ! * y⁻¹ ^ m := by
  have h := pow_div_factorial_le_exp (x := y) (hx := hy.le) (n := m)
  have hpos : 0 < y ^ m / m ! := by positivity
  rw [Real.exp_neg]
  calc (Real.exp y)⁻¹ ≤ (y ^ m / m !)⁻¹ := inv_anti₀ hpos h
    _ = m ! * y⁻¹ ^ m := by rw [inv_div, inv_pow, div_eq_mul_inv]
private noncomputable def integrableMajorant : ℝ → ℝ :=
  (Ioc 0 1).indicator (fun _ => (1 : ℝ)) + (Ioi 1).indicator (fun t => t ^ (-2 : ℝ))
private lemma integrable_integrableMajorant : IntegrableOn integrableMajorant (Ioi 0) := by
  have h1 : Integrable ((Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ))) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  have h2 : Integrable ((Ioi (1 : ℝ)).indicator (fun t : ℝ => t ^ (-2 : ℝ))) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).integrable_indicator measurableSet_Ioi
  exact (h1.add h2).integrableOn
private lemma norm_mellin_integrand_le (P : WeakFEPair ℂ) {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-p * t))
    (hg : ∀ t : ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-p * t))
    (s : ℂ) (m : ℕ) (hm : ‖s‖ + P.k + 1 ≤ m) (t : ℝ) (ht : 0 < t) :
    ‖(t : ℂ) ^ (s - 1) • P.f_modif t‖ ≤ (C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m) * integrableMajorant t := by
  have hsre : |s.re| ≤ ‖s‖ := Complex.abs_re_le_norm s
  have hk := P.hk
  have hA : 0 ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m := by positivity
  rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
  rcases lt_trichotomy t 1 with h1 | rfl | h1
  ·
    have hdom : integrableMajorant t = 1 := by
      simp [integrableMajorant, indicator, ht, h1.le, not_lt.2 h1.le]
    rw [hdom, mul_one]
    have hfm : P.f_modif t = (P.ε * ((1 / t) ^ P.k : ℝ)) • (P.g (1 / t) - P.g₀) := by
      have hfe := P.h_feq (1 / t) (by simpa using ht)
      rw [one_div_one_div] at hfe
      simp only [WeakFEPair.f_modif, Pi.add_apply, indicator, mem_Ioi, mem_Ioo, ht, h1,
        and_self, ite_true, not_lt.2 h1.le, ite_false, zero_add, hfe, smul_sub]
      congr 2
      rw [one_div, inv_rpow ht.le, rpow_neg ht.le]
    have h1t : 1 < 1 / t := by rw [lt_one_div one_pos ht, div_one]; exact h1
    rw [hfm, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hgb := hg (1 / t) h1t
    have he := exp_neg_le_factorial (show 0 < p * (1 / t) by positivity) m
    rw [neg_mul] at hgb
    have hcalc : t ^ (s.re - 1) * (1 / t) ^ P.k * ((1 / t) ⁻¹ ^ m) ≤ 1 := by
      rw [one_div, inv_inv, inv_rpow ht.le, ← rpow_neg ht.le, ← rpow_natCast,
        ← rpow_add ht, ← rpow_add ht]
      apply rpow_le_one ht.le h1.le
      have := neg_abs_le s.re
      linarith
    calc t ^ (s.re - 1) * (‖P.ε‖ * (1 / t) ^ P.k * ‖P.g (1 / t) - P.g₀‖)
        ≤ t ^ (s.re - 1) * (‖P.ε‖ * (1 / t) ^ P.k * (C * (m ! * (p * (1 / t))⁻¹ ^ m))) := by
          gcongr
          exact hgb.trans (mul_le_mul_of_nonneg_left he hC)
      _ = C * ‖P.ε‖ * m ! * p⁻¹ ^ m * (t ^ (s.re - 1) * (1 / t) ^ P.k * ((1 / t) ⁻¹ ^ m)) := by
          rw [mul_inv, mul_pow]; ring
      _ ≤ C * ‖P.ε‖ * m ! * p⁻¹ ^ m * 1 := by gcongr
      _ ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m := by
          rw [mul_one]; gcongr; exact le_max_right _ _
  · have h0 : P.f_modif 1 = 0 := by simp [WeakFEPair.f_modif]
    rw [h0, norm_zero, mul_zero]
    exact mul_nonneg hA (by simp [integrableMajorant])
  ·
    have hdom : integrableMajorant t = t ^ (-2 : ℝ) := by
      simp [integrableMajorant, indicator, h1, not_le.2 h1]
    rw [hdom]
    have hfm : P.f_modif t = P.f t - P.f₀ := by
      simp [WeakFEPair.f_modif, indicator, h1, not_lt.2 h1.le]
    rw [hfm]
    have he := exp_neg_le_factorial (show 0 < p * t by positivity) m
    have hfb := hf t h1
    rw [neg_mul] at hfb
    have ht0 : 0 < t := ht
    have hcalc : t ^ (s.re - 1) * t⁻¹ ^ m ≤ t ^ (-2 : ℝ) := by
      rw [inv_pow, ← rpow_natCast, ← rpow_neg ht.le, ← rpow_add ht]
      apply rpow_le_rpow_of_exponent_le h1.le
      have := le_abs_self s.re
      linarith
    calc t ^ (s.re - 1) * ‖P.f t - P.f₀‖
        ≤ t ^ (s.re - 1) * (C * (m ! * (p * t)⁻¹ ^ m)) := by
          gcongr
          exact hfb.trans (mul_le_mul_of_nonneg_left he hC)
      _ = C * 1 * m ! * p⁻¹ ^ m * (t ^ (s.re - 1) * t⁻¹ ^ m) := by
          rw [mul_inv, mul_pow]; ring
      _ ≤ C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m * t ^ (-2 : ℝ) := by
          gcongr
          exact le_max_left _ _
private lemma norm_mellin_le (P : WeakFEPair ℂ) {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-p * t))
    (hg : ∀ t : ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-p * t))
    (s : ℂ) (m : ℕ) (hm : ‖s‖ + P.k + 1 ≤ m) :
    ‖P.Λ₀ s‖ ≤ (C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m) * ∫ t in Ioi 0, integrableMajorant t := by
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (integrable_integrableMajorant.const_mul _) ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioi
    (fun t ht => norm_mellin_integrand_le P hp hC hf hg s m hm t ht)
private theorem weakFEPair_growth (P : WeakFEPair ℂ) {p C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, 1 < t → ‖P.f t - P.f₀‖ ≤ C * Real.exp (-p * t))
    (hg : ∀ t : ℝ, 1 < t → ‖P.g t - P.g₀‖ ≤ C * Real.exp (-p * t)) : HasOrderOneBound P.Λ₀ := by
  set I0 := ∫ t in Ioi 0, integrableMajorant t
  set Q := max 1 p⁻¹
  have hQ : 1 ≤ Q := le_max_left _ _
  have hk := P.hk
  set b := P.k + 5
  refine ⟨C * max 1 ‖P.ε‖ * I0, 1 + Real.log Q, b, by linarith [Real.log_nonneg hQ], by linarith,
    fun s => ?_⟩
  set m := ⌈‖s‖ + P.k + 1⌉₊
  have hm : ‖s‖ + P.k + 1 ≤ m := Nat.le_ceil _
  have hm' : (m : ℝ) ≤ ‖s‖ + b := by
    have := Nat.ceil_lt_add_one (show 0 ≤ ‖s‖ + P.k + 1 by positivity)
    linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith [norm_nonneg s]
  have hI0 : 0 ≤ I0 := setIntegral_nonneg measurableSet_Ioi (fun t _ => by
    simp only [integrableMajorant, Pi.add_apply]
    exact add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
      (indicator_nonneg (fun t ht => rpow_nonneg (le_of_lt (lt_trans zero_lt_one ht)) _) _))
  refine (norm_mellin_le P hp hC hf hg s m hm).trans ?_
  have hfac : (m ! : ℝ) * p⁻¹ ^ m ≤ Real.exp ((1 + Real.log Q) * ((‖s‖ + b) * Real.log (‖s‖ + b))) := by
    have h1 : (m ! : ℝ) * p⁻¹ ^ m ≤ ((m : ℝ) * Q) ^ m := by
      rw [mul_pow]
      gcongr
      · exact_mod_cast Nat.factorial_le_pow m
      · exact le_max_right _ _
    have h2 : ((m : ℝ) * Q) ^ m = Real.exp (m * Real.log (m * Q)) := by
      rw [← Real.log_pow, Real.exp_log (by positivity)]
    have hL : 1 ≤ Real.log (‖s‖ + b) := one_le_log_of_three_le (by linarith [norm_nonneg s])
    have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ
    have h3 : (m : ℝ) * Real.log (m * Q) ≤ (1 + Real.log Q) * ((‖s‖ + b) * Real.log (‖s‖ + b)) := by
      rw [Real.log_mul (by positivity) (by positivity)]
      have e1 : (m : ℝ) * Real.log m ≤ (‖s‖ + b) * Real.log (‖s‖ + b) := mul_log_mono hm1 hm'
      have e2 : (m : ℝ) * Real.log Q ≤ (‖s‖ + b) * Real.log (‖s‖ + b) * Real.log Q := by
        have : (m : ℝ) ≤ (‖s‖ + b) * Real.log (‖s‖ + b) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hlogQ
      nlinarith
    rw [h2] at h1
    exact h1.trans (Real.exp_le_exp.2 h3)
  have hE : 0 ≤ C * max 1 ‖P.ε‖ := by positivity
  calc C * max 1 ‖P.ε‖ * m ! * p⁻¹ ^ m * I0 = C * max 1 ‖P.ε‖ * I0 * (m ! * p⁻¹ ^ m) := by ring
    _ ≤ _ := by gcongr
open Real Set Filter Asymptotics HurwitzZeta
private lemma exp_bound_on_Ioi_one {F : ℝ → ℝ} (hc : ContinuousOn F (Ioi 0)) {p : ℝ} (hp : 0 ≤ p)
    (h : F =O[atTop] fun x => Real.exp (-p * x)) :
    ∃ C, 0 ≤ C ∧ ∀ t, 1 < t → |F t| ≤ C * Real.exp (-p * t) := by
  obtain ⟨c, hc'⟩ := h.bound
  obtain ⟨T, hT⟩ := eventually_atTop.1 hc'
  set T' := max T 1
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := T')).exists_bound_of_continuousOn
    (hc.mono (fun x hx => lt_of_lt_of_le zero_lt_one hx.1))
  refine ⟨max (max c 0) (max M 0 * Real.exp (p * T')), by positivity, fun t ht => ?_⟩
  rcases le_total T' t with h1 | h1
  · have := hT t ((le_max_left _ _).trans h1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact (le_max_left _ _).trans (le_max_left _ _)
  · have h2 := hM t ⟨ht.le, h1⟩
    rw [Real.norm_eq_abs] at h2
    calc |F t| ≤ max M 0 := h2.trans (le_max_left _ _)
      _ ≤ max M 0 * (Real.exp (p * T') * Real.exp (-p * t)) := by
          refine le_mul_of_one_le_right (le_max_right _ _) ?_
          rw [← Real.exp_add, Real.one_le_exp_iff]
          nlinarith
      _ = (max M 0 * Real.exp (p * T')) * Real.exp (-p * t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
private lemma common_exp_bound {f g : ℝ → ℝ} {p₁ p₂ C₁ C₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂)
    (hf : ∀ t, 1 < t → f t ≤ C₁ * Real.exp (-p₁ * t)) (hg : ∀ t, 1 < t → g t ≤ C₂ * Real.exp (-p₂ * t)) :
    ∃ p C, 0 < p ∧ 0 ≤ C ∧ (∀ t, 1 < t → f t ≤ C * Real.exp (-p * t)) ∧
      (∀ t, 1 < t → g t ≤ C * Real.exp (-p * t)) := by
  refine ⟨min p₁ p₂, max C₁ C₂, lt_min hp₁ hp₂, le_max_of_le_left hC₁, fun t ht => ?_,
    fun t ht => ?_⟩
  · refine (hf t ht).trans (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (le_max_of_le_left hC₁))
    nlinarith [min_le_left p₁ p₂]
  · refine (hg t ht).trans (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (le_max_of_le_left hC₁))
    nlinarith [min_le_right p₁ p₂]
private lemma hurwitzEven_growth (a : UnitAddCircle) : HasOrderOneBound (hurwitzEvenFEPair a).Λ₀ := by
  obtain ⟨p₁, hp₁, h₁⟩ := isBigO_atTop_evenKernel_sub a
  obtain ⟨p₂, hp₂, h₂⟩ := isBigO_atTop_cosKernel_sub a
  obtain ⟨C₁, hC₁, hb₁⟩ := exp_bound_on_Ioi_one
    ((continuousOn_evenKernel a).sub continuousOn_const) hp₁.le h₁
  obtain ⟨C₂, hC₂, hb₂⟩ := exp_bound_on_Ioi_one
    ((continuousOn_cosKernel a).sub continuousOn_const) hp₂.le h₂
  obtain ⟨p, C, hp, hC, hf, hg⟩ := common_exp_bound hp₁ hp₂ hC₁ hC₂ hb₁ hb₂
  refine weakFEPair_growth _ hp hC (fun t ht => ?_) (fun t ht => ?_)
  · have : (hurwitzEvenFEPair a).f t - (hurwitzEvenFEPair a).f₀ =
        ((evenKernel a t - if a = 0 then 1 else 0 : ℝ) : ℂ) := by
      simp only [hurwitzEvenFEPair, Function.comp_apply]
      split_ifs <;> simp
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hf t ht
  · have : (hurwitzEvenFEPair a).g t - (hurwitzEvenFEPair a).g₀ =
        ((cosKernel a t - 1 : ℝ) : ℂ) := by
      simp [hurwitzEvenFEPair]
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact hg t ht
private lemma completedHurwitz_growth (a : UnitAddCircle) :
    HasOrderOneBound (completedHurwitzZetaEven₀ a) := by
  refine (((hurwitzEven_growth a).comp (g := fun s => s / 2) le_rfl (fun s => ?_)).mul
    (HasOrderOneBound.const (1 / 2))).congr (fun s => ?_)
  · rw [norm_div, Complex.norm_two, add_zero]
    linarith [norm_nonneg s]
  · simp only [completedHurwitzZetaEven₀]; ring

private lemma xi_growth : HasOrderOneBound xi := by
  have hid : HasOrderOneBound (fun s : ℂ => s) := by
    refine ⟨1, 1, 3, zero_le_one, le_rfl, fun s => ?_⟩
    have h3 : 1 ≤ Real.log (‖s‖ + 3) := one_le_log_of_three_le (by linarith [norm_nonneg s])
    have := Real.add_one_le_exp ‖s‖
    have : ‖s‖ ≤ (‖s‖ + 3) * Real.log (‖s‖ + 3) := by nlinarith [norm_nonneg s]
    have : Real.exp ‖s‖ ≤ Real.exp (1 * ((‖s‖ + 3) * Real.log (‖s‖ + 3))) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  refine (((hid.mul (hid.add (HasOrderOneBound.const (-1)))).mul
      (completedHurwitz_growth 0)).add (HasOrderOneBound.const 1)).congr fun s => by
        simp only [xi, completedRiemannZeta₀]; ring

end

-- adapted from `vdi` in Erdos462.erdos_462.R1.H2.lean
private lemma entire_logarithm {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (h_nonzero : ∀ z, H z ≠ 0) :
    ∃ k : ℂ → ℂ, Differentiable ℂ k ∧ ∀ z, H z = Complex.exp (k z) := by
  let L : ℂ → ℂ := fun z => deriv H z / H z
  have hderivH : Differentiable ℂ (deriv H) :=
    fun z => ((hH.analyticAt z).deriv).differentiableAt
  have hL : Differentiable ℂ L := hderivH.div hH h_nonzero
  let h : ℂ → ℂ := fun z => Complex.wedgeIntegral 0 z L
  have hh : ∀ z, HasDerivAt h (L z) z := by
    intro z
    let r : ℝ := ‖z‖ + 1
    have hz : z ∈ Metric.ball (0 : ℂ) r := by simp [r, Metric.mem_ball, dist_zero_right]
    exact hL.differentiableOn.isConservativeOn.hasDerivAt_wedgeIntegral
      (f_cont := hL.continuous.continuousOn) (hz := hz)
  let k : ℂ → ℂ := fun z => h z + Complex.log (H 0)
  have hk : ∀ z, HasDerivAt k (L z) z := fun z => (hh z).add_const _
  let F : ℂ → ℂ := fun z => Complex.exp (k z) / H z
  have hF (z : ℂ) : HasDerivAt F 0 z := by
    have hd := (hk z).cexp.div (hH z).hasDerivAt (h_nonzero z)
    have hnum : Complex.exp (k z) * L z * H z - Complex.exp (k z) * deriv H z = 0 := by
      dsimp [L]
      field_simp [h_nonzero z]
      ring
    change HasDerivAt F _ z at hd
    simpa only [hnum, zero_div] using hd
  have hF0 : F 0 = 1 := by
    have hh0 : h 0 = 0 := by simp [h, Complex.wedgeIntegral]
    simp [F, k, hh0, Complex.exp_log (h_nonzero 0), h_nonzero 0]
  refine ⟨k, fun z => (hk z).differentiableAt, fun z => ?_⟩
  have heq := is_const_of_deriv_eq_zero
    (fun z => (hF z).differentiableAt) (fun z => (hF z).deriv) z 0
  rw [hF0] at heq
  change Complex.exp (k z) / H z = 1 at heq
  simpa only [one_mul] using ((div_eq_iff (h_nonzero z)).mp heq).symm

-- The logarithm of a zero-free entire function of this growth has constant derivative.
private lemma logarithm_deriv_const {H k : ℂ → ℂ} (hk : Differentiable ℂ k)
    (hexp : ∀ z, H z = Complex.exp (k z)) (hgrowth : HasOrderOneBound H) :
    ∀ z w, deriv k z = deriv k w := by
  obtain ⟨K, A, b, hA, hb, hbound⟩ := hgrowth
  have hK : 0 < K := by
    refine pos_of_mul_pos_left (lt_of_lt_of_le ?_ (hbound 0)) (Real.exp_nonneg _)
    rw [hexp, Complex.norm_exp]
    exact Real.exp_pos _
  have hre (z : ℂ) : (k z).re ≤ Real.log K + A * ((‖z‖ + b) * Real.log (‖z‖ + b)) := by
    have hz := hbound z
    rw [hexp, Complex.norm_exp, ← Real.exp_log hK, ← Real.exp_add, Real.exp_le_exp] at hz
    exact hz
  have hkd : Differentiable ℂ (deriv k) :=
    fun z => ((hk.analyticAt z).deriv).differentiableAt
  apply is_const_of_deriv_eq_zero hkd
  intro z
  let B : ℝ := ‖z‖ + b
  let D : ℝ := |Real.log K| + ‖k z‖ + 1
  let M : ℝ → ℝ := fun R => D + A * ((R + B) * Real.log (R + B))
  have hB : 3 ≤ B := by dsimp [B]; linarith [norm_nonneg z]
  let f : ℂ → ℂ := fun w => k (w + z) - k z
  have hf : Differentiable ℂ f := (hk.comp (differentiable_id.add_const z)).sub_const _
  have hf0 : f 0 = 0 := by simp [f]
  have hestimate (R : ℝ) (hR : 0 < R) :
      ‖deriv (deriv k) z‖ ≤ 16 * M R / R ^ 2 := by
    have hMR : 0 < M R := by
      have hRB : 1 ≤ R + B := by linarith
      dsimp [M, D]
      have := mul_nonneg hA (mul_nonneg (by linarith : 0 ≤ R + B) (Real.log_nonneg hRB))
      linarith [abs_nonneg (Real.log K), norm_nonneg (k z)]
    have hmap : MapsTo f (Metric.ball 0 R) {w : ℂ | w.re ≤ M R} := by
      intro w hw
      have hw' : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
      have hwb : ‖w + z‖ + b ≤ R + B := by
        dsimp [B]
        linarith [norm_add_le w z]
      have hmono := mul_le_mul_of_nonneg_left
        (mul_log_mono (show 1 ≤ ‖w + z‖ + b by linarith [norm_nonneg (w + z)]) hwb) hA
      change (f w).re ≤ M R
      dsimp [f, M, D]
      have hnorm := (neg_le_abs (k z).re).trans (Complex.abs_re_le_norm (k z))
      linarith [hre (w + z), le_abs_self (Real.log K)]
    have hbnd : ∀ w ∈ Metric.sphere (0 : ℂ) (R / 2), ‖f w‖ ≤ 2 * M R := by
      intro w hw
      have he : ‖w‖ = R / 2 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
      have hball : w ∈ Metric.ball (0 : ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right, he]
        linarith
      have hbc := Complex.borelCaratheodory_zero hMR hf.differentiableOn hmap hR hball hf0
      rw [he, show R - R / 2 = R / 2 by ring, mul_div_cancel_right₀ _ (half_pos hR).ne'] at hbc
      exact hbc
    have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2
      (half_pos hR) hf.diffContOnCl hbnd
    have hd₁ : deriv f = fun w => deriv k (w + z) := by
      funext w
      exact (((hk (w + z)).hasDerivAt.comp w ((hasDerivAt_id w).add_const z)).sub_const _).deriv.trans
        (mul_one _)
    have hd₂ : iteratedDeriv 2 f 0 = deriv (deriv k) z := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd₁]
      simpa [Function.comp_def] using ((hkd (0 + z)).hasDerivAt.comp (0 : ℂ) ((hasDerivAt_id 0).add_const z)).deriv
    rw [hd₂] at hC
    convert hC using 1
    norm_num [Nat.factorial]
    ring
  have hratio : Tendsto (fun R : ℝ => (R + B) / R) atTop (𝓝 1) := by
    have hinv : Tendsto (fun R : ℝ => B * R⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul B
    have hsum : Tendsto (fun R : ℝ => 1 + B * R⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hinv
    refine hsum.congr' ?_
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with R hR
    field_simp
  have hlog : Tendsto (fun R : ℝ => Real.log (R + B) / (R + B)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_atTop_add_const_right atTop B tendsto_id)
  have hD : Tendsto (fun R : ℝ => D / R ^ 2) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using (tendsto_inv_atTop_zero.pow 2).const_mul D
  have hterm : Tendsto (fun R : ℝ => ((R + B) * Real.log (R + B)) / R ^ 2) atTop (𝓝 0) := by
    refine (show Tendsto (fun R : ℝ => ((R + B) / R) ^ 2 *
      (Real.log (R + B) / (R + B))) atTop (𝓝 0) by simpa using (hratio.pow 2).mul hlog).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hRB : 0 < R + B := by linarith
    field_simp [hR.ne', hRB.ne']
  have hlim : Tendsto (fun R : ℝ => 16 * M R / R ^ 2) atTop (𝓝 0) := by
    simpa [M, add_div, mul_div_assoc] using (hD.add (hterm.const_mul A)).const_mul 16
  have hle : ‖deriv (deriv k) z‖ ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact hestimate R hR
  exact norm_le_zero_iff.mp hle

-- adapted from `vil` in Erdos462.erdos_462.R1.H2.lean
private lemma xi_symm (s : ℂ) : xi (1 - s) = xi s := by
  simp only [xi, completedRiemannZeta₀_one_sub]
  ring

private lemma xi_two : xi 2 = (Real.pi : ℂ) / 3 := by
  have hΓ : Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
    rw [Gammaℝ_def, show -(2 : ℂ) / 2 = -1 by norm_num,
      show (2 : ℂ) / 2 = 1 by norm_num, Complex.cpow_neg_one, Complex.Gamma_one, mul_one]
  have hζ := riemannZeta_def_of_ne_zero (show (2 : ℂ) ≠ 0 by norm_num)
  rw [riemannZeta_two, hΓ] at hζ
  rw [xi_eq_completed (by norm_num : (2 : ℂ) ≠ 0) (by norm_num),
    ← (eq_div_iff (by simp [Real.pi_ne_zero])).mp hζ]
  field_simp [Real.pi_ne_zero]
  ring

private lemma xi_has_zero : ∃ ρ : ℂ, 0 < ρ.re ∧ ρ.re < 1 ∧ xi ρ = 0 := by
  have hz : ∃ ρ : ℂ, xi ρ = 0 := by
    by_contra! h
    obtain ⟨k, hk, hexp⟩ := entire_logarithm xi_differentiable h
    have hkconst := logarithm_deriv_const hk hexp xi_growth
    let c : ℂ := 1 / 2
    have hfix : 1 - c = c := by dsimp [c]; ring
    have hd : HasDerivAt xi (-(deriv xi c)) c := by
      have hcomp := ((xi_differentiable (1 - c)).hasDerivAt.comp c
        ((hasDerivAt_id c).const_sub 1))
      simpa [Function.comp_def, xi_symm, hfix] using hcomp
    have hzero : deriv xi c = 0 := by
      have he := hd.deriv
      linear_combination he / 2
    have he : HasDerivAt xi (Complex.exp (k c) * deriv k c) c := by
      rw [funext hexp]
      exact (hk c).hasDerivAt.cexp
    rw [he.deriv] at hzero
    have hk0 : deriv k c = 0 := (mul_eq_zero.mp hzero).resolve_left (Complex.exp_ne_zero _)
    have hk_eq : ∀ z, k z = k 0 :=
      fun z => is_const_of_deriv_eq_zero hk (fun w => (hkconst w c).trans hk0) z 0
    have heq : xi 2 = xi 0 := by rw [hexp 2, hexp 0, hk_eq]
    rw [xi_two, show xi 0 = 1 by simp [xi]] at heq
    have hp := congrArg Complex.re heq
    simp at hp
    linarith [Real.pi_gt_three]
  obtain ⟨ρ, hρ⟩ := hz
  -- adapted from `vbq` in Erdos462.erdos_462.R1.H2.lean
  have right_nonzero (s : ℂ) (hs : 1 ≤ s.re) : xi s ≠ 0 := by
    have h₀ : s ≠ 0 := by rintro rfl; norm_num at hs
    rcases eq_or_ne s 1 with rfl | h₁
    · simp [xi]
    · rw [xi_eq_completed h₀ h₁]
      refine mul_ne_zero (mul_ne_zero h₀ (sub_ne_zero.mpr h₁)) ?_
      intro he
      apply riemannZeta_ne_zero_of_one_le_re hs
      rw [riemannZeta_def_of_ne_zero h₀, he, zero_div]
  refine ⟨ρ, ?_, ?_, hρ⟩
  · by_contra! hneg
    apply right_nonzero (1 - ρ) (by simp; linarith)
    rwa [xi_symm]
  · exact lt_of_not_ge fun hge => right_nonzero ρ hge hρ

-- A finite limit would make the Mellin transform holomorphic throughout the right half-plane.
private lemma no_damped_limit {L : ℝ}
    (h : Tendsto (fun b : ℝ => ∑' n : ℕ, (a n : ℝ) * b ^ n) (𝓝[<] 1) (𝓝 L)) :
    False := by
  let U : Set ℂ := {s | 0 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have hd {s : ℂ} (hs : s ∈ U) : DifferentiableAt ℂ (mellin damped) s := by
    apply mellin_differentiableAt_of_isBigO_rpow_exp (a := 1 / 2) (b := 0)
      (by norm_num) (damped_continuous.locallyIntegrableOn measurableSet_Ioi) damped_decay
    · simpa using damped_bounded h
    · exact hs
  let f : ℂ → ℂ := fun s => (Gammaℝ (s - 1))⁻¹ * xi (s - 1) * mellin damped s
  let g : ℂ → ℂ := fun s => (s - 1) * (s - 1 - 1) * Complex.Gamma s
  have hf : AnalyticOnNhd ℂ f U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro s hs
    apply DifferentiableAt.differentiableWithinAt
    exact (((differentiable_Gammaℝ_inv.comp (differentiable_id.sub_const 1)).differentiableAt).mul
      ((xi_differentiable.comp (differentiable_id.sub_const 1)).differentiableAt)).mul (hd hs)
  have hg : AnalyticOnNhd ℂ g U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro s hs
    apply DifferentiableAt.differentiableWithinAt
    have hs' : 0 < s.re := hs
    have hΓ := Complex.differentiableAt_Gamma (s := s) (fun n hn => by
      have := congrArg Complex.re hn
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ((differentiableAt_id.sub_const 1).mul ((differentiableAt_id.sub_const 1).sub_const 1)).mul hΓ
  have hfg {s : ℂ} (hs : 2 < s.re) : f s = g s := by
    have hs₀ : s - 1 ≠ 0 := by
      intro he
      have := congrArg Complex.re he
      simp at this
      linarith
    have hs₁ : s - 1 ≠ 1 := by
      intro he
      have := congrArg Complex.re he
      simp at this
      linarith
    have hζ := riemannZeta_def_of_ne_zero hs₀
    calc
      f s = (s - 1) * (s - 1 - 1) * (riemannZeta (s - 1) * mellin damped s) := by
        dsimp [f]
        rw [xi_eq_completed hs₀ hs₁, hζ]
        ring
      _ = g s := by rw [mellin_identity hs]
  have hEq : EqOn f g U := by
    refine hf.eqOn_of_preconnected_of_eventuallyEq hg hUc.isPreconnected (z₀ := 3)
      (by norm_num [U]) ?_
    have hv : {s : ℂ | 2 < s.re} ∈ 𝓝 (3 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact Filter.Eventually.mono hv (fun s hs => hfg hs)
  obtain ⟨ρ, hρ0, hρ1, hz⟩ := xi_has_zero
  have hρ : ρ + 1 ∈ U := by change 0 < (ρ + 1).re; simp; linarith
  have hh := hEq hρ
  have hg' : g (ρ + 1) = ρ * (ρ - 1) * Complex.Gamma (ρ + 1) := by simp [g]
  have hf' : f (ρ + 1) = 0 := by simp [f, hz]
  rw [hf', hg'] at hh
  have h₀ : ρ ≠ 0 := by rintro rfl; simp at hρ0
  have h₁ : ρ - 1 ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at hρ1
    simp at hρ1
  exact mul_ne_zero (mul_ne_zero h₀ h₁)
    (Complex.Gamma_ne_zero_of_re_pos hρ) hh.symm

end OMA.S_oeis_a055615

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a055615.main) := by
  intro h
  exact OMA.S_oeis_a055615.no_damped_limit h.2
