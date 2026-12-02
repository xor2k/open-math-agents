import OMAStatements.S_mo_440419

/-!
The uniform error is bounded by the (L^1) difference of the Fourier symbols times
the Fourier normalization. Dominated convergence makes this bound tend to zero,
and the Gaussian integral identifies the limiting kernel.
-/

open Filter MeasureTheory
open scoped Topology

namespace Mo440419

open OMA.S_mo_440419

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private noncomputable def symbol (t s : ℝ) (r : ℝ) : ℝ :=
  Real.exp (-t * r ^ (2 * s))

private noncomputable def phase {d : ℕ} (x ξ : E d) : ℂ :=
  Complex.exp (Complex.I * (inner ℝ x ξ : ℝ))

private theorem norm_phase {d : ℕ} (x ξ : E d) : ‖phase x ξ‖ = 1 := by
  simp [phase, Complex.norm_exp, Complex.mul_re]

private theorem integrable_decay (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : E d => Real.exp (t - t * ‖ξ‖)) := by
  let n := d + 1
  have hn : (Module.finrank ℝ (E d) : ℝ) < (n : ℝ) := by simp [n]
  have h := (integrable_one_add_norm (μ := (volume : Measure (E d))) hn).const_mul
    (Real.exp (2 * t) * (n.factorial : ℝ) / t ^ n)
  refine h.mono' (by fun_prop) (ae_of_all _ fun ξ => ?_)
  have hu : 0 < (1 : ℝ) + ‖ξ‖ := by positivity
  have hp := Real.pow_div_factorial_le_exp (x := t * (1 + ‖ξ‖)) (by positivity) n
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have he : Real.exp (t - t * ‖ξ‖) * Real.exp (t * (1 + ‖ξ‖)) =
      Real.exp (2 * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hp' : t ^ n * (1 + ‖ξ‖) ^ n ≤ Real.exp (t * (1 + ‖ξ‖)) * n.factorial := by
    simpa only [mul_pow] using (div_le_iff₀ hf).mp hp
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.rpow_neg hu.le,
    Real.rpow_natCast]
  rw [← div_eq_mul_inv, div_div, ← he]
  exact (le_div_iff₀ (by positivity)).mpr (by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hp' (Real.exp_pos _).le)

private theorem symbol_bound {t s r : ℝ} (ht : 0 < t) (hs : 1 / 2 ≤ s)
    (hr : 0 ≤ r) : symbol t s r ≤ Real.exp (t - t * r) := by
  have h : r - 1 ≤ r ^ (2 * s) := by
    by_cases h : 1 ≤ r
    · exact (sub_le_self _ zero_le_one).trans (Real.self_le_rpow_of_one_le h (by linarith))
    · exact (sub_nonpos.mpr (le_of_not_ge h)).trans (Real.rpow_nonneg hr _)
  exact Real.exp_le_exp.mpr (by nlinarith)

private theorem P_one {d : ℕ} {t : ℝ} (ht : 0 < t) (x : E d) :
    P d 1 t x = (heat d t x : ℂ) := by
  have hg := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := (t : ℂ)) (by simpa) Complex.I x
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hp : 0 < 2 * Real.pi := by positivity
  have hq : 0 < Real.pi / t := by positivity
  have hc : ((2 * Real.pi)⁻¹ : ℝ) ^ d * (Real.pi / t) ^ ((d : ℝ) / 2) =
      (4 * Real.pi * t) ^ (-(d : ℝ) / 2) := by
    have hpow : (((2 * Real.pi)⁻¹ : ℝ) ^ 2) ^ ((d : ℝ) / 2) =
        ((2 * Real.pi)⁻¹ : ℝ) ^ d := by
      rw [← Real.rpow_natCast_mul (n := 2) (by positivity)]
      norm_num only [Nat.cast_ofNat]
      rw [show (2 : ℝ) * ((d : ℝ) / 2) = d by ring, Real.rpow_natCast]
    have hbase : ((2 * Real.pi)⁻¹ : ℝ) ^ 2 * (Real.pi / t) =
        (4 * Real.pi * t)⁻¹ := by
      field_simp [Real.pi_ne_zero, ht.ne']
      ring
    rw [← hpow, ← Real.mul_rpow (by positivity) hq.le, hbase,
      ← Real.rpow_neg_eq_inv_rpow, neg_div]
  unfold P heat
  have hintegrand (ξ : E d) :
      phase x ξ * (symbol t 1 ‖ξ‖ : ℂ) =
        Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (inner ℝ x ξ : ℝ)) := by
    rw [phase, symbol, mul_one, Real.rpow_two, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  change (((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ d *
    (∫ ξ : E d, phase x ξ * (symbol t 1 ‖ξ‖ : ℂ)) = _
  simp_rw [hintegrand]
  rw [hg, Fintype.card_fin, hI, neg_mul, one_mul, ← mul_assoc]
  have hcpow : ((Real.pi / t) ^ ((d : ℝ) / 2) : ℝ) =
      ((Real.pi : ℂ) / (t : ℂ)) ^ ((d : ℂ) / 2) := by
    rw [Complex.ofReal_cpow hq.le]
    push_cast
    rfl
  have hexp : (Real.exp (-‖x‖ ^ 2 / (4 * t)) : ℂ) =
      Complex.exp (-(‖x‖ : ℂ) ^ 2 / (4 * (t : ℂ))) := by
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [← hcpow, ← hexp, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, hc, Complex.ofReal_mul]

private theorem symbol_error_tendsto (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s : ℝ => ∫ ξ : E d, ‖symbol t s ‖ξ‖ - symbol t 1 ‖ξ‖‖)
      (𝓝[Set.Iio 1] 1) (𝓝 0) := by
  have hs : ∀ᶠ s in 𝓝[Set.Iio (1 : ℝ)] 1, 1 / 2 ≤ s :=
    nhdsWithin_le_nhds (eventually_ge_nhds (by norm_num))
  suffices Tendsto (fun s : ℝ => ∫ ξ : E d, ‖symbol t s ‖ξ‖ - symbol t 1 ‖ξ‖‖)
      (𝓝[Set.Iio 1] 1) (𝓝 (∫ _ : E d, (0 : ℝ))) by simpa only [integral_zero] using this
  apply tendsto_integral_filter_of_dominated_convergence
    (fun ξ : E d => 2 * Real.exp (t - t * ‖ξ‖))
  · exact Eventually.of_forall (fun s => by unfold symbol; fun_prop)
  · filter_upwards [hs] with s h using ae_of_all _ fun ξ => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      refine (norm_sub_le _ _).trans ?_
      rw [Real.norm_of_nonneg (show 0 ≤ symbol t s ‖ξ‖ from (Real.exp_pos _).le),
        Real.norm_of_nonneg (show 0 ≤ symbol t 1 ‖ξ‖ from (Real.exp_pos _).le), two_mul]
      exact add_le_add (symbol_bound ht h (norm_nonneg _))
        (symbol_bound ht (by norm_num) (norm_nonneg _))
  · exact (integrable_decay d ht).const_mul 2
  · refine ae_of_all _ fun ξ => ?_
    have hpow : ContinuousAt (fun s : ℝ => ‖ξ‖ ^ (2 * s)) 1 := by
      exact (Real.continuousAt_const_rpow' (a := ‖ξ‖) (b := 2 * 1) (by norm_num)).comp
        (continuousAt_const.mul continuousAt_id)
    have hsym : Tendsto (fun s : ℝ => symbol t s ‖ξ‖) (𝓝 1) (𝓝 (symbol t 1 ‖ξ‖)) :=
      Real.continuous_exp.continuousAt.tendsto.comp
        ((continuousAt_const (y := -t)).mul hpow).tendsto
    have hlim : Tendsto (fun s : ℝ => ‖symbol t s ‖ξ‖ - symbol t 1 ‖ξ‖‖) (𝓝 1)
        (𝓝 ‖symbol t 1 ‖ξ‖ - symbol t 1 ‖ξ‖‖) := (hsym.sub tendsto_const_nhds).norm
    simpa only [sub_self, norm_zero] using hlim.mono_left
      (nhdsWithin_le_nhds : 𝓝[Set.Iio (1 : ℝ)] 1 ≤ 𝓝 1)

private theorem uniform_bound {d : ℕ} {s t : ℝ} (ht : 0 < t) (hs : 1 / 2 ≤ s) (x : E d) :
    ‖P d s t x - P d 1 t x‖ ≤
      ‖((((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ d)‖ *
        (∫ ξ : E d, ‖symbol t s ‖ξ‖ - symbol t 1 ‖ξ‖‖) := by
  have hi (u : ℝ) (hu : 1 / 2 ≤ u) :
      Integrable (fun ξ : E d => phase x ξ * (symbol t u ‖ξ‖ : ℂ)) := by
    refine (integrable_decay d ht).mono' (by unfold phase symbol; fun_prop)
      (ae_of_all _ fun ξ => ?_)
    rw [norm_mul, norm_phase, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ symbol t u ‖ξ‖ from (Real.exp_pos _).le)]
    exact symbol_bound ht hu (norm_nonneg _)
  change ‖_ * (∫ ξ : E d, phase x ξ * (symbol t s ‖ξ‖ : ℂ)) -
    _ * (∫ ξ : E d, phase x ξ * (symbol t 1 ‖ξ‖ : ℂ))‖ ≤ _
  rw [← mul_sub, norm_mul, ← integral_sub (hi s hs) (hi 1 (by norm_num))]
  gcongr
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr 1
  funext ξ
  rw [← mul_sub, norm_mul, norm_phase, one_mul, ← Complex.ofReal_sub, Complex.norm_real]

end Mo440419

open Mo440419

theorem OMA.solution : type_of% @OMA.S_mo_440419.main := by
  intro d t ht ε hε
  have hsmall := (symbol_error_tendsto d ht).const_mul
    ‖((((2 * Real.pi : ℝ) : ℂ)⁻¹) ^ d)‖
  simp only [mul_zero] at hsmall
  filter_upwards [hsmall.eventually_lt_const hε,
    nhdsWithin_le_nhds (eventually_ge_nhds (show (1 / 2 : ℝ) < 1 by norm_num))]
    with s hεs hs x
  rw [← P_one ht x]
  exact (uniform_bound ht hs x).trans_lt hεs
