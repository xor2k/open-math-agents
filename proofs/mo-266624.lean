import OMAStatements.S_mo_266624
open OMA.S_mo_266624
open Filter Real Set MeasureTheory
open scoped Topology Nat Interval BigOperators

private noncomputable def wave (m : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((m : ℂ) * ((x : ℂ) * Complex.I))

private lemma norm_wave (m : ℤ) (x : ℝ) : ‖wave m x‖ = 1 := by
  rw [wave, show (m : ℂ) * ((x : ℂ) * Complex.I) =
    (( (m : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma integral_wave (m : ℤ) :
    (∫ x in -π..π, wave m x) = if m = 0 then ((2 * π : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · subst m
    simp [wave, intervalIntegral.integral_const, Complex.real_smul]
    ring
  · let c : ℂ := (m : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have hd (x : ℝ) : HasDerivAt (fun y : ℝ => wave m y * c⁻¹) (wave m x) x := by
      have hh := ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const c).cexp.mul_const c⁻¹
      simp only [Complex.ofRealCLM_apply] at hh
      have he (y : ℝ) : Complex.exp ((y : ℂ) * c) = wave m y := by
        unfold wave c
        congr 1
        ring
      simp only [he, mul_assoc, mul_inv_cancel₀ hc, mul_one] at hh
      simpa using hh
    have he : wave m π = wave m (-π) := by
      unfold wave
      have hh : Complex.exp (((m : ℂ) * ((π : ℝ) : ℂ) * Complex.I) -
          (m : ℂ) * ((-π : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [show ((m : ℂ) * ((π : ℝ) : ℂ) * Complex.I) -
            (m : ℂ) * ((-π : ℝ) : ℂ) * Complex.I =
            (m : ℂ) * (2 * (π : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
      rw [Complex.exp_sub] at hh
      have hh' := (div_eq_iff (Complex.exp_ne_zero _)).mp hh
      simpa only [one_mul, mul_assoc] using hh'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      ((show Continuous (wave m) by unfold wave; fun_prop).intervalIntegrable _ _), he, sub_self]

private noncomputable def coeff (p : ℝ) (j : ℕ) : ℂ :=
  (p : ℂ)^j / (j ! : ℂ)

private lemma norm_coeff (p : ℝ) (j : ℕ) : ‖coeff p j‖ = |p|^j / (j ! : ℝ) := by
  simp [coeff, norm_pow]

private lemma coeff_series (z : ℂ) :
    Complex.exp z = ∑' j : ℕ, z^j / (j ! : ℂ) := by
  rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]
  simp [div_eq_mul_inv, mul_comm]

private lemma coefficient (n : ℕ) (p q : ℝ) :
    (∫ x in -π..π, Complex.exp ((p : ℂ) * wave 1 x + (q : ℂ) * wave (-1) x) *
       wave (-(n : ℤ)) x) =
    ((2 * π : ℝ) : ℂ) * ((p^n * core n (-(p*q)) : ℝ) : ℂ) := by
  let C (j : ℕ × ℕ) : ℂ := coeff p j.1 * coeff q j.2
  let m (j : ℕ × ℕ) : ℤ := (j.1 : ℤ) - j.2 - n
  let F (j : ℕ × ℕ) (x : ℝ) := C j * wave (m j) x
  have hC : Summable (fun j => ‖C j‖) := by
    simpa only [C, norm_mul, norm_coeff] using
      (Real.summable_pow_div_factorial |p|).mul_of_nonneg
        (Real.summable_pow_div_factorial |q|)
        (fun j => by positivity) (fun j => by positivity)
  have hFn (j x) : ‖F j x‖ = ‖C j‖ := by simp [F, norm_wave]
  have hw (x : ℝ) :
      Complex.exp ((p : ℂ) * wave 1 x + (q : ℂ) * wave (-1) x) *
        wave (-(n : ℤ)) x = ∑' j, F j x := by
    rw [Complex.exp_add, coeff_series, coeff_series]
    let a (j : ℕ) := ((p : ℂ) * wave 1 x)^j / (j ! : ℂ)
    let b (j : ℕ) := ((q : ℂ) * wave (-1) x)^j / (j ! : ℂ)
    have ha (j) : ‖a j‖ = ‖coeff p j‖ := by
      simp [a, coeff, norm_pow, norm_wave]
    have hb (j) : ‖b j‖ = ‖coeff q j‖ := by
      simp [b, coeff, norm_pow, norm_wave]
    have h₁ : Summable a := .of_norm (by simp only [ha, norm_coeff]; exact Real.summable_pow_div_factorial _)
    have h₂ : Summable b := .of_norm (by simp only [hb, norm_coeff]; exact Real.summable_pow_div_factorial _)
    have h₃ : Summable (fun j : ℕ × ℕ => a j.1 * b j.2) :=
      .of_norm (by simpa only [norm_mul, ha, hb, C] using hC)
    change ((∑' j, a j) * ∑' j, b j) * _ = _
    rw [h₁.tsum_mul_tsum h₂ h₃, ← h₃.tsum_mul_right]
    apply tsum_congr
    intro j
    simp only [a, b, F, C, coeff, wave, mul_pow, ← Complex.exp_nat_mul]
    rw [show (↑j.1 * (↑(1 : ℤ) * ((x : ℂ) * Complex.I))) =
      (j.1 : ℂ) * ((x : ℂ) * Complex.I) by simp]
    have he : Complex.exp ((j.1 : ℂ) * ((x : ℂ) * Complex.I)) *
        Complex.exp ((j.2 : ℂ) * (↑(-1 : ℤ) * ((x : ℂ) * Complex.I))) *
        Complex.exp (↑(-(n : ℤ)) * ((x : ℂ) * Complex.I)) =
        Complex.exp ((m j : ℂ) * ((x : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast [m]
      ring
    rw [← he]
    ring
  have hf (j) : Continuous (F j) := by unfold F wave; fun_prop
  have hswap := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioc (-π) π)) (F := F)
    (fun j => ((hf j).intervalIntegrable (-π) π).1) (by
      simp only [hFn, integral_const, smul_eq_mul]
      exact hC.mul_left _)
  have hle : -π ≤ π := by linarith [pi_pos]
  simp_rw [← intervalIntegral.integral_of_le hle] at hswap
  simp_rw [hw]
  rw [← hswap]
  let g (j : ℕ × ℕ) := ∫ x in -π..π, F j x
  change (∑' j, g j) = _
  have hg (j) : g j = C j * (if m j = 0 then ((2 * π : ℝ) : ℂ) else 0) := by
    simp only [g, F, intervalIntegral.integral_const_mul, integral_wave]
  let d (k : ℕ) : ℕ × ℕ := (n+k,k)
  have hd : Function.Injective d := fun a b h => congrArg Prod.snd h
  have hs : Function.support g ⊆ range d := by
    intro j hj
    have hm : m j = 0 := by
      by_contra hn
      exact hj (by simp [hg, hn])
    refine ⟨j.2, Prod.ext ?_ rfl⟩
    simp only [m] at hm
    simp only [d]
    omega
  rw [← hd.tsum_eq hs]
  have he (k : ℕ) : g (d k) =
      (((2 * π : ℝ) * p^n * term n (-(p*q)) k : ℝ) : ℂ) := by
    have hm : m (d k) = 0 := by simp [m,d]
    rw [hg, if_pos hm]
    unfold C d coeff term
    push_cast
    rw [pow_add, neg_neg, mul_pow]
    ring
  simp_rw [he, ← Complex.ofReal_tsum]
  rw [← Complex.ofReal_mul]
  congr 1
  unfold core
  simp only [mul_assoc, tsum_mul_left]

private noncomputable def kernel (n s u v : ℝ) : ℝ :=
  exp (s * (cos u * cos v - 1)) * cos (n * (cos u * sin v - v)) * cos u

private lemma complex_kernel (n s y v : ℝ) :
    (Complex.exp (((n+s)/2*y : ℝ) * wave 1 v +
       ((s-n)/2*y : ℝ) * wave (-1) v) *
       Complex.exp (-(n : ℂ) * ((v : ℂ) * Complex.I))).re =
    exp (s * y * cos v) * cos (n * (y * sin v - v)) := by
  rw [← Complex.exp_add, Complex.exp_re]
  have h₁ : wave 1 v = (cos v : ℂ) + (sin v : ℂ) * Complex.I := by
    simpa [wave] using Complex.exp_mul_I (v : ℂ)
  have h₂ : wave (-1) v = (cos v : ℂ) - (sin v : ℂ) * Complex.I := by
    have hh := Complex.exp_mul_I ((-v : ℝ) : ℂ)
    simpa [wave, sub_eq_add_neg, neg_mul, mul_assoc] using hh
  rw [h₁, h₂]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  congr 2 <;> ring

private lemma kernel_int (n : ℕ) (s r u : ℝ)
    (hs : s^2 = (n : ℝ)^2-r^2) :
    (∫ v in -π..π, kernel n s u v) =
      (2*π / exp s) * (((n : ℝ)+s)/2 * cos u)^n * core n ((r*cos u)^2/4) * cos u := by
  let p := ((n : ℝ)+s)/2 * cos u
  let q := (s-(n : ℝ))/2 * cos u
  let F (v : ℝ) := Complex.exp ((p : ℂ) * wave 1 v + (q : ℂ) * wave (-1) v) *
    wave (-(n : ℤ)) v
  have hc : Continuous F := by unfold F wave; fun_prop
  have he (v : ℝ) : Complex.re (F v) =
      exp (s * cos u * cos v) * cos ((n : ℝ) * (cos u * sin v - v)) := by
    simpa only [F, p, q, wave, Int.cast_neg, Int.cast_natCast, Complex.ofReal_natCast]
      using complex_kernel (n : ℝ) s (cos u) v
  have h := Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) (-π) π)
  change (∫ v in -π..π, (F v).re) = (∫ v in -π..π, F v).re at h
  have hf : (∫ v in -π..π, F v) =
      ((2 * π : ℝ) : ℂ) * ((p^n * core n (-(p*q)) : ℝ) : ℂ) := coefficient n p q
  rw [hf, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  have hpq : -(p*q) = (r*cos u)^2/4 := by
    dsimp [p,q]
    rw [show -(((n : ℝ) + s) / 2 * cos u * ((s - ↑n) / 2 * cos u)) =
      (((n : ℝ)^2 - s^2) * (cos u)^2)/4 by ring, hs]
    ring
  have hk (v : ℝ) : kernel n s u v = ((exp s)⁻¹ * cos u) * (F v).re := by
    rw [he, kernel, show s * (cos u * cos v - 1) = s * cos u * cos v - s by ring, exp_sub]
    ring
  simp_rw [hk]
  rw [intervalIntegral.integral_const_mul, h, hpq]
  dsimp [p]
  ring

private lemma integral_kernel (n : ℕ) (r s : ℝ)
    (hn : (0 : ℝ) < n) (hr : 0 < r) (ha : 0 < (n : ℝ)+s)
    (hs : s^2 = (n : ℝ)^2-r^2) (hroot : s = sqrt ((n : ℝ)^2-r^2)) :
    fIntegral n r / leading n r =
      (n : ℝ) / (2*π) * ∫ u in -(π/2)..π/2, ∫ v in -π..π, kernel n s u v := by
  have hshift := intervalIntegral.integral_comp_add_right
    (a := -(π/2)) (b := π/2) (fun u => besselJ n (r*sin u)*sin u) (π/2)
  rw [neg_add_cancel, show π/2+π/2 = π by ring] at hshift
  unfold fIntegral
  rw [← hshift]
  simp_rw [sin_add_pi_div_two, kernel_int n s r _ hs]
  let c := (r / ((n : ℝ)+s))^n
  have hc : c ≠ 0 := (pow_pos (div_pos hr ha) _).ne'
  have hpoint (u : ℝ) :
      besselJ n (r*cos u) * cos u =
        c * (exp s / (2*π)) *
          ((2*π / exp s) * (((n : ℝ)+s)/2 * cos u)^n * core n ((r*cos u)^2/4) * cos u) := by
    unfold besselJ c
    rw [show r * cos u / 2 = (r/((n : ℝ)+s))*(((n : ℝ)+s)/2*cos u) by
      field_simp, mul_pow]
    field_simp [pi_pos.ne', (exp_pos s).ne']
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul]
  have hl : leading n r = exp s / (n : ℝ) * c := by simp [leading, ← hroot, c]
  rw [hl]
  generalize (∫ u in -(π/2)..π/2, (2*π / exp s) * (((n : ℝ)+s)/2 * cos u)^n * core n ((r*cos u)^2/4) * cos u) = T
  field_simp [pi_pos.ne', hn.ne', (exp_pos s).ne', hc]

private lemma scaled_trig (N w : ℕ → ℝ)
    (hw : Tendsto w atTop (𝓝 0))
    (hN : ∀ᶠ k in atTop, 0 < N k ∧ 0 < w k ∧ N k * w k ^ 2 = 1)
    (x : ℝ) :
    Tendsto (fun k => N k * (cos (x*w k) - 1)) atTop (𝓝 (-x^2/2)) ∧
    Tendsto (fun k => N k * (sin (x*w k) - x*w k)) atTop (𝓝 0) := by
  have hx : Tendsto (fun k => x*w k) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hw
  have hsmall : ∀ᶠ k in atTop, |x*w k| ≤ 1 := by
    have hh : Tendsto (fun k => |x*w k|) atTop (𝓝 0) := by simpa using hx.abs
    exact (hh.eventually_lt tendsto_const_nhds zero_lt_one).mono fun _ h => h.le
  have hpow (d : ℕ) (hd : d ≠ 0) (c : ℝ) :
      Tendsto (fun k => c * w k ^ d) atTop (𝓝 0) := by
    simpa [zero_pow hd] using tendsto_const_nhds.mul (hw.pow d)
  have ht (d : ℕ) (c : ℝ) (hd : d ≠ 0) (hc : 0 ≤ c)
      (f : ℝ → ℝ) (hf : ∀ y, |y| ≤ 1 → |f y| ≤ |y|^(d+2)*c) :
      Tendsto (fun k => N k * f (x*w k)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (hpow d (by exact hd) (|x|^(d+2)*c))
    filter_upwards [hN,hsmall] with k ⟨hn, hwk, he⟩ hk
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hn]
    calc
      N k * |f (x*w k)| ≤ N k * (|x*w k|^(d+2)*c) :=
        mul_le_mul_of_nonneg_left (hf _ hk) hn.le
      _ = (N k * w k^2) * ((|x|^(d+2)*c)*w k^d) := by
        rw [abs_mul, abs_of_pos hwk, mul_pow, pow_add (w k)]
        ring
      _ = _ := by rw [he, one_mul]
  have hcos := ht 2 (5/96) (by decide) (by norm_num)
    (fun z => cos z - (1-z^2/2)) (fun _ hz => cos_bound hz)
  have hsin := ht 3 (1/100) (by decide) (by norm_num)
    (fun z => sin z - (z-z^3/6)) (fun _ hz => by simpa [div_eq_mul_inv] using sin_bound hz)
  constructor
  · have hh := hcos.add (tendsto_const_nhds (x := -x^2/2) (f := atTop))
    apply (show Tendsto _ atTop (𝓝 (-x^2/2)) from by simpa only [zero_add] using hh).congr'
    filter_upwards [hN] with k ⟨_, _, he⟩
    linear_combination x^2/2 * he
  · have hh : Tendsto (fun k => -(x^3/6)*w k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := -(x^3/6))).mul hw
    apply (show Tendsto _ atTop (𝓝 (0 : ℝ)) from by simpa only [zero_add] using hsin.add hh).congr'
    filter_upwards [hN] with k ⟨_, _, he⟩
    linear_combination x^3*w k/6 * he

private lemma kernel_limit (N S w : ℕ → ℝ)
    (hw : Tendsto w atTop (𝓝 0))
    (hN : ∀ᶠ k in atTop, 0 < N k ∧ 0 < w k ∧ N k * w k ^ 2 = 1)
    (hS : Tendsto (fun k => S k / N k) atTop (𝓝 1)) (x y : ℝ) :
    Tendsto (fun k => kernel (N k) (S k) (x*w k) (y*w k)) atTop
      (𝓝 (exp (-(1/2)*x^2) * exp (-(1/2)*y^2))) := by
  have hx : Tendsto (fun k => x*w k) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hw
  have hy : Tendsto (fun k => y*w k) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hw
  have hxc : Tendsto (fun k => cos (x*w k)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_cos.tendsto 0).comp hx
  have hys : Tendsto (fun k => sin (y*w k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_sin.tendsto 0).comp hy
  have hc := (scaled_trig N w hw hN x).1
  have hd := (scaled_trig N w hw hN y).1
  have hh : Tendsto (fun k => S k * (cos (x*w k) * cos (y*w k)-1)) atTop
       (𝓝 (-(1/2)*x^2 + -(1/2)*y^2)) := by
    have hh := hS.mul ((hxc.mul hd).add hc)
    apply (show Tendsto _ atTop (𝓝 (-(1/2)*x^2 + -(1/2)*y^2)) from by
      convert hh using 2; ring).congr'
    filter_upwards [hN] with k ⟨hn, _, _⟩
    field_simp
    ring
  have hp : Tendsto (fun k => N k * (cos (x*w k) * sin (y*w k)-y*w k)) atTop (𝓝 0) := by
    have hp := (hc.mul hys).add (scaled_trig N w hw hN y).2
    apply (show Tendsto _ atTop (𝓝 (0 : ℝ)) from by simpa using hp).congr'
    exact Eventually.of_forall fun k => by ring
  have hpc : Tendsto (fun k => cos (N k * (cos (x*w k) * sin (y*w k)-y*w k)))
      atTop (𝓝 1) := by simpa [Function.comp_def] using (continuous_cos.tendsto 0).comp hp
  have hh' := (continuous_exp.tendsto _).comp hh
  simpa [kernel, exp_add, Function.comp_def] using (hh'.mul hpc).mul hxc

private lemma cos_gap (x : ℝ) (hx : |x| ≤ π) : 2*x^2/π^2 ≤ 1 - cos x := by
  have ha : 0 ≤ |x|/2 := by positivity
  have hb : |x|/2 ≤ π/2 := by linarith
  have h := mul_le_sin ha hb
  have hnon : 0 ≤ 2/π*(|x|/2) := by positivity
  have hsq := pow_le_pow_left₀ hnon h 2
  have he : cos x = 1 - 2 * sin (|x|/2)^2 := by
    have hh := sin_sq_eq_half_sub (|x|/2)
    rw [show 2*(|x|/2) = |x| by ring] at hh
    by_cases h : 0 ≤ x
    · rw [abs_of_nonneg h] at hh ⊢
      linarith only [hh]
    · rw [abs_of_neg (lt_of_not_ge h), cos_neg] at hh
      rw [abs_of_neg (lt_of_not_ge h)]
      linarith only [hh]
  rw [he]
  have hrewrite : (2/π*(|x|/2))^2 = x^2/π^2 := by
    rw [show 2/π*(|x|/2) = |x|/π by ring, div_pow, sq_abs]
  rw [hrewrite] at hsq
  rw [show 2*x^2/π^2 = 2*(x^2/π^2) by ring,
    show 1 - (1-2*sin (|x|/2)^2) = 2*sin (|x|/2)^2 by ring]
  exact mul_le_mul_of_nonneg_left hsq (by norm_num)

private noncomputable def gauss (c : ℝ) (z : ℝ × ℝ) : ℝ :=
  exp (-c*z.1^2) * exp (-c*z.2^2)

private noncomputable def box (w : ℝ) : Set (ℝ × ℝ) :=
  Ioc (-(π/2)/w) ((π/2)/w) ×ˢ Ioc (-π/w) (π/w)

private noncomputable def cut (n s w : ℝ) : ℝ × ℝ → ℝ :=
  (box w).indicator (fun z => kernel n s (z.1*w) (z.2*w))

private lemma measurable_box (w : ℝ) : MeasurableSet (box w) :=
  measurableSet_Ioc.prod measurableSet_Ioc

private lemma cut_measurable (n s w : ℝ) :
    AEStronglyMeasurable (cut n s w) ((volume : Measure ℝ).prod volume) := by
  apply Measurable.aestronglyMeasurable
  have hc : Continuous (fun z : ℝ × ℝ => kernel n s (z.1*w) (z.2*w)) := by
    unfold kernel
    fun_prop
  exact hc.measurable.indicator (measurable_box w)

private lemma cut_bound (n s w : ℝ) (hw : 0 < w) (hs : 1/2 ≤ s/n)
    (hn : 0 < n) (he : n*w^2=1) (z : ℝ × ℝ) :
    ‖cut n s w z‖ ≤ gauss (1/(4*π^2)) z := by
  by_cases hz : z ∈ box w
  · have hx : |z.1*w| ≤ π/2 := by
      exact abs_le.mpr ⟨le_of_lt ((div_lt_iff₀ hw).mp hz.1.1), (le_div_iff₀ hw).mp hz.1.2⟩
    have hy : |z.2*w| ≤ π := by
      exact abs_le.mpr ⟨le_of_lt ((div_lt_iff₀ hw).mp hz.2.1), (le_div_iff₀ hw).mp hz.2.2⟩
    let u := z.1*w
    let v := z.2*w
    have hu : 0 ≤ cos u := cos_nonneg_of_mem_Icc (abs_le.mp hx)
    have h₁ : 1-cos u ≤ 1-cos u*cos v := by
      nlinarith [mul_nonneg hu (sub_nonneg.mpr (cos_le_one v))]
    have h₂ : (1-cos v)/2 ≤ 1-cos u*cos v := by
      by_cases h : 0 ≤ cos v
      · nlinarith [mul_nonneg h (sub_nonneg.mpr (cos_le_one u)), cos_le_one v]
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hu (le_of_not_ge h), neg_one_le_cos v]
    have h₃ : 0 ≤ 1-cos u*cos v := by linarith [cos_le_one u]
    have hgap : (u^2+v^2)/(2*π^2) ≤ 1-cos u*cos v := by
      have hx' : |u| ≤ π := hx.trans (by linarith [pi_pos])
      have hu' := cos_gap u hx'
      have hv' := cos_gap v hy
      have heq : (u^2+v^2)/(2*π^2) = (2*u^2/π^2 + 2*v^2/π^2)/4 := by ring
      rw [heq]
      linarith
    have hsn := (le_div_iff₀ hn).mp hs
    have hscale : 1/2 ≤ s*w^2 := by
      have hh := mul_le_mul_of_nonneg_right hsn (sq_nonneg w)
      nlinarith only [hh, he]
    have hpow : 0 ≤ (z.1^2+z.2^2)/(2*π^2) := by positivity
    have hex : s*(cos u*cos v-1) ≤ -(1/(4*π^2))*z.1^2 + -(1/(4*π^2))*z.2^2 := by
      calc
        s*(cos u*cos v-1) ≤ -(s*((u^2+v^2)/(2*π^2))) := by
          have hh := mul_le_mul_of_nonneg_left hgap (by linarith : 0 ≤ s)
          linarith
        _ = -((s*w^2)*((z.1^2+z.2^2)/(2*π^2))) := by dsimp [u,v]; ring
        _ ≤ -(1/2*((z.1^2+z.2^2)/(2*π^2))) := by
          have hh := mul_le_mul_of_nonneg_right hscale hpow
          linarith
        _ = _ := by ring
    rw [cut, indicator_of_mem hz, Real.norm_eq_abs]
    change |exp (s * (cos u * cos v - 1)) * cos (n * (cos u * sin v - v)) * cos u| ≤ _
    rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), gauss, ← exp_add]
    calc
      _ ≤ exp (s*(cos u*cos v-1)) := by
        have h₄ := mul_le_mul_of_nonneg_left (abs_cos_le_one (n*(cos u*sin v-v))) (exp_pos (s*(cos u*cos v-1))).le
        have h₅ := mul_le_mul_of_nonneg_right h₄ (abs_nonneg (cos u))
        have h₆ := mul_le_mul_of_nonneg_left (abs_cos_le_one u) (exp_pos (s*(cos u*cos v-1))).le
        simpa only [mul_one] using h₅.trans (by simpa only [mul_one] using h₆)
      _ ≤ _ := exp_le_exp.mpr hex
  · rw [cut, indicator_of_notMem hz, norm_zero]
    unfold gauss
    positivity

private lemma gauss_integrable (c : ℝ) (hc : 0 < c) :
    Integrable (gauss c) ((volume : Measure ℝ).prod volume) :=
  (integrable_exp_neg_mul_sq hc).mul_prod (integrable_exp_neg_mul_sq hc)

private lemma cut_integral (n s w : ℝ) (hw : 0 < w)
    (hi : Integrable (cut n s w) ((volume : Measure ℝ).prod volume)) :
    (∫ z, cut n s w z ∂(volume : Measure ℝ).prod volume) =
      w⁻¹ * w⁻¹ * ∫ u in -(π/2)..π/2, ∫ v in -π..π, kernel n s u v := by
  unfold cut at hi ⊢
  rw [integral_indicator (measurable_box w)]
  have hi' : Integrable (fun z : ℝ × ℝ => kernel n s (z.1*w) (z.2*w))
      (((volume : Measure ℝ).prod volume).restrict (box w)) :=
    (integrable_indicator_iff (measurable_box w)).mp hi
  unfold box at hi' ⊢
  rw [← Measure.prod_restrict] at hi' ⊢
  rw [integral_prod _ hi']
  have hu : -(π/2)/w ≤ (π/2)/w := div_le_div_of_nonneg_right (by linarith [pi_pos]) hw.le
  have hv : -π/w ≤ π/w := div_le_div_of_nonneg_right (by linarith [pi_pos]) hw.le
  simp_rw [← intervalIntegral.integral_of_le hv, ← intervalIntegral.integral_of_le hu]
  have hscale (f : ℝ → ℝ) (a b : ℝ) :
      (∫ x in a/w..b/w, f (x*w)) = w⁻¹ * ∫ x in a..b, f x := by
    simpa [mul_comm _ w, mul_div_cancel₀ _ hw.ne', smul_eq_mul] using
      (intervalIntegral.integral_comp_mul_left (a := a/w) (b := b/w) f hw.ne')
  simp_rw [hscale]
  rw [intervalIntegral.integral_const_mul,
    hscale (fun u => ∫ v in -π..π, kernel n s u v) (-(π/2)) (π/2)]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_266624.main := by
  intro order ρ ho hr hratio
  let N (k : ℕ) : ℝ := order k
  let S (k : ℕ) : ℝ := sqrt (N k ^ 2 - ρ k ^ 2)
  let w (k : ℕ) : ℝ := (sqrt (N k))⁻¹
  have hn : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp ho
  have hpos : ∀ᶠ k in atTop, 0 < N k := (tendsto_atTop.1 hn 1).mono fun _ h => by linarith
  have hrpos : ∀ᶠ k in atTop, 0 < ρ k := (tendsto_atTop.1 hr 1).mono fun _ h => by linarith
  have hw : Tendsto w atTop (𝓝 0) := (tendsto_sqrt_atTop.comp hn).inv_tendsto_atTop
  have hN : ∀ᶠ k in atTop, 0 < N k ∧ 0 < w k ∧ N k * w k ^ 2 = 1 := by
    filter_upwards [hpos] with k hk
    refine ⟨hk, inv_pos.mpr (sqrt_pos.2 hk), ?_⟩
    rw [show w k = (sqrt (N k))⁻¹ by rfl, inv_pow, sq_sqrt hk.le, mul_inv_cancel₀ hk.ne']
  change Tendsto (fun k => ρ k / N k) atTop (𝓝 0) at hratio
  have hlt : ∀ᶠ k in atTop, ρ k < N k := by
    filter_upwards [hpos, hratio.eventually_lt tendsto_const_nhds zero_lt_one] with k hk h
    simpa using (div_lt_iff₀ hk).mp h
  have hS : Tendsto (fun k => S k / N k) atTop (𝓝 1) := by
    have hl := (tendsto_const_nhds (x := (1 : ℝ))).sub (hratio.pow 2)
    have hh : Tendsto (fun k => sqrt (1-(ρ k/N k)^2)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (continuous_sqrt.tendsto _).comp hl
    apply hh.congr'
    filter_upwards [hpos] with k hk
    rw [show S k = sqrt (N k^2*(1-(ρ k/N k)^2)) by
      unfold S
      congr 1
      field_simp, sqrt_mul (sq_nonneg _), sqrt_sq hk.le]
    field_simp
  have hSbound : ∀ᶠ k in atTop, 1/2 ≤ S k/N k :=
    ((tendsto_const_nhds (x := (1/2 : ℝ))).eventually_lt hS (by norm_num)).mono fun _ h => h.le
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let F (k : ℕ) := cut (N k) (S k) (w k)
  have hg : Integrable (gauss (1/(4*π^2))) μ := gauss_integrable _ (by positivity)
  have hbound : ∀ᶠ k in atTop, ∀ᵐ z ∂μ, ‖F k z‖ ≤ gauss (1/(4*π^2)) z := by
    filter_upwards [hN,hSbound] with k ⟨hnk, hwk, hek⟩ hsk
    exact Eventually.of_forall (cut_bound _ _ _ hwk hsk hnk hek)
  have hmeas (k : ℕ) : AEStronglyMeasurable (F k) μ := cut_measurable _ _ _
  have hpt : ∀ᵐ z ∂μ, Tendsto (fun k => F k z) atTop (𝓝 (gauss (1/2) z)) := by
    apply Eventually.of_forall
    intro z
    apply (kernel_limit N S w hw hN hS z.1 z.2).congr'
    have hsmall (x b : ℝ) (hb : 0 < b) : ∀ᶠ k in atTop, |x*w k| < b := by
      have hh : Tendsto (fun k => |x*w k|) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := x)).mul hw).abs
      exact hh.eventually_lt tendsto_const_nhds hb
    filter_upwards [hN, hsmall z.1 (π/2) (by positivity), hsmall z.2 π pi_pos]
      with k ⟨_, hk, _⟩ hx hy
    have hz : z ∈ box (w k) := by
      exact ⟨⟨(div_lt_iff₀ hk).2 (abs_lt.mp hx).1, (le_div_iff₀ hk).2 (abs_lt.mp hx).2.le⟩,
        ⟨(div_lt_iff₀ hk).2 (abs_lt.mp hy).1, (le_div_iff₀ hk).2 (abs_lt.mp hy).2.le⟩⟩
    simp [F, cut, hz]
  have hlim := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hmeas)
    hbound hg hpt
  have hgauss : (∫ z, gauss (1/2) z ∂μ) = 2*π := by
    unfold gauss μ
    rw [integral_prod_mul (fun x : ℝ => exp (-(1/2)*x^2))
      (fun x : ℝ => exp (-(1/2)*x^2)), integral_gaussian]
    rw [← sq, sq_sqrt (by positivity)]
    ring
  rw [hgauss] at hlim
  have hfinal : Tendsto (fun k => (∫ z, F k z ∂μ)/(2*π)) atTop (𝓝 1) := by
    simpa [Function.comp_def, pi_pos.ne'] using hlim.div_const (2*π)
  apply hfinal.congr'
  filter_upwards [hN,hbound,hrpos,hlt] with k ⟨hnk, hwk, hek⟩ hb hrk hlk
  have hi := hg.mono' (hmeas k) hb
  have hs : S k ^ 2 = N k^2 - ρ k^2 := by
    exact sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hlk.le) (show 0 ≤ N k + ρ k by positivity)])
  have hns : 0 < N k + S k := add_pos_of_pos_of_nonneg hnk (sqrt_nonneg _)
  rw [integral_kernel (order k) (ρ k) (S k) hnk hrk hns hs rfl]
  rw [show (∫ z, F k z ∂μ) = _ from cut_integral (N k) (S k) (w k) hwk hi]
  have he : (w k)⁻¹ * (w k)⁻¹ = N k := by
    calc
      _ = (w k ^ 2)⁻¹ := by simpa only [pow_two] using (inv_pow (w k) 2)
      _ = N k := (eq_inv_of_mul_eq_one_left hek).symm
  rw [he]
  change _ * _ / _ = N k / (2*π) * _
  ring
