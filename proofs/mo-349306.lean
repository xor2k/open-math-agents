import OMAStatements.S_mo_349306
open OMA.S_mo_349306
open Set MeasureTheory Filter Polynomial Real
open scoped Topology BigOperators unitInterval

namespace Mo349306

lemma vec2 {V : Type} (a b c : V) : ![a,b,c] (2 : Fin 3) = c := rfl

lemma unpower {a x r : ℝ} (ha : a ≠ 0) (hx : 0 ≤ x) (hr : r ≠ 0) :
    (a * x ^ r / a) ^ (1 / r) = x := by
  rw [mul_div_cancel_left₀ _ ha, ← Real.rpow_mul hx]
  have h : r * (1 / r) = 1 := by field_simp
  rw [h, Real.rpow_one]

lemma chart_image (p : Surface) (hp : p.Positive) (x : Fin 3 → ℝ) :
    (∃ s ∈ Ioo (0:ℝ) 1, ∃ t ∈ Ioo (0:ℝ) 1, chart p s t = x) ↔
      (∀ i, 0 < x i) ∧
        (x 0/p.a)^(1/p.α)+(x 1/p.b)^(1/p.β)+(x 2/p.c)^(1/p.γ)=1 := by
  rcases hp with ⟨ha,hb,hc,hα,hβ,hγ⟩
  have inv (y a r : ℝ) (hy : 0 < y) (ha : 0 < a) (hr : 0 < r) :
      a * ((y/a) ^ (1/r)) ^ r = y := by
    rw [← Real.rpow_mul (div_pos hy ha).le]
    have h : 1 / r * r = 1 := by field_simp
    rw [h, Real.rpow_one, mul_comm, div_mul_cancel₀ _ ha.ne']
  constructor
  · rintro ⟨s,hs,t,ht,rfl⟩
    have hs' : 0 < 1-s := sub_pos.mpr hs.2
    have ht' : 0 < 1-t := sub_pos.mpr ht.2
    constructor
    · intro i
      have hs0 : 0 < s := hs.1
      have ht0 : 0 < t := ht.1
      fin_cases i
      · change 0 < p.a * s^p.α
        positivity
      · change 0 < p.b * (1-s)^p.β * t^p.β
        positivity
      · change 0 < p.c * (1-s)^p.γ * (1-t)^p.γ
        positivity
    · simp only [chart, Matrix.cons_val_zero, Matrix.cons_val_one, vec2]
      rw [mul_assoc p.b, mul_assoc p.c, ← Real.mul_rpow hs'.le ht.1.le,
        ← Real.mul_rpow hs'.le ht'.le,
        unpower ha.ne' hs.1.le hα.ne',
        unpower hb.ne' (mul_pos hs' ht.1).le hβ.ne',
        unpower hc.ne' (mul_pos hs' ht').le hγ.ne']
      ring
  · rintro ⟨hx,he⟩
    let s := (x 0 / p.a) ^ (1 / p.α)
    let u := (x 1 / p.b) ^ (1 / p.β)
    let v := (x 2 / p.c) ^ (1 / p.γ)
    change s + u + v = 1 at he
    have hs : 0 < s := Real.rpow_pos_of_pos (div_pos (hx 0) ha) _
    have hu : 0 < u := Real.rpow_pos_of_pos (div_pos (hx 1) hb) _
    have hv : 0 < v := Real.rpow_pos_of_pos (div_pos (hx 2) hc) _
    have hs' : 0 < 1-s := by linarith
    let t := u / (1-s)
    have ht : 0 < t := div_pos hu hs'
    have htu : (1-s)*t = u := by dsimp [t]; field_simp
    have htv : (1-s)*(1-t) = v := by nlinarith
    have ht' : 0 < 1-t := by
      by_contra! h
      have := mul_nonpos_of_nonneg_of_nonpos hs'.le h
      linarith
    refine ⟨s,⟨hs,by linarith⟩,t,⟨ht,by linarith⟩,?_⟩
    funext i
    fin_cases i
    · exact inv _ _ _ (hx 0) ha hα
    · change p.b * (1-s)^p.β * t^p.β = x 1
      rw [mul_assoc, ← Real.mul_rpow hs'.le ht.le, htu]
      exact inv _ _ _ (hx 1) hb hβ
    · change p.c * (1-s)^p.γ * (1-t)^p.γ = x 2
      rw [mul_assoc, ← Real.mul_rpow hs'.le ht'.le, htv]
      exact inv _ _ _ (hx 2) hc hγ

noncomputable def weight (e : Powers) (z : ℝ × ℝ) : ℝ :=
  (z.1 ^ e 0 * (1-z.1) ^ e 1) * (z.2 ^ e 2 * (1-z.2) ^ e 3)

def D : Set ℝ := Ioo 0 1

lemma density (p : Surface) {s t : ℝ} (hs : s ∈ D) (ht : t ∈ D) :
    areaDensity p s t =
      sqrt (∑ i : Fin 3, (factors p i * weight (exponents p i) (s,t))^2) := by
  have hs' : 0 < 1-s := sub_pos.mpr hs.2
  have ht' : 0 < 1-t := sub_pos.mpr ht.2
  have ds (r : ℝ) : HasDerivAt (fun x : ℝ => x ^ r) (r * s ^ (r-1)) s :=
    Real.hasDerivAt_rpow_const (Or.inl hs.1.ne')
  have dt (r : ℝ) : HasDerivAt (fun x : ℝ => x ^ r) (r * t ^ (r-1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')
  have dn (x r : ℝ) (hx : 0 < 1-x) :
      HasDerivAt (fun y : ℝ => (1-y)^r) (-(r * (1-x)^(r-1))) x := by
    have h := (Real.hasDerivAt_rpow_const (p := r) (Or.inl hx.ne')).comp x
      ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x))
    simpa [Function.comp_def] using h
  have u0 := ((ds p.α).const_mul p.a).deriv
  have u1 := (((dn s p.β hs').const_mul p.b).mul_const (t^p.β)).deriv
  have u2 := (((dn s p.γ hs').const_mul p.c).mul_const ((1-t)^p.γ)).deriv
  have v0 := (hasDerivAt_const t (p.a*s^p.α)).deriv
  have v1 := ((dt p.β).const_mul (p.b*(1-s)^p.β)).deriv
  have v2 := ((dn t p.γ ht').const_mul (p.c*(1-s)^p.γ)).deriv
  have addOne (x r : ℝ) (hx : 0 < x) : x ^ r = x ^ (r-1) * x := by
    nth_rw 1 [show r = (r-1)+1 by ring]
    rw [Real.rpow_add hx, Real.rpow_one]
  have hcross :
      (p.b * -(p.β * (1-s)^(p.β-1)) * t^p.β) *
          (p.c * (1-s)^p.γ * -(p.γ * (1-t)^(p.γ-1))) -
        (p.c * -(p.γ * (1-s)^(p.γ-1)) * (1-t)^p.γ) *
          (p.b * (1-s)^p.β * (p.β * t^(p.β-1))) =
      p.b*p.β*p.c*p.γ *
        ((1-s)^(p.β+p.γ-1) * (t^(p.β-1)*(1-t)^(p.γ-1))) := by
    rw [addOne t p.β ht.1, addOne (1-t) p.γ ht',
      addOne (1-s) p.β hs', addOne (1-s) p.γ hs',
      show p.β+p.γ-1 = (p.β-1)+(p.γ-1)+1 by ring,
      Real.rpow_add hs', Real.rpow_add hs', Real.rpow_one]
    ring
  have vec42 {V : Type} (a b c d : V) : ![a,b,c,d] (2 : Fin 4) = c := rfl
  have vec43 {V : Type} (a b c d : V) : ![a,b,c,d] (3 : Fin 4) = d := rfl
  simp only [areaDensity, chart, Matrix.cons_val_zero, Matrix.cons_val_one,
    vec2, vec42, vec43, u0, u1, u2, v0, v1, v2, Fin.sum_univ_three,
    factors, weight, exponents, Real.rpow_zero, one_mul, mul_one]
  rw [hcross]
  congr 1
  ring

lemma complex_power_pair (a b : ℝ) {x : ℝ} (hx : x ∈ D) :
    (x : ℂ)^((↑(a+1) : ℂ)-1) * (1-(x:ℂ))^((↑(b+1) : ℂ)-1) =
      ((x^a * (1-x)^b : ℝ) : ℂ) := by
  push_cast
  rw [add_sub_cancel_right, add_sub_cancel_right]
  exact congrArg₂ (· * ·) (Complex.ofReal_cpow hx.1.le a).symm
    (by simpa using (Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le) b).symm)

noncomputable abbrev lineMeasure : Measure ℝ := volume.restrict D

noncomputable def squareMeasure : Measure (ℝ × ℝ) := lineMeasure.prod lineMeasure

lemma ae_square : ∀ᵐ z ∂squareMeasure, z ∈ D ×ˢ D := by
  rw [squareMeasure, lineMeasure, Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)

lemma beta_pair (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    Integrable (fun x : ℝ => x^a * (1-x)^b) lineMeasure ∧
      (∫ x, x^a * (1-x)^b ∂lineMeasure) = ProbabilityTheory.beta (a+1) (b+1) := by
  let u : ℂ := ↑(a+1 : ℝ)
  let v : ℂ := ↑(b+1 : ℝ)
  have hu : 0 < u.re := by change 0 < a+1; linarith
  have hv : 0 < v.re := by change 0 < b+1; linarith
  let f := fun x : ℝ => (x:ℂ)^(u-1) * (1-(x:ℂ))^(v-1)
  have hi : IntervalIntegrable f volume 0 1 := Complex.betaIntegral_convergent hu hv
  have hf : Integrable f lineMeasure := hi.1.mono_set Ioo_subset_Ioc_self
  have he : (fun x => Complex.reCLM (f x)) =ᵐ[lineMeasure]
      (fun x : ℝ => x^a * (1-x)^b) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := D) measurableSet_Ioo] with x hx
    change (f x).re = _
    rw [show f x = ((x^a * (1-x)^b : ℝ) : ℂ) from complex_power_pair a b hx]
    simp
  refine ⟨(Complex.reCLM.integrable_comp hf).congr he, ?_⟩
  rw [← integral_congr_ae he, Complex.reCLM.integral_comp_comm hf]
  have h := Complex.betaIntegral_eq_Gamma_mul_div u v hu hv
  change (∫ x in (0:ℝ)..1, f x) = _ at h
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at h
  change (∫ x, f x ∂lineMeasure) = _ at h
  rw [h]
  unfold ProbabilityTheory.beta
  dsimp [u,v]
  rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]

lemma weight_integral (e : Powers) (he : ∀ j, -1 < e j) :
    Integrable (weight e) squareMeasure ∧
    (∫ z, weight e z ∂squareMeasure) =
      ProbabilityTheory.beta (e 0+1) (e 1+1) * ProbabilityTheory.beta (e 2+1) (e 3+1) := by
  obtain ⟨hi,h⟩ := beta_pair (e 0) (e 1) (he 0) (he 1)
  obtain ⟨hj,h'⟩ := beta_pair (e 2) (e 3) (he 2) (he 3)
  refine ⟨hi.mul_prod hj, ?_⟩
  unfold weight
  rw [squareMeasure, integral_prod _ (hi.mul_prod hj)]
  simp only [integral_const_mul, h', integral_mul_const, h]

lemma base_le (p : Surface) (i : Fin 3) (j : Fin 4) :
    base p j ≤ exponents p i j := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

lemma base_gt (p : Surface) (hp : p.Positive) (j : Fin 4) : -1 < base p j := by
  rcases hp with ⟨_,_,_,ha,hb,hc⟩
  unfold base
  apply lt_min
  · fin_cases j
    · change -1 < (0 : ℝ)
      linarith
    · change -1 < (p.β+p.γ-1 : ℝ)
      linarith
    · change -1 < (p.β-1 : ℝ)
      linarith
    · change -1 < (p.γ-1 : ℝ)
      linarith
  · apply lt_min
    · fin_cases j
      · change -1 < (p.α-1 : ℝ)
        linarith
      · change -1 < (p.γ : ℝ)
        linarith
      · change -1 < (0 : ℝ)
        linarith
      · change -1 < (p.γ-1 : ℝ)
        linarith
    · fin_cases j
      · change -1 < (p.α-1 : ℝ)
        linarith
      · change -1 < (p.β : ℝ)
        linarith
      · change -1 < (p.β-1 : ℝ)
        linarith
      · change -1 < (0 : ℝ)
        linarith

lemma shift_nonneg (p : Surface) (i : Fin 3) (j : Fin 4) : 0 ≤ shift p i j :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (base_le p i j))

lemma scale_pos (p : Surface) (hp : p.Positive) : 0 < scaleSq p := by
  rcases hp with ⟨ha,hb,hc,hα,hβ,hγ⟩
  rw [scaleSq, Fin.sum_univ_three]
  change 0 < (p.b*p.β*p.c*p.γ)^2 + (p.a*p.α*p.c*p.γ)^2 + (p.a*p.α*p.b*p.β)^2
  positivity

noncomputable def coefficient (p : Surface) (i : Fin 3) : ℝ :=
  (factors p i)^2 / scaleSq p

noncomputable def normalized (p : Surface) (z : ℝ × ℝ) : ℝ :=
  ∑ i : Fin 3, coefficient p i * weight (shift p i) z

lemma weight_nonneg (e : Powers) {z : ℝ × ℝ} (hz : z ∈ D ×ˢ D) : 0 ≤ weight e z := by
  have hs : 0 < z.1 := hz.1.1
  have ht : 0 < z.2 := hz.2.1
  have hs' : 0 < 1-z.1 := sub_pos.mpr hz.1.2
  have ht' : 0 < 1-z.2 := sub_pos.mpr hz.2.2
  unfold weight
  positivity

lemma weight_le_one (e : Powers) (he : ∀ j, 0 ≤ e j) {z : ℝ × ℝ}
    (hz : z ∈ D ×ˢ D) : weight e z ≤ 1 := by
  have hs : 0 ≤ z.1 := hz.1.1.le
  have ht : 0 ≤ z.2 := hz.2.1.le
  have hs' : 0 ≤ 1-z.1 := sub_nonneg.mpr hz.1.2.le
  have ht' : 0 ≤ 1-z.2 := sub_nonneg.mpr hz.2.2.le
  have h (x r : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hr : 0 ≤ r) :
      x ^ r ≤ 1 := Real.rpow_le_one hx hx' hr
  have hm (x y : ℝ) (hx : x ≤ 1) (hy : y ≤ 1) (hy' : 0 ≤ y) : x*y ≤ 1 := by
    simpa using mul_le_mul hx hy hy' (by norm_num : (0:ℝ) ≤ 1)
  unfold weight
  apply hm
  · exact hm _ _ (h _ _ hs hz.1.2.le (he 0)) (h _ _ hs' (by linarith) (he 1)) (by positivity)
  · exact hm _ _ (h _ _ ht hz.2.2.le (he 2)) (h _ _ ht' (by linarith) (he 3)) (by positivity)
  · positivity

lemma normalized_mem (p : Surface) (hp : p.Positive) {z : ℝ × ℝ}
    (hz : z ∈ D ×ˢ D) : normalized p z ∈ I := by
  have hc (i : Fin 3) : 0 ≤ coefficient p i :=
    div_nonneg (sq_nonneg _) (scale_pos p hp).le
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (weight_nonneg _ hz)
  · calc
      normalized p z ≤ ∑ i : Fin 3, coefficient p i := by
        apply Finset.sum_le_sum
        intro i _
        simpa using mul_le_mul_of_nonneg_left (weight_le_one _ (shift_nonneg p i) hz) (hc i)
      _ = 1 := by
        simp only [coefficient, ← Finset.sum_div]
        exact div_self (scale_pos p hp).ne'

lemma weight_add (e f : Powers) {z : ℝ × ℝ} (hz : z ∈ D ×ˢ D) :
    weight (e+f) z = weight e z * weight f z := by
  simp only [weight, Pi.add_apply, Real.rpow_add hz.1.1, Real.rpow_add hz.2.1,
    Real.rpow_add (sub_pos.mpr hz.1.2), Real.rpow_add (sub_pos.mpr hz.2.2)]
  ring

lemma normalized_density (p : Surface) (hp : p.Positive) {s t : ℝ}
    (hs : s ∈ D) (ht : t ∈ D) :
    areaDensity p s t = sqrt (scaleSq p) *
      (weight (base p) (s,t) * sqrt (normalized p (s,t))) := by
  have hz : (s,t) ∈ D ×ˢ D := ⟨hs,ht⟩
  have hs' := scale_pos p hp
  have h (i : Fin 3) :
      weight (exponents p i) (s,t)^2 =
        weight (base p) (s,t)^2 * weight (shift p i) (s,t) := by
    have hex : exponents p i + exponents p i = (base p + base p) + shift p i := by
      funext j
      simp only [Pi.add_apply, shift]
      ring
    have hh := congrArg (fun e => weight e (s,t)) hex
    simpa only [weight_add _ _ hz, pow_two] using hh
  rw [density p hs ht]
  have he : (∑ i : Fin 3, (factors p i * weight (exponents p i) (s,t))^2) =
      scaleSq p * (weight (base p) (s,t)^2 * normalized p (s,t)) := by
    simp only [normalized, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, h, coefficient]
    field_simp
  rw [he, Real.sqrt_mul hs'.le, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (weight_nonneg _ hz)]

lemma weight_measurable (e : Powers) : Measurable (weight e) := by
  unfold weight
  exact ((measurable_fst.pow measurable_const).mul
    ((measurable_const.sub measurable_fst).pow measurable_const)).mul
    ((measurable_snd.pow measurable_const).mul
    ((measurable_const.sub measurable_snd).pow measurable_const))

lemma normalized_measurable (p : Surface) : Measurable (normalized p) := by
  unfold normalized
  exact Finset.measurable_sum _ fun i _ => measurable_const.mul (weight_measurable _)

lemma power_integrable (p : Surface) (hp : p.Positive) (e : Powers)
    (he : ∀ j, -1 < e j) (n : ℕ) :
    Integrable (fun z => weight e z * normalized p z ^ n) squareMeasure := by
  apply (weight_integral e he).1.mono'
    ((weight_measurable e).mul ((normalized_measurable p).pow_const n)).aestronglyMeasurable
  filter_upwards [ae_square] with z hz
  have hw := weight_nonneg e hz
  have hq := normalized_mem p hp hz
  change ‖weight e z * normalized p z ^ n‖ ≤ weight e z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (pow_nonneg hq.1 _))]
  simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hq.1 hq.2 (n := n)) hw

lemma moment_integral (p : Surface) (hp : p.Positive) (n : ℕ)
    (e : Powers) (he : ∀ j, -1 < e j) :
    moment p n e = ∫ z, weight e z * normalized p z ^ n ∂squareMeasure := by
  induction n generalizing e with
  | zero =>
    simpa only [moment, pow_zero, mul_one] using (weight_integral e he).2.symm
  | succ n ih =>
    have he' (i : Fin 3) (j : Fin 4) : -1 < (e + shift p i) j :=
      (he j).trans_le (le_add_of_nonneg_right (shift_nonneg p i j))
    calc
      moment p (n+1) e =
          ∑ i : Fin 3, ∫ z, coefficient p i *
            (weight (e+shift p i) z * normalized p z ^ n) ∂squareMeasure := by
        simp only [moment, integral_const_mul, ih _ (he' _), coefficient]
      _ = ∫ z, ∑ i : Fin 3, coefficient p i *
            (weight (e+shift p i) z * normalized p z ^ n) ∂squareMeasure := by
        symm
        exact integral_finsetSum _ fun i _ =>
          (power_integrable p hp _ (he' i) n).const_mul _
      _ = ∫ z, weight e z * normalized p z ^ (n+1) ∂squareMeasure := by
        apply integral_congr_ae
        filter_upwards [ae_square] with z hz
        rw [pow_succ, ← mul_assoc]
        conv_rhs =>
          arg 2
          unfold normalized
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [weight_add _ _ hz]
        ring

lemma polynomial_integral (p : Surface) (hp : p.Positive) (P : ℝ[X]) :
    P.sum (fun k c => c * moment p k (base p)) =
      ∫ z, weight (base p) z * P.eval (normalized p z) ∂squareMeasure := by
  classical
  calc
    _ = ∑ k ∈ P.support, ∫ z, P.coeff k *
          (weight (base p) z * normalized p z ^ k) ∂squareMeasure := by
      simp only [Polynomial.sum, integral_const_mul, moment_integral p hp _ _ (base_gt p hp)]
    _ = ∫ z, ∑ k ∈ P.support, P.coeff k *
          (weight (base p) z * normalized p z ^ k) ∂squareMeasure := by
      symm
      exact integral_finsetSum _ fun k _ =>
        (power_integrable p hp _ (base_gt p hp) k).const_mul _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with z
      simp only [Polynomial.eval_eq_sum, Polynomial.sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

noncomputable def sqrtMap : C(↑I, ℝ) :=
  ⟨fun x => sqrt (x : ℝ), Real.continuous_sqrt.comp continuous_subtype_val⟩

lemma approx_eval (n : ℕ) (x : ↑I) :
    (approxPoly n).eval (x : ℝ) = bernsteinApproximation n sqrtMap x := by
  simp only [approxPoly, bernsteinApproximation, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, ContinuousMap.sum_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  change sqrt ((k : ℝ)/n) * (bernsteinPolynomial ℝ n k).eval (x : ℝ) =
    (bernsteinPolynomial ℝ n k).eval (x : ℝ) * sqrt ((k : ℝ)/n)
  ring

lemma integral_limit (p : Surface) (hp : p.Positive) :
    Tendsto (fun n => ∫ z, weight (base p) z * (approxPoly n).eval (normalized p z)
      ∂squareMeasure) atTop
      (𝓝 (∫ z, weight (base p) z * sqrt (normalized p z) ∂squareMeasure)) := by
  have hconv := bernsteinApproximation_uniform sqrtMap
  have hw := (weight_integral (base p) (base_gt p hp)).1
  apply tendsto_integral_filter_of_dominated_convergence (fun z => 2 * weight (base p) z)
  · exact Eventually.of_forall fun n => ((weight_measurable _).mul
      ((approxPoly n).continuous.measurable.comp (normalized_measurable p))).aestronglyMeasurable
  · obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hconv 1 zero_lt_one
    filter_upwards [eventually_ge_atTop N] with n hn
    filter_upwards [ae_square] with z hz
    let x : ↑I := ⟨normalized p z, normalized_mem p hp hz⟩
    have hd := (ContinuousMap.dist_apply_le_dist
      (f := bernsteinApproximation n sqrtMap) (g := sqrtMap) x).trans_lt (hN n hn)
    rw [← approx_eval, Real.dist_eq] at hd
    change |(approxPoly n).eval (normalized p z) - sqrt (normalized p z)| < 1 at hd
    have hs : sqrt (normalized p z) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt (normalized_mem p hp hz).2
    have hs' := Real.sqrt_nonneg (normalized p z)
    have hnorm : |(approxPoly n).eval (normalized p z)| ≤ 2 := by
      obtain ⟨h₁,h₂⟩ := abs_lt.mp hd
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ hz),
      mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left hnorm (weight_nonneg _ hz)
  · exact hw.const_mul _
  · filter_upwards [ae_square] with z hz
    let x : ↑I := ⟨normalized p z, normalized_mem p hp hz⟩
    have hx : Tendsto (fun n => (approxPoly n).eval (normalized p z)) atTop
        (𝓝 (sqrt (normalized p z))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hconv ε hε
      refine ⟨N, fun n hn => ?_⟩
      have hd := (ContinuousMap.dist_apply_le_dist
        (f := bernsteinApproximation n sqrtMap) (g := sqrtMap) x).trans_lt (hN n hn)
      rw [← approx_eval] at hd
      exact hd
    exact tendsto_const_nhds.mul hx

lemma area_integral (p : Surface) (hp : p.Positive) :
    area p = (8 * sqrt (scaleSq p)) *
      ∫ z, weight (base p) z * sqrt (normalized p z) ∂squareMeasure := by
  let f := fun z => weight (base p) z * sqrt (normalized p z)
  have hf : Integrable f squareMeasure := by
    apply (weight_integral _ (base_gt p hp)).1.mono'
    · exact ((weight_measurable _).mul
        (Real.continuous_sqrt.measurable.comp (normalized_measurable p))).aestronglyMeasurable
    · filter_upwards [ae_square] with z hz
      have hw := weight_nonneg (base p) hz
      have hs : sqrt (normalized p z) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt (normalized_mem p hp hz).2
      change ‖weight (base p) z * sqrt (normalized p z)‖ ≤ weight (base p) z
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw (Real.sqrt_nonneg _))]
      simpa using mul_le_mul_of_nonneg_left hs hw
  change 8 * (∫ s, ∫ t, areaDensity p s t ∂lineMeasure ∂lineMeasure) = _
  rw [squareMeasure, integral_prod f hf]
  rw [mul_assoc]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := D) measurableSet_Ioo] with s hs
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := D) measurableSet_Ioo] with t ht
  exact normalized_density p hp hs ht

end Mo349306

theorem OMA.solution : type_of% @OMA.S_mo_349306.main := by
  intro p hp
  refine ⟨Mo349306.chart_image p hp, ?_⟩
  rw [Mo349306.area_integral p hp]
  change Tendsto (fun n => (8 * sqrt (scaleSq p)) *
    (approxPoly n).sum (fun k c => c * moment p k (base p))) atTop _
  simpa only [Mo349306.polynomial_integral p hp] using
    (Mo349306.integral_limit p hp).const_mul (8 * sqrt (scaleSq p))
