import OMAStatements.S_mo_452277
open OMA.S_mo_452277
open MeasureTheory Set Complex Filter
open scoped ENNReal NNReal

private lemma radial1 (c : ℂ) (d : ℝ) (hc : 1 < c.re) (hd : 0 < d) :
    (∫ r : ℝ in Ioi 0, (r : ℂ) * (↑(r^2+d) : ℂ)^(-c)) =
      (d : ℂ)^(1-c) / (2*(c-1)) := by
  let f : ℝ → ℝ := fun r => r^2+d
  have hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt f (2*r) (Ioi 0) r := by
    intro r hr
    exact (by simpa [f] using (((hasDerivAt_id r).pow 2).add_const d) : HasDerivAt f (2*r) r).hasDerivWithinAt
  have hi : InjOn f (Ioi 0) := by
    intro x hx y hy h
    change 0 < x at hx
    change 0 < y at hy
    dsimp [f] at h
    nlinarith
  have hs : f '' Ioi 0 = Ioi d := by
    ext x
    constructor
    · rintro ⟨r, hr, rfl⟩
      change 0 < r at hr
      change d < r^2+d
      nlinarith
    · intro hx
      change d < x at hx
      exact ⟨Real.sqrt (x-d), Real.sqrt_pos.2 (by linarith), by
        dsimp [f]
        rw [Real.sq_sqrt (by linarith : 0 ≤ x-d)]
        ring⟩
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf hi
    (fun x : ℝ => (x : ℂ)^(-c))
  rw [hs] at h
  have he : (∫ r : ℝ in Ioi 0, |2*r| • (↑(f r) : ℂ)^(-c)) =
      2 * ∫ r : ℝ in Ioi 0, (r : ℂ) * (↑(r^2+d) : ℂ)^(-c) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change 0 < r at hr
    change |2*r| • (↑(f r) : ℂ)^(-c) = _
    rw [abs_of_pos (by positivity), Complex.real_smul]
    push_cast
    simp [f, mul_assoc]
  rw [he, integral_Ioi_cpow_of_lt (by simp; linarith) hd] at h
  have hc' : c - 1 ≠ 0 := by
    intro z
    have := congrArg Complex.re z
    simp at this
    linarith
  rw [show -c+1 = 1-c by ring, show 1-c = -(c-1) by ring, div_neg, neg_div, neg_neg] at h
  rw [show 1-c = -(c-1) by ring]
  rw [mul_comm (2 : ℂ), div_mul_eq_div_div, h]
  ring

private lemma radial2 (c : ℂ) (d : ℝ) (hc : 1 < c.re) (hd : 0 < d) :
    (∫ p : ℝ × ℝ, (↑(p.1^2+p.2^2+d) : ℂ)^(-c)) =
      (Real.pi : ℂ) / (c-1) * (d : ℂ)^(1-c) := by
  rw [← integral_comp_polarCoord_symm]
  have h : (∫ p : ℝ × ℝ in polarCoord.target,
      p.1 • (↑((polarCoord.symm p).1^2+(polarCoord.symm p).2^2+d) : ℂ)^(-c)) =
      ∫ p : ℝ × ℝ in polarCoord.target, (p.1 : ℂ) * (↑(p.1^2+d) : ℂ)^(-c) := by
    apply setIntegral_congr_fun
    · exact polarCoord.open_target.measurableSet
    intro p hp
    change p.1 • (↑((polarCoord.symm p).1^2+(polarCoord.symm p).2^2+d) : ℂ)^(-c) = _
    rw [Complex.real_smul]
    congr 3
    change (p.1 * Real.cos p.2)^2 + (p.1 * Real.sin p.2)^2 + d = _
    linear_combination p.1^2 * (Real.sin_sq_add_cos_sq p.2)
  rw [h, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hp := integral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioo (-Real.pi) Real.pi))
    (fun r : ℝ => (r : ℂ) * (↑(r^2+d) : ℂ)^(-c)) (fun _ : ℝ => (1 : ℂ))
  simp only [mul_one] at hp
  rw [hp, radial1 c d hc hd]
  simp [measureReal_def, Real.volume_Ioo, Complex.real_smul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private noncomputable def weight (a b : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ)^(a-1) * (↑(1-t : ℝ) : ℂ)^(b-1)

private noncomputable def kernel (a b : ℂ) (t : ℝ) (p : ℝ × ℝ) : ℂ :=
  weight a b t * (↑(t*(p.1^2+p.2^2)+(1-t)*((1-p.1)^2+p.2^2) : ℝ) : ℂ)^(-(a+b))

private lemma betaSet (a b : ℂ) :
    (∫ t : ℝ in Ioo 0 1, weight a b t) = Complex.betaIntegral a b := by
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  simp [weight]

private lemma kernelPlane (a b : ℂ) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hc : 1 < (a+b).re) :
    (∫ p : ℝ × ℝ, kernel a b t p) = (Real.pi : ℂ)/(a+b-1) * weight (1-b) (1-a) t := by
  have ht0 := ht.1
  have ht1 : 0 < 1-t := sub_pos.mpr ht.2
  unfold kernel
  rw [integral_const_mul]
  have h : (∫ p : ℝ × ℝ, (↑(t*(p.1^2+p.2^2)+(1-t)*((1-p.1)^2+p.2^2) : ℝ) : ℂ)^(-(a+b))) =
      ∫ p : ℝ × ℝ, (↑(p.1^2+p.2^2+t*(1-t) : ℝ) : ℂ)^(-(a+b)) := by
    rw [← integral_sub_right_eq_self (fun p : ℝ × ℝ => (↑(p.1^2+p.2^2+t*(1-t) : ℝ) : ℂ)^(-(a+b))) (1-t,0)]
    congr 1
    ext1 p
    have e : t*(p.1^2+p.2^2)+(1-t)*((1-p.1)^2+p.2^2) =
        (p.1-(1-t))^2 + (p.2-0)^2+t*(1-t) := by ring
    rw [e]
    rfl
  rw [h, radial2 _ _ hc (mul_pos ht0 ht1), Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg ht0.le ht1.le]
  unfold weight
  have h₀ : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have h₁ : (↑(1-t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht1.ne'
  calc
    _ = (Real.pi : ℂ)/(a+b-1) *
        (((t : ℂ)^(a-1) * (t : ℂ)^(1-(a+b))) *
         ((↑(1-t : ℝ) : ℂ)^(b-1) * (↑(1-t : ℝ) : ℂ)^(1-(a+b)))) := by ring
    _ = _ := by
      rw [← Complex.cpow_add _ _ h₀, ← Complex.cpow_add _ _ h₁]
      congr 2 <;> ring

private lemma castDivPower (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) (z : ℂ) :
    (↑(x/y) : ℂ)^z = (x : ℂ)^z / (y : ℂ)^z := by
  have h : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx (inv_nonneg.mpr hy.le),
    Complex.ofReal_inv, Complex.inv_cpow, div_eq_mul_inv]
  rw [Complex.arg_ofReal_of_nonneg hy.le]
  exact Real.pi_ne_zero.symm

private lemma feynman (a b : ℂ) (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    (∫ t : ℝ in Ioo 0 1, weight a b t * (↑(A*t+B*(1-t)) : ℂ)^(-(a+b))) =
      Complex.betaIntegral a b * (A : ℂ)^(-a) * (B : ℂ)^(-b) := by
  let D : ℝ → ℝ := fun t => A*t+B*(1-t)
  let f : ℝ → ℝ := fun t => A*t/D t
  have hd : ∀ t ∈ Ioo (0:ℝ) 1, 0 < D t := by
    intro t ht
    exact add_pos (mul_pos hA ht.1) (mul_pos hB (sub_pos.mpr ht.2))
  have hf : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivWithinAt f (A*B/(D t)^2) (Ioo 0 1) t := by
    intro t ht
    have hnum : HasDerivAt (fun s : ℝ => A*s) A t := by
      simpa using (hasDerivAt_id t).const_mul A
    have hden : HasDerivAt D (A-B) t := by
      simpa [D, Pi.add_def, sub_eq_add_neg] using hnum.add (((hasDerivAt_id t).const_sub 1).const_mul B)
    have hh := (hnum.div hden (hd t ht).ne').hasDerivWithinAt (s := Ioo (0:ℝ) 1)
    have he : (A * D t - A*t*(A-B))/(D t)^2 = A*B/(D t)^2 := by
      congr 1
      dsimp [D]
      ring
    rw [← he]
    exact hh
  have hi : InjOn f (Ioo (0:ℝ) 1) := by
    intro x hx y hy h
    have e := (div_eq_div_iff (hd x hx).ne' (hd y hy).ne').mp h
    have e' : (A*B)*(x-y) = 0 := by
      dsimp [D] at e
      linear_combination e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e').resolve_left (mul_ne_zero hA.ne' hB.ne'))
  have hsub : ∀ t ∈ Ioo (0:ℝ) 1, 1-f t = B*(1-t)/D t := by
    intro t ht
    dsimp [f]
    field_simp [(hd t ht).ne']
    simp [D]
  have hs : f '' Ioo (0:ℝ) 1 = Ioo 0 1 := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨div_pos (mul_pos hA ht.1) (hd t ht),
        sub_pos.mp (hsub t ht ▸ div_pos (mul_pos hB (sub_pos.mpr ht.2)) (hd t ht))⟩
    · intro hs
      have hE : 0 < A*(1-s)+B*s := add_pos (mul_pos hA (sub_pos.mpr hs.2)) (mul_pos hB hs.1)
      let t := B*s/(A*(1-s)+B*s)
      have ht : t ∈ Ioo (0:ℝ) 1 := ⟨div_pos (mul_pos hB hs.1) hE,
        (div_lt_one hE).2 (by linarith [mul_pos hA (sub_pos.mpr hs.2)])⟩
      refine ⟨t, ht, ?_⟩
      apply (div_eq_iff (hd t ht).ne').2
      dsimp [t, D]
      field_simp [hE.ne']
      ring
  have ha : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hb : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  have hpa : (A : ℂ)^(a-1) * A = (A : ℂ)^a := by
    calc
      _ = (A : ℂ)^(a-1) * (A : ℂ)^(1:ℂ) := by rw [Complex.cpow_one]
      _ = _ := by rw [← Complex.cpow_add _ _ ha, sub_add_cancel]
  have hpb : (B : ℂ)^(b-1) * B = (B : ℂ)^b := by
    calc
      _ = (B : ℂ)^(b-1) * (B : ℂ)^(1:ℂ) := by rw [Complex.cpow_one]
      _ = _ := by rw [← Complex.cpow_add _ _ hb, sub_add_cancel]
  have hpoint : ∀ t ∈ Ioo (0:ℝ) 1, |A*B/(D t)^2| • weight a b (f t) =
       ((A : ℂ)^a * (B : ℂ)^b) * (weight a b t * (↑(D t) : ℂ)^(-(a+b))) := by
    intro t ht
    have hp := hd t ht
    have hdc : (D t : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    have hprod : (D t : ℂ)^2 * (D t : ℂ)^(a-1) * (D t : ℂ)^(b-1) =
        (D t : ℂ)^(a+b) := by
      rw [← Complex.cpow_natCast (D t : ℂ) 2, ← Complex.cpow_add _ _ hdc,
        ← Complex.cpow_add _ _ hdc]
      congr 1
      push_cast
      ring
    rw [abs_of_pos (by positivity), Complex.real_smul, weight, hsub t ht]
    change (↑(A*B/(D t)^2) : ℂ) *
      ((↑(A*t/D t) : ℂ)^(a-1) * (↑(B*(1-t)/D t) : ℂ)^(b-1)) = _
    rw [castDivPower _ _ (mul_nonneg hA.le ht.1.le) hp,
      castDivPower _ _ (mul_nonneg hB.le (sub_nonneg.mpr ht.2.le)) hp]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [Complex.mul_cpow_ofReal_nonneg hA.le ht.1.le,
      Complex.mul_cpow_ofReal_nonneg hB.le (sub_nonneg.mpr ht.2.le)]
    rw [weight, Complex.cpow_neg, ← hprod, ← hpa, ← hpb]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hf hi (weight a b)
  rw [hs, betaSet] at h
  have h' : (∫ t : ℝ in Ioo 0 1, |A*B/(D t)^2| • weight a b (f t)) =
      ((A : ℂ)^a * (B : ℂ)^b) *
        ∫ t : ℝ in Ioo 0 1, weight a b t * (↑(D t) : ℂ)^(-(a+b)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo hpoint
  rw [h'] at h
  change (∫ t : ℝ in Ioo 0 1, weight a b t * (↑(D t) : ℂ)^(-(a+b))) = _
  rw [h, Complex.cpow_neg, Complex.cpow_neg]
  have ha' := (Complex.cpow_ne_zero_iff.mpr (Or.inl ha) : (A : ℂ)^a ≠ 0)
  have hb' := (Complex.cpow_ne_zero_iff.mpr (Or.inl hb) : (B : ℂ)^b ≠ 0)
  field_simp

private lemma weight_ne (a b : ℂ) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    weight a b t ≠ 0 := by
  have ha : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
  have hb : (↑(1-t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.mpr ht.2).ne'
  exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl ha))
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hb))

private lemma planeInt (a b : ℂ) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (hc : 1 < (a+b).re) :
    Integrable (kernel a b t) := by
  apply Integrable.of_integral_ne_zero
  rw [kernelPlane a b t ht hc]
  have h : a+b-1 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp at this hc
    linarith
  exact mul_ne_zero (div_ne_zero (by exact_mod_cast Real.pi_ne_zero) h) (weight_ne _ _ _ ht)

private lemma normKernel (a b : ℂ) (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) (p : ℝ × ℝ) :
    ‖kernel a b t p‖ = (kernel (↑a.re) (↑b.re) t p).re := by
  let d : ℝ := t*(p.1^2+p.2^2)+(1-t)*((1-p.1)^2+p.2^2)
  have ht0 := ht.1
  have ht1 := sub_pos.mpr ht.2
  have hd : 0 < d := by
    have e : d = (p.1-(1-t))^2 + p.2^2 + t*(1-t) := by dsimp [d]; ring
    rw [e]
    positivity
  change ‖((t : ℂ)^(a-1) * (↑(1-t : ℝ) : ℂ)^(b-1)) * (d : ℂ)^(-(a+b))‖ =
    (((t : ℂ)^((a.re : ℂ)-1) * (↑(1-t : ℝ) : ℂ)^((b.re : ℂ)-1)) * (d : ℂ)^(-((a.re : ℂ)+(b.re : ℂ)))).re
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
    Complex.norm_cpow_eq_rpow_re_of_pos ht1, Complex.norm_cpow_eq_rpow_re_of_pos hd,
    Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.add_re]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    ← Complex.ofReal_add, ← Complex.ofReal_neg, ← Complex.ofReal_cpow ht0.le,
    ← Complex.ofReal_cpow ht1.le, ← Complex.ofReal_cpow hd.le, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma betaInt (a b : ℂ) (ha : 0 < a.re) (hb : 0 < b.re) :
    IntegrableOn (weight a b) (Ioo (0:ℝ) 1) := by
  apply Integrable.of_integral_ne_zero
  rw [betaSet, Complex.betaIntegral_eq_Gamma_mul_div _ _ ha hb]
  exact div_ne_zero (mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos ha)
    (Complex.Gamma_ne_zero_of_re_pos hb)) (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))

private lemma measurablePower {X : Type*} [MeasurableSpace X] {f : X → ℂ}
    (hf : Measurable f) (z : ℂ) : Measurable (fun x => f x ^ z) := by
  by_cases hz : z = 0
  · simp [hz]
  simp only [Complex.cpow_def, if_neg hz]
  exact Measurable.ite (hf (measurableSet_singleton (0 : ℂ))) measurable_const
    (Complex.continuous_exp.measurable.comp ((Complex.measurable_log.comp hf).mul_const z))

private lemma kernelInt (a b : ℂ) (ha : a.re < 1) (hb : b.re < 1) (hc : 1 < (a+b).re) :
    Integrable (Function.uncurry (kernel a b)) ((volume.restrict (Ioo (0:ℝ) 1)).prod volume) := by
  have hm : Measurable (Function.uncurry (kernel a b)) := by
    unfold Function.uncurry kernel weight
    exact (measurablePower (by fun_prop) _ |>.mul (measurablePower (by fun_prop) _)).mul
      (measurablePower (by fun_prop) _)
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with t ht
    exact planeInt a b t ht hc
  · let ar : ℂ := ↑a.re
    let br : ℂ := ↑b.re
    let k : ℂ := (Real.pi : ℂ)/(ar+br-1)
    have hcr : 1 < (ar+br).re := by simpa [ar, br, Complex.add_re] using hc
    have hbeta := betaInt (1-br) (1-ar) (by simpa [br, Complex.sub_re] using sub_pos.mpr hb)
      (by simpa [ar, Complex.sub_re] using sub_pos.mpr ha)
    have hint : IntegrableOn (fun t => (k * weight (1-br) (1-ar) t).re) (Ioo (0:ℝ) 1) :=
      (hbeta.const_mul k).re
    apply hint.congr
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 1))] with t ht
    have hp := planeInt ar br t ht hcr
    have he := integral_re hp
    change (∫ p : ℝ × ℝ, (kernel ar br t p).re) = (∫ p : ℝ × ℝ, kernel ar br t p).re at he
    rw [kernelPlane ar br t ht hcr] at he
    rw [← he]
    exact integral_congr_ae (Eventually.of_forall fun p => (normKernel a b t ht p).symm)

private lemma planeBeta (a b : ℂ) (ha : a.re < 1) (hb : b.re < 1) (hc : 1 < (a+b).re) :
    Complex.betaIntegral a b *
      (∫ p : ℝ × ℝ, ((p.1^2+p.2^2 : ℝ) : ℂ)^(-a) *
        ((((1-p.1)^2+p.2^2 : ℝ)) : ℂ)^(-b)) =
    (Real.pi : ℂ)/(a+b-1) * Complex.betaIntegral (1-b) (1-a) := by
  rw [← integral_const_mul, ← betaSet (1-b) (1-a), ← integral_const_mul]
  have hp (q : ℝ × ℝ) : ∀ᵐ p : ℝ × ℝ ∂volume, p ≠ q := by
    rw [ae_iff]
    simpa using (measure_singleton q : volume {q} = 0)
  calc
    _ = ∫ p : ℝ × ℝ, ∫ t : ℝ in Ioo 0 1, kernel a b t p := by
      apply integral_congr_ae
      filter_upwards [hp (0,0), hp (1,0)] with p hp0 hp1
      have hA : 0 < p.1^2+p.2^2 := by
        by_contra! h
        have h₁ : p.1^2 ≤ 0 := by nlinarith [sq_nonneg p.2]
        have h₂ : p.2^2 ≤ 0 := by nlinarith [sq_nonneg p.1]
        exact hp0 (Prod.ext (by nlinarith [sq_nonneg (p.1 - 1), sq_nonneg (p.1 + 1), sq_eq_zero_iff.mp (le_antisymm h₁ (sq_nonneg _))])
          (sq_eq_zero_iff.mp (le_antisymm h₂ (sq_nonneg _))))
      have hB : 0 < (1-p.1)^2+p.2^2 := by
        by_contra! h
        have h₁ : (1-p.1)^2 ≤ 0 := by nlinarith [sq_nonneg p.2]
        have h₂ : p.2^2 ≤ 0 := by nlinarith [sq_nonneg (1-p.1)]
        have h₃ := sq_eq_zero_iff.mp (le_antisymm h₁ (sq_nonneg _))
        exact hp1 (Prod.ext (by simp; linarith) (sq_eq_zero_iff.mp (le_antisymm h₂ (sq_nonneg _))))
      simpa only [kernel, mul_comm (p.1^2+p.2^2) _, mul_comm ((1-p.1)^2+p.2^2) _, mul_assoc] using
        (feynman a b _ _ hA hB).symm
    _ = (∫ t : ℝ in Ioo 0 1, ∫ p : ℝ × ℝ, kernel a b t p) :=
      (integral_integral_swap (kernelInt a b ha hb hc)).symm
    _ = _ := setIntegral_congr_fun measurableSet_Ioo fun t ht => kernelPlane a b t ht hc

private lemma reflectSin (z : ℂ) (h : 0 < z.re) (h' : z.re < 1) :
    Complex.sin ((Real.pi : ℂ)*z) =
      (Real.pi : ℂ)/(Complex.Gamma z * Complex.Gamma (1-z)) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hG := mul_ne_zero (Complex.Gamma_ne_zero_of_re_pos h)
    (Complex.Gamma_ne_zero_of_re_pos (s := 1-z) (by simp; linarith))
  have hr := Complex.Gamma_mul_Gamma_one_sub z
  have hs : Complex.sin ((Real.pi : ℂ)*z) ≠ 0 := by
    intro e
    rw [e, div_zero] at hr
    exact hG hr
  apply (eq_div_iff hG).2
  calc
    _ = (Complex.Gamma z * Complex.Gamma (1-z)) * Complex.sin ((Real.pi : ℂ)*z) := mul_comm _ _
    _ = _ := (eq_div_iff hs).1 hr

theorem OMA.solution : type_of% @OMA.S_mo_452277.main := by
  intro α β hα hβ hsum
  have hsum' : α.re + β.re < 1 := by simpa only [Complex.add_re] using hsum
  have ha : α.re < 1 := by linarith
  have hb : β.re < 1 := by linarith
  have hpos : 0 < (α+β).re := by simp; linarith
  let a := 1-α
  let b := 1-β
  have ha₀ : 0 < a.re := by simp [a]; linarith
  have hb₀ : 0 < b.re := by simp [b]; linarith
  have ha₁ : a.re < 1 := by simp [a]; linarith
  have hb₁ : b.re < 1 := by simp [b]; linarith
  have hc : 1 < (a+b).re := by simp [a,b]; linarith
  have h := planeBeta a b ha₁ hb₁ hc
  have e₁ : -a = α-1 := by dsimp [a]; ring
  have e₂ : -b = β-1 := by dsimp [b]; ring
  have e₃ : a+b-1 = 1-(α+β) := by dsimp [a,b]; ring
  have e₄ : a+b = (1-(α+β))+1 := by dsimp [a,b]; ring
  have e₅ : 1-b = β := by dsimp [b]; ring
  have e₆ : 1-a = α := by dsimp [a]; ring
  have h₀ : 0 < (1-(α+β)).re := by simp; linarith
  have hn : 1-(α+β) ≠ 0 := by
    intro e
    rw [e, Complex.zero_re] at h₀
    exact (lt_irrefl _) h₀
  have hGa := Complex.Gamma_ne_zero_of_re_pos ha₀
  have hGb := Complex.Gamma_ne_zero_of_re_pos hb₀
  have hGα := Complex.Gamma_ne_zero_of_re_pos hα
  have hGβ := Complex.Gamma_ne_zero_of_re_pos hβ
  have hGs := Complex.Gamma_ne_zero_of_re_pos hpos
  have hGc := Complex.Gamma_ne_zero_of_re_pos h₀
  have hGst := Complex.Gamma_ne_zero_of_re_pos (s := β+α) (by rwa [add_comm])
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hbeta : a.betaIntegral b ≠ 0 := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ ha₀ hb₀, e₄, Complex.Gamma_add_one _ hn]
    exact div_ne_zero (mul_ne_zero hGa hGb) (mul_ne_zero hn hGc)
  apply (mul_left_cancel₀ hbeta)
  rw [← e₁, ← e₂, h, e₃, e₅, e₆]
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ ha₀ hb₀, e₄, Complex.Gamma_add_one _ hn,
    Complex.betaIntegral_eq_Gamma_mul_div _ _ hα hβ, Complex.betaIntegral_eq_Gamma_mul_div _ _ hβ hα,
    add_comm β α, reflectSin α hα ha, reflectSin β hβ hb, reflectSin (α+β) hpos hsum]
  change Complex.Gamma (1-α) ≠ 0 at hGa
  change Complex.Gamma (1-β) ≠ 0 at hGb
  dsimp only [a,b]
  field_simp
