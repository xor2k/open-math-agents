import OMAStatements.S_mo_184267

open OMA.S_mo_184267 MeasureTheory ProbabilityTheory

lemma o260_int (v : NNReal) (n : ℕ) (t : ℝ) :
    Integrable (fun x => x ^ n * Real.exp (t * x)) (gaussianReal 0 v) := by
  have h : t ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]
    trivial
  simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet h n

lemma o260_intx (v : NNReal) (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 v) := by
  simpa using o260_int v n 0

lemma o260_m0 (v : NNReal) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(gaussianReal 0 v) = Real.exp ((v : ℝ) * t ^ 2 / 2) := by
  have := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) t
  simp only [mgf, id] at this
  rw [this]
  simp

lemma o260_m1 (v : NNReal) (t : ℝ) :
    ∫ x, x * Real.exp (t * x) ∂(gaussianReal 0 v) =
      (v : ℝ) * t * Real.exp ((v : ℝ) * t ^ 2 / 2) := by
  have h : t ∈ interior (integrableExpSet id (gaussianReal 0 v)) := by
    rw [integrableExpSet_id_gaussianReal, interior_univ]
    trivial
  have hd := deriv_mgf h
  simp only [id] at hd
  rw [← hd, mgf_id_gaussianReal]
  have h1 : HasDerivAt (fun s : ℝ => 0 * s + (v : ℝ) * s ^ 2 / 2) ((v : ℝ) * t) t := by
    have h := ((hasDerivAt_id t).mul (hasDerivAt_id t)).const_mul ((v : ℝ) / 2)
    have e : (fun s : ℝ => 0 * s + (v : ℝ) * s ^ 2 / 2) = fun s => (v : ℝ) / 2 * (id s * id s) := by
      funext s
      simp only [id]
      ring
    rw [e]
    refine h.congr_deriv ?_
    simp only [id]
    ring
  have hD := h1.exp
  rw [hD.deriv]
  simp only [zero_mul, zero_add]
  ring

lemma o260_m2 (v : NNReal) : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa [integral_id_gaussianReal] using h

lemma o260_mx (v : NNReal) : ∫ x, x ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal

lemma o260_A1 (σ : ℝ) (v : NNReal) :
    ∫ x, (1 + σ * x) ^ 2 ∂(gaussianReal 0 v) = 1 + σ ^ 2 * (v : ℝ) := by
  have i1 := o260_intx v 1
  have i2 := o260_intx v 2
  simp only [pow_one] at i1
  have : (fun x : ℝ => (1 + σ * x) ^ 2) = fun x => (1 + (2 * σ) * x) + σ ^ 2 * x ^ 2 := by
    ext x; ring
  have ia : Integrable (fun x : ℝ => 1 + 2 * σ * x) (gaussianReal 0 v) :=
    (integrable_const 1).add (i1.const_mul (2 * σ))
  have ib : Integrable (fun x : ℝ => σ ^ 2 * x ^ 2) (gaussianReal 0 v) := i2.const_mul _
  have ic : Integrable (fun x : ℝ => 2 * σ * x) (gaussianReal 0 v) := i1.const_mul _
  rw [this, integral_add ia ib, integral_add (integrable_const 1) ic, integral_const,
    integral_const_mul, integral_const_mul, o260_mx, o260_m2]
  simp

lemma o260_A2 (σ : ℝ) (v : NNReal) :
    ∫ x, (1 + σ * x) * Real.exp (σ * x - σ ^ 2 * (v : ℝ) / 2) ∂(gaussianReal 0 v) =
      1 + σ ^ 2 * (v : ℝ) := by
  have i0 := o260_int v 0 σ
  have i1 := o260_int v 1 σ
  simp only [pow_zero, one_mul, pow_one] at i0 i1
  set c := Real.exp (-(σ ^ 2 * (v : ℝ) / 2))
  have : (fun x : ℝ => (1 + σ * x) * Real.exp (σ * x - σ ^ 2 * (v : ℝ) / 2)) =
      fun x => c * Real.exp (σ * x) + (σ * c) * (x * Real.exp (σ * x)) := by
    ext x
    rw [sub_eq_add_neg, Real.exp_add]
    ring
  rw [this, integral_add (i0.const_mul _) (i1.const_mul _), integral_const_mul,
    integral_const_mul, o260_m0, o260_m1]
  have hc : c * Real.exp ((v : ℝ) * σ ^ 2 / 2) = 1 := by
    rw [← Real.exp_add]
    simp only [Real.exp_eq_one_iff]
    ring
  linear_combination (1 + σ ^ 2 * (v : ℝ)) * hc

lemma o260_A3 (σ : ℝ) (v : NNReal) :
    ∫ x, Real.exp (σ * x - σ ^ 2 * (v : ℝ) / 2) ^ 2 ∂(gaussianReal 0 v) =
      Real.exp (σ ^ 2 * (v : ℝ)) := by
  have : (fun x : ℝ => Real.exp (σ * x - σ ^ 2 * (v : ℝ) / 2) ^ 2) =
      fun x => Real.exp (-(σ ^ 2 * (v : ℝ))) * Real.exp ((2 * σ) * x) := by
    ext x
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [this, integral_const_mul, o260_m0, ← Real.exp_add]
  congr 1
  ring

lemma o260_bound (u : ℝ) (hu : 0 ≤ u) (N : ℕ) :
    Real.exp (N * u) - (1 + u) ^ N ≤ N * u ^ 2 * Real.exp (N * u) := by
  have h1 : Real.exp (u - u ^ 2) ≤ 1 + u := by
    have hpos : 0 < 1 + u := by linarith
    have hk : u - u ^ 2 ≤ u / (1 + u) := by
      rw [le_div_iff₀ hpos]
      nlinarith [sq_nonneg u, mul_nonneg hu (sq_nonneg u)]
    have ha := Real.add_one_le_exp (-(u / (1 + u)))
    have hb : -(u / (1 + u)) + 1 = 1 / (1 + u) := by field_simp; ring
    rw [hb, Real.exp_neg, one_div] at ha
    have hc : Real.exp (u / (1 + u)) ≤ 1 + u := by
      have := inv_anti₀ (by positivity) ha
      simpa using this
    exact (Real.exp_le_exp.mpr hk).trans hc
  have h2 : Real.exp (N * (u - u ^ 2)) ≤ (1 + u) ^ N := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h1 N
  have h3 : Real.exp (N * u) * (1 - N * u ^ 2) ≤ Real.exp (N * (u - u ^ 2)) := by
    have : Real.exp (N * (u - u ^ 2)) = Real.exp (N * u) * Real.exp (-(N * u ^ 2)) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have := Real.add_one_le_exp (-(N * u ^ 2))
    linarith
  nlinarith [Real.exp_pos (N * u)]

theorem OMA.solution : type_of% @OMA.S_mo_184267.main := by
  intro σ N v
  set μ := Measure.pi fun _ : Fin N => gaussianReal 0 v
  have hXT : ∀ ω : Fin N → ℝ, exactGBM σ v N ω =
      ∏ i, Real.exp (σ * ω i - σ ^ 2 * (v : ℝ) / 2) := by
    intro ω
    unfold exactGBM
    rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring_nf
  have hsq : ∀ ω : Fin N → ℝ, (eulerM σ N ω - exactGBM σ v N ω) ^ 2 =
      ∏ i, (1 + σ * ω i) ^ 2 -
        2 * ∏ i, ((1 + σ * ω i) * Real.exp (σ * ω i - σ ^ 2 * (v : ℝ) / 2)) +
        ∏ i, Real.exp (σ * ω i - σ ^ 2 * (v : ℝ) / 2) ^ 2 := by
    intro ω
    rw [hXT, eulerM, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow]
    ring
  have J1 : Integrable (fun ω : Fin N → ℝ => ∏ i, (1 + σ * ω i) ^ 2) μ :=
    Integrable.fintype_prod (f := fun _ x => (1 + σ * x) ^ 2) (fun _ => by
      have i1 := o260_intx v 1
      have i2 := o260_intx v 2
      simp only [pow_one] at i1
      have : (fun x : ℝ => (1 + σ * x) ^ 2) = fun x => (1 + (2 * σ) * x) + σ ^ 2 * x ^ 2 := by
        ext x; ring
      rw [this]
      exact ((integrable_const _).add (i1.const_mul _)).add (i2.const_mul _))
  have J2 : Integrable (fun ω : Fin N → ℝ =>
      ∏ i, ((1 + σ * ω i) * Real.exp (σ * ω i - σ ^ 2 * (v : ℝ) / 2))) μ :=
    Integrable.fintype_prod (f := fun _ x => (1 + σ * x) * Real.exp (σ * x - σ ^ 2 * (v : ℝ) / 2))
      (fun _ => by
        have i0 := o260_int v 0 σ
        have i1 := o260_int v 1 σ
        simp only [pow_zero, one_mul, pow_one] at i0 i1
        have : (fun x : ℝ => (1 + σ * x) * Real.exp (σ * x - σ ^ 2 * (v : ℝ) / 2)) =
            fun x => Real.exp (-(σ ^ 2 * (v : ℝ) / 2)) * Real.exp (σ * x) +
              (σ * Real.exp (-(σ ^ 2 * (v : ℝ) / 2))) * (x * Real.exp (σ * x)) := by
          ext x
          rw [sub_eq_add_neg, Real.exp_add]
          ring
        rw [this]
        exact (i0.const_mul _).add (i1.const_mul _))
  have J3 : Integrable (fun ω : Fin N → ℝ =>
      ∏ i, Real.exp (σ * ω i - σ ^ 2 * (v : ℝ) / 2) ^ 2) μ :=
    Integrable.fintype_prod (f := fun _ x => Real.exp (σ * x - σ ^ 2 * (v : ℝ) / 2) ^ 2)
      (fun _ => by
        have i0 := o260_int v 0 (2 * σ)
        simp only [pow_zero, one_mul] at i0
        have : (fun x : ℝ => Real.exp (σ * x - σ ^ 2 * (v : ℝ) / 2) ^ 2) =
            fun x => Real.exp (-(σ ^ 2 * (v : ℝ))) * Real.exp ((2 * σ) * x) := by
          ext x
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          push_cast
          ring
        rw [this]
        exact i0.const_mul _)
  have key : (∫ ω, (eulerM σ N ω - exactGBM σ v N ω) ^ 2 ∂μ) =
      Real.exp (σ ^ 2 * (N * (v : ℝ))) - (1 + σ ^ 2 * (v : ℝ)) ^ N := by
    simp_rw [hsq]
    have J2' : Integrable (fun ω : Fin N → ℝ =>
        2 * ∏ i, ((1 + σ * ω i) * Real.exp (σ * ω i - σ ^ 2 * (v : ℝ) / 2))) μ := J2.const_mul 2
    have J12 : Integrable (fun ω : Fin N → ℝ => ∏ i, (1 + σ * ω i) ^ 2 -
        2 * ∏ i, ((1 + σ * ω i) * Real.exp (σ * ω i - σ ^ 2 * (v : ℝ) / 2))) μ := J1.sub J2'
    rw [integral_add J12 J3, integral_sub J1 J2', integral_const_mul]
    rw [integral_fintype_prod_eq_prod (f := fun _ x => (1 + σ * x) ^ 2),
      integral_fintype_prod_eq_prod
        (f := fun _ x => (1 + σ * x) * Real.exp (σ * x - σ ^ 2 * (v : ℝ) / 2)),
      integral_fintype_prod_eq_prod
        (f := fun _ x => Real.exp (σ * x - σ ^ 2 * (v : ℝ) / 2) ^ 2)]
    simp only [o260_A1, o260_A2, o260_A3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show σ ^ 2 * (N * (v : ℝ)) = N * (σ ^ 2 * v) by ring, Real.exp_nat_mul]
    ring
  refine ⟨key, ?_⟩
  rw [key, show σ ^ 2 * (N * (v : ℝ)) = N * (σ ^ 2 * v) by ring]
  exact o260_bound _ (by positivity) N
