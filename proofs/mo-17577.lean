import OMAStatements.S_mo_17577

open OMA.S_mo_17577
open MeasureTheory ProbabilityTheory Filter Topology

instance : IsProbabilityMeasure modes := by unfold modes; infer_instance

theorem OMA.gauss1 (c : ℝ) (hc : 0 ≤ c) :
    ∫ x, Real.exp (-(c * x ^ 2 / 2)) ∂(gaussianReal 0 1) = (Real.sqrt (1 + c))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : (fun x : ℝ => gaussianPDFReal 0 1 x • Real.exp (-(c * x ^ 2 / 2)))
      = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 + c) / 2) * x ^ 2) := by
    funext x
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul, mul_assoc,
      ← Real.exp_add]
    congr 2
    ring
  rw [e, integral_const_mul, integral_gaussian]
  have h1 : Real.pi / ((1 + c) / 2) = 2 * Real.pi / (1 + c) := by
    field_simp
  rw [h1, Real.sqrt_div (by positivity)]
  have : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

theorem OMA.gauss2 (c : ℝ) (hc : 0 ≤ c) :
    ∫ p, Real.exp (-(c * (p.1 ^ 2 + p.2 ^ 2) / 2)) ∂((gaussianReal 0 1).prod (gaussianReal 0 1))
      = (1 + c)⁻¹ := by
  have e : (fun p : ℝ × ℝ => Real.exp (-(c * (p.1 ^ 2 + p.2 ^ 2) / 2)))
      = fun p => Real.exp (-(c * p.1 ^ 2 / 2)) * Real.exp (-(c * p.2 ^ 2 / 2)) := by
    funext p; rw [← Real.exp_add]; congr 1; ring
  rw [e, integral_prod_mul (fun x => Real.exp (-(c * x ^ 2 / 2))) (fun x => Real.exp (-(c * x ^ 2 / 2))),
    OMA.gauss1 c hc, ← mul_inv, Real.mul_self_sqrt (by positivity)]

theorem OMA.coord (n : ℕ) (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    ∫ ω, f (ω n) ∂modes = ∫ p, f p ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have h := measurePreserving_eval_infinitePi
    (fun _ : ℕ => (gaussianReal 0 1).prod (gaussianReal 0 1)) n
  have h2 := integral_map (μ := modes) (φ := fun ω : ℕ → ℝ × ℝ => ω n) (f := f)
    (measurable_pi_apply n).aemeasurable hf.aestronglyMeasurable
  have h3 : modes.map (fun ω : ℕ → ℝ × ℝ => ω n) = (gaussianReal 0 1).prod (gaussianReal 0 1) :=
    h.map_eq
  rw [h3] at h2
  exact h2.symm

theorem OMA.partialInt (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (N : ℕ) :
    ∫ ω, ∏ n : Fin N, Real.exp (-(c n * ((ω n).1 ^ 2 + (ω n).2 ^ 2) / 2)) ∂modes
      = ∏ n : Fin N, (1 + c n)⁻¹ := by
  have hind : iIndepFun (fun (n : ℕ) (ω : ℕ → ℝ × ℝ) =>
      Real.exp (-(c n * ((ω n).1 ^ 2 + (ω n).2 ^ 2) / 2))) modes := by
    unfold modes
    exact iIndepFun_infinitePi (P := fun _ : ℕ => (gaussianReal 0 1).prod (gaussianReal 0 1))
      (X := fun n p => Real.exp (-(c n * (p.1 ^ 2 + p.2 ^ 2) / 2))) (fun n => by fun_prop)
  have h2 := hind.precomp (g := fun n : Fin N => (n : ℕ)) Fin.val_injective
  rw [h2.integral_fun_prod_eq_prod_integral]
  · refine Finset.prod_congr rfl (fun n _ => ?_)
    rw [OMA.coord n (fun p => Real.exp (-(c n * (p.1 ^ 2 + p.2 ^ 2) / 2))) (by fun_prop),
      OMA.gauss2 _ (hc n)]
  · intro n
    exact (by fun_prop : Measurable fun ω : ℕ → ℝ × ℝ =>
      Real.exp (-(c n * ((ω n).1 ^ 2 + (ω n).2 ^ 2) / 2))).aestronglyMeasurable

theorem OMA.aesum (lam : ℕ → ℝ) (h0 : ∀ n, 0 ≤ lam n) (hs : Summable lam) :
    ∀ᵐ ω ∂modes, Summable fun n => lam n * ((ω n).1 ^ 2 + (ω n).2 ^ 2) / 2 := by
  let μ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have hint : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) μ :=
    (hsq.comp_fst _).add (hsq.comp_snd _)
  let C := ∫⁻ p, ENNReal.ofReal (p.1 ^ 2 + p.2 ^ 2) ∂μ
  have hC : C ≠ ⊤ := by
    have := hint.lintegral_lt_top
    exact this.ne
  have hterm : ∀ n, ∫⁻ ω, ENNReal.ofReal (lam n * ((ω n).1 ^ 2 + (ω n).2 ^ 2) / 2) ∂modes
      = ENNReal.ofReal (lam n / 2) * C := by
    intro n
    have h := measurePreserving_eval_infinitePi (fun _ : ℕ => μ) n
    have e : ∀ ω : ℕ → ℝ × ℝ, ENNReal.ofReal (lam n * ((ω n).1 ^ 2 + (ω n).2 ^ 2) / 2)
        = ENNReal.ofReal (lam n / 2) * ENNReal.ofReal ((ω n).1 ^ 2 + (ω n).2 ^ 2) := by
      intro ω
      rw [← ENNReal.ofReal_mul (by have := h0 n; positivity)]
      congr 1; ring
    simp only [e]
    rw [lintegral_const_mul _ (by fun_prop)]
    congr 1
    exact h.lintegral_comp (f := fun p : ℝ × ℝ => ENNReal.ofReal (p.1 ^ 2 + p.2 ^ 2)) (by fun_prop)
  have htot : ∫⁻ ω, ∑' n, ENNReal.ofReal (lam n * ((ω n).1 ^ 2 + (ω n).2 ^ 2) / 2) ∂modes ≠ ⊤ := by
    rw [lintegral_tsum (fun n => by fun_prop)]
    simp only [hterm]
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ hC
    exact (hs.div_const 2).tsum_ofReal_ne_top
  have := ae_lt_top (by fun_prop) htot
  filter_upwards [this] with ω hω
  have h2 := ENNReal.summable_toReal hω.ne
  refine h2.congr (fun n => ?_)
  rw [ENNReal.toReal_ofReal]
  have := h0 n
  positivity

theorem OMA.main1 (lam : ℕ → ℝ) (h0 : ∀ n, 0 ≤ lam n) (hs : Summable lam) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + t * lam n)⁻¹) atTop
        (𝓝 (∫ ω, Real.exp (-(t * ham lam ω)) ∂modes)) := by
  have e : ∀ N, ∏ n ∈ Finset.range N, (1 + t * lam n)⁻¹
      = ∫ ω, ∏ n : Fin N, Real.exp (-((t * lam n) * ((ω n).1 ^ 2 + (ω n).2 ^ 2) / 2)) ∂modes := by
    intro N
    rw [OMA.partialInt (fun n => t * lam n) (fun n => mul_nonneg ht (h0 n)) N]
    exact (Fin.prod_univ_eq_prod_range (fun n => (1 + t * lam n)⁻¹) N).symm
  simp only [e]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun N => ?_) (integrable_const _)
    (fun N => ?_) ?_
  · exact (Finset.measurable_prod _ (fun n _ => by fun_prop)).aestronglyMeasurable
  · refine Eventually.of_forall (fun ω => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le))]
    refine Finset.prod_le_one (fun _ _ => (Real.exp_pos _).le) (fun n _ => ?_)
    apply Real.exp_le_one_iff.mpr
    have := h0 n
    have : 0 ≤ t * lam n * ((ω n).1 ^ 2 + (ω n).2 ^ 2) / 2 := by positivity
    linarith
  · filter_upwards [OMA.aesum lam h0 hs] with ω hω
    have h1 := hω.hasSum.tendsto_sum_nat
    have h2 := (Real.continuous_exp.tendsto _).comp ((h1.const_mul t).neg)
    refine h2.congr (fun N => ?_)
    simp only [Function.comp_apply]
    rw [Fin.prod_univ_eq_prod_range
      (fun n => Real.exp (-((t * lam n) * ((ω n).1 ^ 2 + (ω n).2 ^ 2) / 2))) N,
      ← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun n _ => by ring)

theorem OMA.solution : type_of% @OMA.S_mo_17577.main := by
  refine ⟨fun lam h0 hs t ht => ⟨OMA.aesum lam h0 hs, OMA.main1 lam h0 hs t ht⟩, fun x hx => ?_⟩
  set lam : ℕ → ℝ := fun n => x ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2) with hlam
  have hpi := Real.pi_pos
  have h0 : ∀ n, 0 ≤ lam n := fun n => by simp only [hlam]; positivity
  have hs : Summable lam := by
    have h : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
      have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (one_lt_two))
      simpa using this
    refine (h.mul_left (x ^ 2 / (4 * Real.pi ^ 2))).congr (fun n => ?_)
    simp only [hlam]
    field_simp
  have T1 := OMA.main1 lam h0 hs 1 zero_le_one
  simp only [one_mul] at T1
  have E := Complex.tendsto_euler_sin_prod (Complex.I * x / (2 * Real.pi))
  have hpic : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have a1 : (Real.pi : ℂ) * (Complex.I * x / (2 * Real.pi)) = ((x / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp
  have a2 : ∀ j : ℕ, 1 - (Complex.I * x / (2 * Real.pi)) ^ 2 / ((j : ℂ) + 1) ^ 2
      = ((1 + lam j : ℝ) : ℂ) := by
    intro j
    have : ((j : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    simp only [hlam]
    push_cast
    rw [div_pow, mul_pow, Complex.I_sq]
    field_simp
    ring
  simp only [a1, a2, Complex.sin_mul_I, ← Complex.ofReal_sinh, ← Complex.ofReal_prod] at E
  have E' : Tendsto (fun N => x / 2 * ∏ j ∈ Finset.range N, (1 + lam j)) atTop
      (𝓝 (Real.sinh (x / 2))) := by
    have := (Complex.continuous_im.tendsto _).comp
      (show Tendsto (fun N => ((x / 2 * ∏ j ∈ Finset.range N, (1 + lam j) : ℝ) : ℂ) * Complex.I)
          atTop (𝓝 ((Real.sinh (x / 2) : ℂ) * Complex.I)) from
        E.congr (fun N => by push_cast; ring))
    simpa only [Function.comp_def, Complex.mul_I_im, Complex.ofReal_re] using this
  have hx2 : x / 2 ≠ 0 := by positivity
  have hsinh : Real.sinh (x / 2) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; exact hx2
  have E2 := (tendsto_const_nhds (x := x / 2)).div E' hsinh
  refine tendsto_nhds_unique T1 (E2.congr (fun N => ?_))
  have : ∏ j ∈ Finset.range N, (1 + lam j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => by have := h0 j; positivity)
  simp only [Pi.div_apply, Finset.prod_inv_distrib]
  field_simp
