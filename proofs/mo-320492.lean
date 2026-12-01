import OMAStatements.S_mo_320492

namespace OMAP_mo_320492

open MeasureTheory ProbabilityTheory Set OMA.S_mo_320492
open scoped ENNReal

private noncomputable def synthesis {r : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : Fin r → E) : (Fin r → ℝ) →ₗ[ℝ] E :=
  LinearMap.lsum ℝ (fun _ ↦ ℝ) ℕ fun i ↦ LinearMap.id.smulRight (u i)

private theorem synthesis_apply {r : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (u : Fin r → E) (v : Fin r → ℝ) : synthesis u v = ∑ i, v i • u i := by
  simp [synthesis]

private theorem synthesis_ae {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure X} {r : ℕ} (f : Fin r → X → E)
    (hf : ∀ i, MemLp (f i) 2 μ) (v : Fin r → ℝ) :
    (synthesis (fun i ↦ (hf i).toLp (f i)) v : Lp E 2 μ) =ᵐ[μ]
      fun x ↦ ∑ i, v i • f i x := by
  rw [synthesis_apply]
  have h : ∀ i : Fin r, (⇑(v i • (hf i).toLp (f i))) =ᵐ[μ] fun x ↦ v i • f i x :=
    fun i ↦ (Lp.coeFn_smul _ _).trans ((hf i).coeFn_toLp.fun_comp (v i • ·))
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i ↦ v i • (hf i).toLp (f i)),
    ae_all_iff.mpr h] with x hx h'
  rw [hx, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ h' i

private theorem lp_norm_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} (u : Lp E 2 μ) :
    ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have hn : 0 ≤ ∫ x, ‖u x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hnorm := Lp.norm_toLp (⇑u) (Lp.memLp u)
  rw [Lp.toLp_coeFn] at hnorm
  rw [hnorm, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hn (2⁻¹ : ℝ))]
  exact Real.rpow_inv_natCast_pow hn (by decide : (2 : ℕ) ≠ 0)

private theorem gradient_readout {n r : ℕ} {φ : Fin r → Input n → ℝ} {x : Input n}
    (hd : ∀ i, DifferentiableAt ℝ (φ i) x) (v : Fin r → ℝ) :
    gradient (readout φ v) x = ∑ i, v i • gradient (φ i) x := by
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    (hd i).hasFDerivAt.const_mul (v i)
  rw [gradient, show fderiv ℝ (readout φ v) x = _ from h.fderiv, map_sum]
  simp [gradient]

-- The feature map has a bounded inverse on its image, and the gradient map is bounded.
private theorem fixed_features {n r : ℕ} (μ : Measure (Input n)) (φ : Fin r → Input n → ℝ)
    (hd : ∀ i, ∀ᵐ x ∂μ, DifferentiableAt ℝ (φ i) x)
    (hφ : ∀ i, MemLp (φ i) 2 μ) (hg : ∀ i, MemLp (gradient (φ i)) 2 μ)
    (hi : LinearIndependent ℝ (fun i ↦ (hφ i).toLp (φ i))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v z : Fin r → ℝ,
      (∫ x, ‖gradient (readout φ v) x - gradient (readout φ z) x‖ ^ 2 ∂μ) ≤
        K * ∫ x, (readout φ v x - readout φ z x) ^ 2 ∂μ := by
  let A := synthesis (fun i ↦ (hφ i).toLp (φ i))
  let B := (synthesis (fun i ↦ (hg i).toLp (gradient (φ i)))).toContinuousLinearMap
  have hker : LinearMap.ker A = ⊥ := Fintype.linearIndependent_iff'.mp hi
  obtain ⟨C, _, hC⟩ := A.exists_antilipschitzWith hker
  refine ⟨(‖B‖ * (C : ℝ)) ^ 2, sq_nonneg _, fun v z ↦ ?_⟩
  let c := v - z
  have hA : (⇑(A c)) =ᵐ[μ] fun x ↦ readout φ v x - readout φ z x := by
    filter_upwards [synthesis_ae φ hφ c] with x hx
    simpa [readout, c, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] using hx
  have hB : (⇑(B c)) =ᵐ[μ] fun x ↦ gradient (readout φ v) x -
      gradient (readout φ z) x := by
    filter_upwards [synthesis_ae (fun i ↦ gradient (φ i)) hg c, ae_all_iff.mpr hd]
      with x hx hdx
    rw [gradient_readout hdx v, gradient_readout hdx z]
    change (synthesis (fun i ↦ (hg i).toLp (gradient (φ i))) c) x = _
    simpa only [c, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib] using hx
  have hAi : (∫ x, (readout φ v x - readout φ z x) ^ 2 ∂μ) = ‖A c‖ ^ 2 := by
    rw [lp_norm_sq]
    apply integral_congr_ae
    filter_upwards [hA] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  have hBi : (∫ x, ‖gradient (readout φ v) x - gradient (readout φ z) x‖ ^ 2 ∂μ) =
      ‖B c‖ ^ 2 := by
    rw [lp_norm_sq]
    exact integral_congr_ae (hB.symm.fun_comp fun y ↦ ‖y‖ ^ 2)
  have hc : ‖c‖ ≤ (C : ℝ) * ‖A c‖ := ZeroHomClass.bound_of_antilipschitz A hC c
  have hb : ‖B c‖ ≤ (‖B‖ * (C : ℝ)) * ‖A c‖ :=
    (B.le_opNorm c).trans (by rw [mul_assoc]; gcongr)
  rw [hAi, hBi, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hb 2

private theorem relu_slopes {f : ℝ → ℝ} (hf : ScalarReLU f) :
    ∃ a b : ℝ, EqOn f (fun x ↦ a * x) (Ioi 0) ∧ EqOn f (fun x ↦ b * x) (Iio 0) := by
  obtain ⟨r, v, w, rfl⟩ := hf
  refine ⟨∑ i, v i * max (w i) 0, ∑ i, v i * min (w i) 0, ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h : max (w i) 0 * x = max (w i * x) 0 := by
      simpa only [zero_mul] using
        (monotone_mul_right_of_nonneg (le_of_lt (mem_Ioi.mp hx))).map_max
          (a := w i) (b := 0)
    rw [← h, mul_assoc]
  · intro x hx
    dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hx' := (mem_Iio.mp hx).le
    rcases le_total (w i) 0 with hw | hw
    · rw [min_eq_left hw, max_eq_left (mul_nonneg_of_nonpos_of_nonpos hw hx'), mul_assoc]
    · rw [min_eq_right hw, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hw hx')]
      simp

private theorem relu_with_slopes (a b : ℝ) :
    ∃ f, ScalarReLU f ∧ EqOn f (fun x ↦ a * x) (Ioi 0) ∧
      EqOn f (fun x ↦ b * x) (Iio 0) := by
  let f : ℝ → ℝ := fun x ↦ a * max x 0 - b * max (-x) 0
  refine ⟨f, ⟨2, ![a, -b], ![1, -1], ?_⟩, ?_, ?_⟩
  · funext x
    simp [f, Fin.sum_univ_two, sub_eq_add_neg]
  · intro x hx
    have hx' := mem_Ioi.mp hx
    simp [f, max_eq_left hx'.le, max_eq_right (neg_nonpos.mpr hx'.le)]
  · intro x hx
    have hx' := mem_Iio.mp hx
    simp [f, max_eq_right hx'.le, max_eq_left (neg_nonneg.mpr hx'.le)]

private theorem integral_halves {μ : Measure ℝ} (h0 : μ {0} = 0) (f : ℝ → ℝ)
    (hp : IntegrableOn f (Ioi 0) μ) (hm : IntegrableOn f (Iio 0) μ) :
    (∫ x, f x ∂μ) = (∫ x in Ioi 0, f x ∂μ) + ∫ x in Iio 0, f x ∂μ := by
  have hn : ∀ᵐ x ∂μ, x ≠ 0 := by simpa [ae_iff] using h0
  have hu : ∀ᵐ x ∂μ, x ∈ Ioi (0 : ℝ) ∪ Iio 0 := by
    filter_upwards [hn] with x hx
    exact (ne_iff_lt_or_gt.mp hx).symm
  rw [integral_eq_setIntegral hu f]
  apply setIntegral_union _ measurableSet_Iio hp hm
  exact disjoint_left.mpr fun _ hp hm ↦ (mem_Ioi.mp hp).not_gt (mem_Iio.mp hm)

private theorem deriv_eq_slope {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ} {a : ℝ}
    (hf : EqOn f (fun x ↦ a * x) s) : EqOn (deriv f) (fun _ ↦ a) s := by
  intro x hx
  have h := (hasDerivAt_id x).const_mul a
  exact ((by simpa using h : HasDerivAt (fun y ↦ a * y) a x).congr_of_eventuallyEq
    (Filter.mem_of_superset (hs.mem_nhds hx) fun _ hy ↦ hf hy)).deriv

-- On each half-line the energy is the squared slope times its mass or second moment.
private theorem slope_energies {μ : Measure ℝ} [IsFiniteMeasure μ] (h0 : μ {0} = 0)
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) {f g : ℝ → ℝ} {a b c d : ℝ}
    (hfPos : EqOn f (fun x ↦ a * x) (Ioi 0)) (hfNeg : EqOn f (fun x ↦ b * x) (Iio 0))
    (hgPos : EqOn g (fun x ↦ c * x) (Ioi 0)) (hgNeg : EqOn g (fun x ↦ d * x) (Iio 0)) :
    (∫ x, (deriv f x - deriv g x) ^ 2 ∂μ) =
      (a - c) ^ 2 * plusMass μ + (b - d) ^ 2 * minusMass μ ∧
    (∫ x, (f x - g x) ^ 2 ∂μ) =
      (a - c) ^ 2 * plusMoment μ + (b - d) ^ 2 * minusMoment μ := by
  have energy {s : Set ℝ} (hs : IsOpen s) {u v : ℝ}
      (hf : EqOn f (fun x ↦ u * x) s) (hg : EqOn g (fun x ↦ v * x) s) :
      EqOn (fun x ↦ (deriv f x - deriv g x) ^ 2) (fun _ ↦ (u - v) ^ 2) s := by
    intro x hx
    dsimp only
    rw [deriv_eq_slope hs hf hx, deriv_eq_slope hs hg hx]
  have size {s : Set ℝ} {u v : ℝ} (hf : EqOn f (fun x ↦ u * x) s)
      (hg : EqOn g (fun x ↦ v * x) s) :
      EqOn (fun x ↦ (f x - g x) ^ 2) (fun x ↦ (u - v) ^ 2 * x ^ 2) s := by
    intro x hx
    dsimp only
    rw [hf hx, hg hx]
    change (u * x - v * x) ^ 2 = (u - v) ^ 2 * x ^ 2
    ring
  have split {F P N : ℝ → ℝ} (hp : EqOn F P (Ioi 0)) (hn : EqOn F N (Iio 0))
      (hP : Integrable P μ) (hN : Integrable N μ) :
      (∫ x, F x ∂μ) = (∫ x in Ioi 0, P x ∂μ) + ∫ x in Iio 0, N x ∂μ := by
    rw [integral_halves h0 F
      (hP.integrableOn.congr_fun hp.symm measurableSet_Ioi)
      (hN.integrableOn.congr_fun hn.symm measurableSet_Iio),
      setIntegral_congr_fun measurableSet_Ioi hp, setIntegral_congr_fun measurableSet_Iio hn]
  constructor
  · rw [split (energy isOpen_Ioi hfPos hgPos) (energy isOpen_Iio hfNeg hgNeg)
      (integrable_const _) (integrable_const _)]
    simp [plusMass, minusMass, mul_comm]
  · rw [split (size hfPos hgPos) (size hfNeg hgNeg) (h2.const_mul _) (h2.const_mul _)]
    simp [plusMoment, minusMoment, integral_const_mul]

private theorem half_moment_pos {μ : Measure ℝ} [Measure.IsOpenPosMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ)
    {s : Set ℝ} (hs : IsOpen s) (hn : s.Nonempty) (h0 : 0 ∉ s) :
    0 < ∫ x in s, x ^ 2 ∂μ := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ sq_nonneg x)
    h2.integrableOn]
  have he : Function.support (fun x : ℝ ↦ x ^ 2) ∩ s = s := by
    ext x
    simp only [Function.mem_support, ne_eq, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0),
      mem_inter_iff]
    exact ⟨And.right, fun hx ↦ ⟨fun h ↦ h0 (h ▸ hx), hx⟩⟩
  rw [he]
  exact hs.measure_pos μ hn

private theorem scalar_optimal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [Measure.IsOpenPosMeasure μ] (h0 : μ {0} = 0)
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) (K : ℝ) :
    ScalarBound μ K ↔ max (plusMass μ / plusMoment μ) (minusMass μ / minusMoment μ) ≤ K := by
  have hp : 0 < plusMoment μ :=
    half_moment_pos h2 isOpen_Ioi nonempty_Ioi (by simp)
  have hn : 0 < minusMoment μ :=
    half_moment_pos h2 isOpen_Iio nonempty_Iio (by simp)
  rw [max_le_iff, div_le_iff₀ hp, div_le_iff₀ hn]
  constructor
  · intro h
    obtain ⟨g, hg, hgPos, hgNeg⟩ := relu_with_slopes 0 0
    obtain ⟨f, hf, hfPos, hfNeg⟩ := relu_with_slopes 1 0
    obtain ⟨j, hj, hjPos, hjNeg⟩ := relu_with_slopes 0 1
    have hp' := h f g hf hg
    have hn' := h j g hj hg
    obtain ⟨hfp, hfs⟩ := slope_energies h0 h2 hfPos hfNeg hgPos hgNeg
    obtain ⟨hjp, hjs⟩ := slope_energies h0 h2 hjPos hjNeg hgPos hgNeg
    rw [hfp, hfs] at hp'
    rw [hjp, hjs] at hn'
    exact ⟨by simpa using hp', by simpa using hn'⟩
  · rintro ⟨hp', hn'⟩ f g hf hg
    obtain ⟨a, b, hfPos, hfNeg⟩ := relu_slopes hf
    obtain ⟨c, d, hgPos, hgNeg⟩ := relu_slopes hg
    obtain ⟨he, hs⟩ := slope_energies h0 h2 hfPos hfNeg hgPos hgNeg
    rw [he, hs]
    calc
      _ ≤ (a - c) ^ 2 * (K * plusMoment μ) + (b - d) ^ 2 * (K * minusMoment μ) :=
        add_le_add (mul_le_mul_of_nonneg_left hp' (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hn' (sq_nonneg _))
      _ = _ := by ring

-- The Gaussian cosine average is the real part of its characteristic function.
private theorem gaussian_cos (t : ℝ) :
    (∫ x, Real.cos (t * x) ∂gaussianReal 0 1) = Real.exp (-(t ^ 2) / 2) := by
  let μ := gaussianReal 0 1
  have hi : Integrable (fun x : ℝ ↦ Complex.exp ((↑(t * x) : ℂ) * Complex.I)) μ := by
    refine (integrable_const (1 : ℝ)).mono (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Complex.norm_exp_ofReal_mul_I, Real.norm_eq_abs, abs_one]
  have hRe := congrArg Complex.re (charFun_gaussianReal (μ := 0) (v := 1) t)
  rw [charFun_apply_real] at hRe
  have hiRe : (∫ x, (Complex.exp ((↑(t * x) : ℂ) * Complex.I)).re ∂μ) =
      (∫ x, Complex.exp ((↑(t * x) : ℂ) * Complex.I) ∂μ).re := integral_re hi
  simp only [Complex.exp_ofReal_mul_I_re] at hiRe
  rw [hiRe]
  have harg : -((t : ℂ) ^ 2 / 2) = Complex.ofReal (-(t ^ 2) / 2) := by
    push_cast
    rw [neg_div]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one,
    one_mul, zero_sub] at hRe
  simpa only [← Complex.ofReal_mul, harg, Complex.exp_ofReal_re] using hRe

private theorem sine_unbounded (K : ℝ) : ∃ w : ℝ,
    K * (∫ x, (Real.sin (w * x)) ^ 2 ∂gaussianReal 0 1) <
      ∫ x, (deriv (fun y : ℝ ↦ Real.sin (w * y)) x) ^ 2 ∂gaussianReal 0 1 := by
  let μ := gaussianReal 0 1
  let w := Real.sqrt (2 * (max K 0 + 1))
  have hK : 0 ≤ max K 0 := le_max_right _ _
  have hw : w ^ 2 = 2 * (max K 0 + 1) := Real.sq_sqrt (by positivity)
  have hc : Integrable (fun x : ℝ ↦ Real.cos (w * x) ^ 2) μ := by
    refine (integrable_const (1 : ℝ)).mono (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.cos (w * x))), Real.norm_eq_abs, abs_one]
    exact Real.cos_sq_le_one _
  have hs : Integrable (fun x : ℝ ↦ Real.sin (w * x) ^ 2) μ := by
    refine (integrable_const (1 : ℝ)).mono (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.sin (w * x))), Real.norm_eq_abs, abs_one]
    exact Real.sin_sq_le_one _
  have hs₀ : 0 ≤ ∫ x, Real.sin (w * x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hs₁ : (∫ x, Real.sin (w * x) ^ 2 ∂μ) ≤ 1 := by
    simpa using integral_mono hs (integrable_const (1 : ℝ)) fun x ↦ Real.sin_sq_le_one (w * x)
  have hcos : (∫ x, Real.cos ((2 * w) * x) ∂μ) =
      2 * (∫ x, Real.cos (w * x) ^ 2 ∂μ) - 1 := by
    simp_rw [mul_assoc, Real.cos_two_mul]
    rw [integral_sub (hc.const_mul _) (integrable_const _), integral_const_mul]
    simp
  have hc₁ : 1 / 2 ≤ ∫ x, Real.cos (w * x) ^ 2 ∂μ := by
    have hh := gaussian_cos (2 * w)
    change (∫ x, Real.cos ((2 * w) * x) ∂μ) = _ at hh
    rw [hcos] at hh
    linarith [Real.exp_pos (-((2 * w) ^ 2) / 2)]
  have hd (x : ℝ) : deriv (fun y : ℝ ↦ Real.sin (w * y)) x = w * Real.cos (w * x) := by
    simp [mul_comm]
  refine ⟨w, ?_⟩
  change K * (∫ x, Real.sin (w * x) ^ 2 ∂μ) <
    ∫ x, (deriv (fun y : ℝ ↦ Real.sin (w * y)) x) ^ 2 ∂μ
  simp_rw [hd, mul_pow, integral_const_mul]
  calc
    _ ≤ max K 0 * (∫ x, Real.sin (w * x) ^ 2 ∂μ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hs₀
    _ ≤ max K 0 := mul_le_of_le_one_right hK hs₁
    _ < w ^ 2 * (1 / 2) := by rw [hw]; linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hc₁ (sq_nonneg _)

end OMAP_mo_320492

theorem OMA.solution : type_of% @OMA.S_mo_320492.main := by
  refine ⟨?_, OMAP_mo_320492.scalar_optimal, OMAP_mo_320492.sine_unbounded⟩
  intro n r μ _ σ w φ hd hφ hg hi
  exact OMAP_mo_320492.fixed_features μ φ hd hφ hg hi
