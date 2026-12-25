-- Credit: @GusEllerm
import OMAReductions.R_mo_299043_R1

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal BigOperators

namespace OMA_mo_299043_R1_H3

noncomputable section

open OMA.S_mo_299043

private def w (x : ℝ) : ℝ := Real.exp (-x ^ 4 / 4)

private lemma w_pos (x : ℝ) : 0 < w x := Real.exp_pos _

private lemma w_nonneg (x : ℝ) : 0 ≤ w x := (w_pos x).le

private lemma w_neg (x : ℝ) : w (-x) = w x := by
  unfold w; ring_nf

private lemma w_le_one (x : ℝ) : w x ≤ 1 := by
  unfold w
  rw [Real.exp_le_one_iff]
  have h : 0 ≤ x ^ 4 := by positivity
  linarith

private lemma hasDerivAt_w (x : ℝ) : HasDerivAt w (-x ^ 3 * w x) x := by
  have h1 : HasDerivAt (fun t : ℝ => -t ^ 4 / 4) (-x ^ 3) x := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 4) (4 * x ^ 3) x := by
      simpa using (hasDerivAt_pow 4 x)
    have h2 := (hp.neg).div_const 4
    have heq : -(4 * x ^ 3) / 4 = -x ^ 3 := by ring
    rwa [heq] at h2
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t ^ 4 / 4)) (Real.exp (-x ^ 4 / 4) * (-x ^ 3)) x :=
    h1.exp
  have heq : Real.exp (-x ^ 4 / 4) * (-x ^ 3) = -x ^ 3 * w x := by unfold w; ring
  rw [heq] at h2
  exact h2

private lemma continuous_w : Continuous w := by
  unfold w; fun_prop

private lemma contDiff_two_props {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    Continuous ψ ∧ Differentiable ℝ ψ ∧ Continuous (deriv ψ) ∧ Differentiable ℝ (deriv ψ) := by
  have h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) ψ := by
    have : ((1 : WithTop ℕ∞) + 1) = (2 : WithTop ℕ∞) := by norm_num
    rwa [this]
  have ⟨hdiff1, _, hcd1⟩ := contDiff_succ_iff_deriv.mp h2
  have h1 : ContDiff ℝ ((0 : WithTop ℕ∞) + 1) (deriv ψ) := by
    have : ((0 : WithTop ℕ∞) + 1) = (1 : WithTop ℕ∞) := by norm_num
    rwa [this]
  have ⟨hdiff2, _, _⟩ := contDiff_succ_iff_deriv.mp h1
  exact ⟨hψ.continuous, hdiff1, hcd1.continuous, hdiff2⟩

private lemma speedMeasure_one_eq :
    speedMeasure 1 = volume.withDensity (fun x => ENNReal.ofReal (w x)) := by
  unfold speedMeasure w
  congr 1; funext x; ring_nf

private lemma integrable_speedMeasure_iff (f : ℝ → ℝ) :
    Integrable f (speedMeasure 1) ↔ Integrable (fun x => w x * f x) volume := by
  rw [speedMeasure_one_eq]
  let g : ℝ → ℝ≥0 := fun x => ⟨w x, w_nonneg x⟩
  have hmeas : Measurable g := continuous_w.measurable.subtype_mk
  have hdens : (fun x => ENNReal.ofReal (w x)) = fun x => (g x : ℝ≥0∞) := by
    funext x
    exact ENNReal.ofReal_eq_coe_nnreal (w_nonneg x)
  rw [hdens, integrable_withDensity_iff_integrable_smul₀ hmeas.aemeasurable]
  rfl

private lemma integral_speedMeasure_eq (f : ℝ → ℝ) :
    (∫ x, f x ∂speedMeasure 1) = ∫ x, w x * f x ∂volume := by
  rw [speedMeasure_one_eq]
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (w x)) :=
    ENNReal.measurable_ofReal.comp continuous_w.measurable
  have hlt : ∀ᵐ x ∂volume, ENNReal.ofReal (w x) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (w_nonneg x), smul_eq_mul]

private lemma quartic_diff_le {x t : ℝ} (ht0 : 0 ≤ t) (htx : t ≤ x) :
    x ^ 4 / 4 - t ^ 4 / 4 ≤ x ^ 3 * (x - t) := by
  have h1 : t ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ ht0 htx 3
  have h2 : x * t ^ 2 ≤ x ^ 3 := by
    have : t ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ ht0 htx 2
    nlinarith
  have h3 : x ^ 2 * t ≤ x ^ 3 := by nlinarith [sq_nonneg x]
  have hfac : x ^ 4 / 4 - t ^ 4 / 4 = (x - t) * (x ^ 3 + x ^ 2 * t + x * t ^ 2 + t ^ 3) / 4 := by
    ring
  rw [hfac]
  have hsum : x ^ 3 + x ^ 2 * t + x * t ^ 2 + t ^ 3 ≤ 4 * x ^ 3 := by linarith
  have hdx : 0 ≤ x - t := sub_nonneg.mpr htx
  nlinarith

private lemma exp_ge_half_sq {u : ℝ} (hu : 0 ≤ u) : u ^ 2 / 2 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 3
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- If `f` is C¹ on `[X₀, ∞)` with `f'(x) ≥ c * exp(x^4 / 4)` (`c > 0`, `X₀ ≥ 1`), then
`w(x) * f(x)^2` cannot be integrable on `[X₀, ∞)`. -/
private lemma not_integrableOn_of_deriv_ge_exp {f f' : ℝ → ℝ} {c X₀ : ℝ}
    (hc : 0 < c) (hX₀ : 1 ≤ X₀)
    (hderiv : ∀ x, X₀ ≤ x → HasDerivAt f (f' x) x)
    (hcont : ContinuousOn f' (Ici X₀))
    (hge : ∀ x, X₀ ≤ x → c * Real.exp (x ^ 4 / 4) ≤ f' x)
    (hint : IntegrableOn (fun x => w x * (f x) ^ 2) (Ici X₀) volume) : False := by
  have hdiff_ge : ∀ a b, X₀ ≤ a → a ≤ b →
      ∫ t in a..b, c * Real.exp (t ^ 4 / 4) ≤ f b - f a := by
    intro a b ha hab
    have hsub : uIcc a b ⊆ Ici X₀ := by
      rw [uIcc_of_le hab]
      intro t ht
      exact le_trans ha ht.1
    have hftc : ∫ t in a..b, f' t = f b - f a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hderiv t (hsub ht)) ?_
      exact (hcont.mono hsub).intervalIntegrable
    rw [← hftc]
    refine intervalIntegral.integral_mono_on hab ?_ ?_ (fun t ht => hge t (le_trans ha ht.1))
    · exact Continuous.intervalIntegrable (by fun_prop) a b
    · exact (hcont.mono hsub).intervalIntegrable
  have hf_mono : ∀ a b, X₀ ≤ a → a ≤ b → f a ≤ f b := by
    intro a b ha hab
    have h1 := hdiff_ge a b ha hab
    have h2 : 0 ≤ ∫ t in a..b, c * Real.exp (t ^ 4 / 4) :=
      intervalIntegral.integral_nonneg hab (fun t _ => by positivity)
    linarith
  set X₁ := max (X₀ + 1) (X₀ + (|f X₀| + 1) / c)
  have hX₁_ge : X₀ + 1 ≤ X₁ := le_max_left _ _
  have hX₁_X₀ : X₀ ≤ X₁ := by linarith
  have hf_X₁_nonneg : 0 ≤ f X₁ := by
    have h1 := hdiff_ge X₀ X₁ le_rfl hX₁_X₀
    have h2 : c * (X₁ - X₀) ≤ ∫ t in X₀..X₁, c * Real.exp (t ^ 4 / 4) := by
      have hconst : ∫ _t in X₀..X₁, c = c * (X₁ - X₀) := by
        simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hX₁_X₀
        intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) X₀ X₁) ?_
      intro t _
      have hexp : (1 : ℝ) ≤ Real.exp (t ^ 4 / 4) := Real.one_le_exp (by positivity)
      nlinarith
    have h3 : (|f X₀| + 1) / c ≤ X₁ - X₀ := by
      have : X₀ + (|f X₀| + 1) / c ≤ X₁ := le_max_right _ _
      linarith
    have h4 : |f X₀| + 1 ≤ c * (X₁ - X₀) := by
      have := mul_le_mul_of_nonneg_left h3 hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    have h5 : -|f X₀| ≤ f X₀ := neg_abs_le _
    linarith
  have hbound : ∀ x, X₁ + 1 ≤ x →
      (c ^ 2 * Real.exp (-1) / 128) * x ^ 2 ≤ w x * (f x) ^ 2 := by
    intro x hx
    have hx2 : 2 ≤ x := by linarith
    have hx_pos : 0 < x := by linarith
    set δ := 1 / (2 * x ^ 3)
    have hδ_pos : 0 < δ := by positivity
    have hδ_le : δ ≤ 1 := by
      dsimp [δ]
      rw [div_le_one (by positivity)]
      have h8 : (2 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx2 3
      norm_num at h8
      linarith
    have hxm_ge_X₁ : X₁ ≤ x - δ := by linarith
    have hxm_ge_X₀ : X₀ ≤ x - δ := by linarith
    have hxm_nonneg : 0 ≤ x - δ := by linarith
    have hf_xm_nonneg : 0 ≤ f (x - δ) := le_trans hf_X₁_nonneg (hf_mono X₁ (x - δ) hX₁_X₀ hxm_ge_X₁)
    have hdiff := hdiff_ge (x - δ) x hxm_ge_X₀ (by linarith)
    have hint_ge :
        δ * (c * Real.exp (-1 / 2) * Real.exp (x ^ 4 / 4)) ≤
          ∫ t in (x - δ)..x, c * Real.exp (t ^ 4 / 4) := by
      have hconst : ∫ _t in (x - δ)..x, (c * Real.exp (-1 / 2) * Real.exp (x ^ 4 / 4)) =
          δ * (c * Real.exp (-1 / 2) * Real.exp (x ^ 4 / 4)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
      intro t ht
      have ht0 : 0 ≤ t := le_trans hxm_nonneg ht.1
      have hqd := quartic_diff_le ht0 ht.2
      have hxd : x ^ 3 * (x - t) ≤ 1 / 2 := by
        have h1 : x - t ≤ δ := by linarith [ht.1]
        have h2 : x ^ 3 * (x - t) ≤ x ^ 3 * δ := mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : x ^ 3 * δ = 1 / 2 := by
          dsimp [δ]; field_simp
        linarith
      have hexp_le : Real.exp (-1 / 2) * Real.exp (x ^ 4 / 4) ≤ Real.exp (t ^ 4 / 4) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      nlinarith
    have hfx_ge : c * Real.exp (-1 / 2) / (2 * x ^ 3) * Real.exp (x ^ 4 / 4) ≤ f x := by
      have hmul : δ * (c * Real.exp (-1 / 2) * Real.exp (x ^ 4 / 4)) =
          c * Real.exp (-1 / 2) / (2 * x ^ 3) * Real.exp (x ^ 4 / 4) := by
        dsimp [δ]; ring
      linarith
    have hfx_pos : 0 ≤ c * Real.exp (-1 / 2) / (2 * x ^ 3) * Real.exp (x ^ 4 / 4) := by positivity
    have hsq : (c * Real.exp (-1 / 2) / (2 * x ^ 3) * Real.exp (x ^ 4 / 4)) ^ 2 ≤ (f x) ^ 2 :=
      pow_le_pow_left₀ hfx_pos hfx_ge 2
    have hmul_w := mul_le_mul_of_nonneg_left hsq (w_nonneg x)
    have hsimp : w x * (c * Real.exp (-1 / 2) / (2 * x ^ 3) * Real.exp (x ^ 4 / 4)) ^ 2 =
        c ^ 2 * Real.exp (-1) / (4 * x ^ 6) * Real.exp (x ^ 4 / 4) := by
      unfold w
      have he1 : Real.exp (-x ^ 4 / 4) * (Real.exp (x ^ 4 / 4)) ^ 2 = Real.exp (x ^ 4 / 4) := by
        rw [sq, ← mul_assoc, ← Real.exp_add]
        have : -x ^ 4 / 4 + x ^ 4 / 4 = 0 := by ring
        rw [this, Real.exp_zero, one_mul]
      have he2 : (Real.exp (-1 / 2 : ℝ)) ^ 2 = Real.exp (-1) := by
        rw [sq, ← Real.exp_add]; norm_num
      calc Real.exp (-x ^ 4 / 4) * (c * Real.exp (-1 / 2) / (2 * x ^ 3) * Real.exp (x ^ 4 / 4)) ^ 2
          = (c ^ 2 * (Real.exp (-1 / 2)) ^ 2 / (4 * x ^ 6)) *
              (Real.exp (-x ^ 4 / 4) * (Real.exp (x ^ 4 / 4)) ^ 2) := by ring
        _ = c ^ 2 * Real.exp (-1) / (4 * x ^ 6) * Real.exp (x ^ 4 / 4) := by rw [he1, he2]
    have hexp_poly : x ^ 8 / 32 ≤ Real.exp (x ^ 4 / 4) := by
      have h := exp_ge_half_sq (u := x ^ 4 / 4) (by positivity)
      linarith
    have hfinal : (c ^ 2 * Real.exp (-1) / 128) * x ^ 2 ≤
        c ^ 2 * Real.exp (-1) / (4 * x ^ 6) * Real.exp (x ^ 4 / 4) := by
      have h1 := mul_le_mul_of_nonneg_left hexp_poly
        (show 0 ≤ c ^ 2 * Real.exp (-1) / (4 * x ^ 6) by positivity)
      have h2 : c ^ 2 * Real.exp (-1) / (4 * x ^ 6) * (x ^ 8 / 32) =
          (c ^ 2 * Real.exp (-1) / 128) * x ^ 2 := by
        field_simp
        ring
      linarith
    linarith
  set K := c ^ 2 * Real.exp (-1) / 128
  have hK : 0 < K := by positivity
  set X₂ := max (X₁ + 1) (1 / K + 1)
  have hX₂_ge_X₀ : X₀ ≤ X₂ := le_trans (by linarith) (le_max_left _ _)
  have hge1 : ∀ x, X₂ ≤ x → (1 : ℝ) ≤ w x * (f x) ^ 2 := by
    intro x hx
    have hx1 : X₁ + 1 ≤ x := le_trans (le_max_left _ _) hx
    have hxK : 1 / K + 1 ≤ x := le_trans (le_max_right _ _) hx
    have hx_ge1 : 1 ≤ x := by
      have : 0 ≤ 1 / K := by positivity
      linarith
    have hx_le_sq : x ≤ x ^ 2 := by nlinarith
    have h1 : 1 ≤ K * x := by
      have := mul_le_mul_of_nonneg_left (show 1 / K ≤ x by linarith) hK.le
      rwa [mul_one_div_cancel hK.ne'] at this
    have h2 : K * x ≤ K * x ^ 2 := mul_le_mul_of_nonneg_left hx_le_sq hK.le
    exact le_trans (le_trans h1 h2) (hbound x hx1)
  set I := ∫ x in Ici X₀, w x * (f x) ^ 2 ∂volume
  have hI_nonneg : 0 ≤ I :=
    setIntegral_nonneg measurableSet_Ici fun x _ => mul_nonneg (w_nonneg x) (sq_nonneg _)
  set M := I + 1
  have hM_pos : 0 < M := by linarith
  have hsub_Ici : Ioc X₂ (X₂ + M) ⊆ Ici X₀ := fun x hx => le_trans hX₂_ge_X₀ hx.1.le
  have hint_le : M ≤ ∫ x in Ioc X₂ (X₂ + M), w x * (f x) ^ 2 ∂volume := by
    calc M = ∫ _x in Ioc X₂ (X₂ + M), (1 : ℝ) ∂volume := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (by linarith)]
          ring
      _ ≤ ∫ x in Ioc X₂ (X₂ + M), w x * (f x) ^ 2 ∂volume :=
          setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub_Ici)
            measurableSet_Ioc (fun x hx => hge1 x hx.1.le)
  have hle_total : ∫ x in Ioc X₂ (X₂ + M), w x * (f x) ^ 2 ∂volume ≤ I :=
    setIntegral_mono_set hint
      (Eventually.of_forall fun x => mul_nonneg (w_nonneg x) (sq_nonneg _))
      (Eventually.of_forall hsub_Ici)
  linarith

/-- Symmetry helper: reflecting `x ↦ -x` preserves all hypotheses of `H3`. -/
private lemma neg_preserves_hyp {lam : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ)
    (hode : ∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -lam * ψ x)
    (hint : Integrable (fun x => (ψ x) ^ 2) (speedMeasure 1))
    (hnorm : (∫ x, (ψ x) ^ 2 ∂speedMeasure 1) = 1) :
    let φ := fun x => ψ (-x)
    ContDiff ℝ 2 φ ∧
    (∀ x, deriv (deriv φ) x - x ^ 3 * deriv φ x = -lam * φ x) ∧
    Integrable (fun x => (φ x) ^ 2) (speedMeasure 1) ∧
    (∫ x, (φ x) ^ 2 ∂speedMeasure 1) = 1 := by
  intro φ
  have ⟨_, hψ1, _, hψ'1⟩ := contDiff_two_props hψ
  have hφ_cd : ContDiff ℝ 2 φ := hψ.comp contDiff_neg
  have hderiv1 : ∀ x, deriv φ x = -deriv ψ (-x) := by
    intro x
    have h := (hψ1 (-x)).hasDerivAt.comp x (hasDerivAt_neg x)
    have h2 : HasDerivAt φ (deriv ψ (-x) * (-1)) x := h
    simpa [mul_neg_one] using h2.deriv
  have hderiv2 : ∀ x, deriv (deriv φ) x = deriv (deriv ψ) (-x) := by
    intro x
    have hfun : deriv φ = fun t => -deriv ψ (-t) := funext hderiv1
    rw [hfun]
    have h := ((hψ'1 (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg
    have h2 : HasDerivAt (fun t => -deriv ψ (-t)) (-(deriv (deriv ψ) (-x) * (-1))) x := h
    simpa using h2.deriv
  have hφ_ode : ∀ x, deriv (deriv φ) x - x ^ 3 * deriv φ x = -lam * φ x := by
    intro x
    rw [hderiv2 x, hderiv1 x]
    have h := hode (-x)
    have hpow : (-x) ^ 3 = -(x ^ 3) := by ring
    rw [hpow] at h
    dsimp [φ]
    linarith
  have hhint : Integrable (fun x => w x * (ψ x) ^ 2) volume :=
    (integrable_speedMeasure_iff _).mp hint
  have hφ_int : Integrable (fun x => (φ x) ^ 2) (speedMeasure 1) := by
    rw [integrable_speedMeasure_iff]
    have hcomp := hhint.comp_neg
    refine hcomp.congr (Eventually.of_forall fun x => ?_)
    simp [φ, w_neg]
  have hφ_norm : (∫ x, (φ x) ^ 2 ∂speedMeasure 1) = 1 := by
    rw [integral_speedMeasure_eq]
    have hnorm' : (∫ x, w x * (ψ x) ^ 2 ∂volume) = 1 := by
      rwa [integral_speedMeasure_eq] at hnorm
    have heq : (fun x => w x * (φ x) ^ 2) = fun x => w (-x) * (ψ (-x)) ^ 2 := by
      funext x; simp [φ, w_neg]
    rw [heq, MeasureTheory.integral_neg_eq_self (fun x => w x * (ψ x) ^ 2) volume, hnorm']
  exact ⟨hφ_cd, hφ_ode, hφ_int, hφ_norm⟩

/-- Derivative of the boundary flux `P(x) = w(x) * ψ(x) * ψ'(x)`. -/
private lemma hasDerivAt_P {lam : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ)
    (hode : ∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -lam * ψ x) (x : ℝ) :
    HasDerivAt (fun t => w t * ψ t * deriv ψ t)
      (w x * (deriv ψ x) ^ 2 - lam * (w x * (ψ x) ^ 2)) x := by
  have ⟨_, hψ_diff, _, hψ'_diff⟩ := contDiff_two_props hψ
  have hwψ' : HasDerivAt (fun t => w t * deriv ψ t) (-lam * w x * ψ x) x := by
    have h := (hasDerivAt_w x).mul (hψ'_diff x).hasDerivAt
    have heq : (-x ^ 3 * w x) * deriv ψ x + w x * deriv (deriv ψ) x = -lam * w x * ψ x := by
      have h1 := hode x
      calc (-x ^ 3 * w x) * deriv ψ x + w x * deriv (deriv ψ) x
          = w x * (deriv (deriv ψ) x - x ^ 3 * deriv ψ x) := by ring
        _ = w x * (-lam * ψ x) := by rw [h1]
        _ = -lam * w x * ψ x := by ring
    rwa [heq] at h
  have hprod := hwψ'.mul (hψ_diff x).hasDerivAt
  have hfun : ((fun t => w t * deriv ψ t) * ψ) = (fun t => w t * ψ t * deriv ψ t) := by
    funext t; simp [Pi.mul_apply]; ring
  have hval : (-lam * w x * ψ x) * ψ x + (w x * deriv ψ x) * deriv ψ x =
      w x * (deriv ψ x) ^ 2 - lam * (w x * (ψ x) ^ 2) := by ring
  rwa [hfun, hval] at hprod

/-- FTC identity for `P(x) = w(x) * ψ(x) * ψ'(x)`. -/
private lemma P_sub_eq {lam : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ)
    (hode : ∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -lam * ψ x) (a b : ℝ) :
    w b * ψ b * deriv ψ b - w a * ψ a * deriv ψ a =
      (∫ t in a..b, w t * (deriv ψ t) ^ 2) - lam * (∫ t in a..b, w t * (ψ t) ^ 2) := by
  have ⟨hψ_cont, _, hψ'_cont, _⟩ := contDiff_two_props hψ
  have hc1 : Continuous (fun t => w t * (deriv ψ t) ^ 2) := continuous_w.mul (hψ'_cont.pow 2)
  have hc2 : Continuous (fun t => w t * (ψ t) ^ 2) := continuous_w.mul (hψ_cont.pow 2)
  have hftc : ∫ t in a..b, (w t * (deriv ψ t) ^ 2 - lam * (w t * (ψ t) ^ 2)) =
      w b * ψ b * deriv ψ b - w a * ψ a * deriv ψ a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_P hψ hode t)
      ((hc1.sub (hc2.const_mul lam)).intervalIntegrable a b)
  rw [← hftc, intervalIntegral.integral_sub (hc1.intervalIntegrable a b)
    ((hc2.const_mul lam).intervalIntegrable a b), intervalIntegral.integral_const_mul]

/-- `P(x) = w(x) * ψ(x) * ψ'(x)` cannot stay `≤ -δ < 0` eventually. -/
private lemma no_eventually_neg_P {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) :
    ¬ ∃ X₀ δ : ℝ, 0 < δ ∧ ∀ x, X₀ ≤ x → w x * ψ x * deriv ψ x ≤ -δ := by
  have ⟨hψ_cont, hψ_diff, hψ'_cont, _⟩ := contDiff_two_props hψ
  rintro ⟨X₀, δ, hδ, hle⟩
  have hsq_deriv : ∀ x, HasDerivAt (fun t => (ψ t) ^ 2) (2 * ψ x * deriv ψ x) x := by
    intro x
    have h := (hψ_diff x).hasDerivAt.mul (hψ_diff x).hasDerivAt
    have hfun : (ψ * ψ) = fun t => (ψ t) ^ 2 := by funext t; simp [Pi.mul_apply, sq]
    have hval : deriv ψ x * ψ x + ψ x * deriv ψ x = 2 * ψ x * deriv ψ x := by ring
    rwa [hfun, hval] at h
  set x := X₀ + ((ψ X₀) ^ 2 + 1) / (2 * δ)
  have hX₀x : X₀ ≤ x := by
    have : 0 ≤ ((ψ X₀) ^ 2 + 1) / (2 * δ) := by positivity
    linarith
  have hc : Continuous (fun t => 2 * ψ t * deriv ψ t) :=
    (continuous_const.mul hψ_cont).mul hψ'_cont
  have hftc : ∫ t in X₀..x, 2 * ψ t * deriv ψ t = (ψ x) ^ 2 - (ψ X₀) ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hsq_deriv t)
      (hc.intervalIntegrable X₀ x)
  have hmono : ∫ t in X₀..x, 2 * ψ t * deriv ψ t ≤ ∫ _t in X₀..x, (-2 * δ) := by
    refine intervalIntegral.integral_mono_on hX₀x
      (hc.intervalIntegrable X₀ x) intervalIntegrable_const ?_
    intro t ht
    have hPt : w t * ψ t * deriv ψ t ≤ -δ := hle t ht.1
    have hw1 : w t ≤ 1 := w_le_one t
    have hw0 : 0 < w t := w_pos t
    have hprod_neg : ψ t * deriv ψ t ≤ 0 := by nlinarith
    have h1 : ψ t * deriv ψ t ≤ w t * (ψ t * deriv ψ t) := by nlinarith
    linarith
  have hconst : ∫ _t in X₀..x, (-2 * δ) = -(2 * δ) * (x - X₀) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hval : (2 * δ) * (x - X₀) = (ψ X₀) ^ 2 + 1 := by
    dsimp [x]
    have hne : (2 * δ : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hsq_nonneg : 0 ≤ (ψ x) ^ 2 := sq_nonneg _
  linarith

/-- `P(x) = w(x) * ψ(x) * ψ'(x)` cannot stay `≥ δ > 0` eventually (2-step Cauchy-Schwarz bootstrap). -/
private lemma no_eventually_pos_P {lam : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ)
    (hode : ∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -lam * ψ x)
    (hint : Integrable (fun x => (ψ x) ^ 2) (speedMeasure 1))
    (hnorm : (∫ x, (ψ x) ^ 2 ∂speedMeasure 1) = 1) :
    ¬ ∃ X₀ δ : ℝ, 0 < δ ∧ ∀ x, X₀ ≤ x → δ ≤ w x * ψ x * deriv ψ x := by
  have ⟨hψ_cont, hψ_diff, hψ'_cont, _⟩ := contDiff_two_props hψ
  have hint_vol : Integrable (fun x => w x * (ψ x) ^ 2) volume :=
    (integrable_speedMeasure_iff _).mp hint
  have hnorm_vol : (∫ x, w x * (ψ x) ^ 2 ∂volume) = 1 := by
    rwa [integral_speedMeasure_eq] at hnorm
  have hc1 : Continuous (fun t => w t * (ψ t) ^ 2) := continuous_w.mul (hψ_cont.pow 2)
  have hc2 : Continuous (fun t => w t * (deriv ψ t) ^ 2) := continuous_w.mul (hψ'_cont.pow 2)
  set P : ℝ → ℝ := fun x => w x * ψ x * deriv ψ x
  have hcP : Continuous P := (continuous_w.mul hψ_cont).mul hψ'_cont
  have hint_ab_le_one : ∀ a b, a ≤ b → ∫ t in a..b, w t * (ψ t) ^ 2 ≤ 1 := by
    intro a b hab
    rw [intervalIntegral.integral_of_le hab, ← hnorm_vol]
    exact setIntegral_le_integral hint_vol
      (Eventually.of_forall fun x => mul_nonneg (w_nonneg x) (sq_nonneg _))
  rintro ⟨X₀, δ, hδ, hge⟩
  -- Key Cauchy-Schwarz step: for X₀ ≤ a ≤ b, (∫_a^b P)^2 ≤ P b + |lam|
  have hcs : ∀ a b, X₀ ≤ a → a ≤ b → (∫ t in a..b, P t) ^ 2 ≤ P b + |lam| := by
    intro a b ha hab
    set α := ∫ t in a..b, P t
    have hα_nonneg : 0 ≤ α :=
      intervalIntegral.integral_nonneg hab (fun t ht => le_trans hδ.le (hge t (le_trans ha ht.1)))
    by_cases hα0 : α = 0
    · rw [hα0, sq, mul_zero]
      have hPb : 0 ≤ P b := le_trans hδ.le (hge b (le_trans ha hab))
      have hlam : 0 ≤ |lam| := abs_nonneg lam
      linarith
    have hα_pos : 0 < α := lt_of_le_of_ne hα_nonneg (Ne.symm hα0)
    have hpt : ∀ t, 2 * P t ≤ α * (w t * (ψ t) ^ 2) + (1 / α) * (w t * (deriv ψ t) ^ 2) := by
      intro t
      have hsq : 0 ≤ (α * ψ t - deriv ψ t) ^ 2 := sq_nonneg _
      have h1 : 2 * α * (ψ t * deriv ψ t) ≤ α ^ 2 * (ψ t) ^ 2 + (deriv ψ t) ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (w_nonneg t)
      have h3 := div_le_div_of_nonneg_right h2 hα_pos.le
      have hlhs : w t * (2 * α * (ψ t * deriv ψ t)) / α = 2 * P t := by
        dsimp [P]; field_simp
      have hrhs : w t * (α ^ 2 * (ψ t) ^ 2 + (deriv ψ t) ^ 2) / α =
          α * (w t * (ψ t) ^ 2) + (1 / α) * (w t * (deriv ψ t) ^ 2) := by
        field_simp
      linarith
    have hint_ineq : 2 * α ≤ α * (∫ t in a..b, w t * (ψ t) ^ 2) +
        (1 / α) * (∫ t in a..b, w t * (deriv ψ t) ^ 2) := by
      have h1 : ∫ t in a..b, 2 * P t ≤
          ∫ t in a..b, (α * (w t * (ψ t) ^ 2) + (1 / α) * (w t * (deriv ψ t) ^ 2)) :=
        intervalIntegral.integral_mono_on hab
          ((hcP.const_mul 2).intervalIntegrable a b)
          (((hc1.const_mul α).add (hc2.const_mul (1 / α))).intervalIntegrable a b)
          (fun t _ => hpt t)
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add ((hc1.const_mul α).intervalIntegrable a b)
          ((hc2.const_mul (1 / α)).intervalIntegrable a b),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
      exact h1
    have hI1 : ∫ t in a..b, w t * (ψ t) ^ 2 ≤ 1 := hint_ab_le_one a b hab
    have hI1_nn : 0 ≤ ∫ t in a..b, w t * (ψ t) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun t _ => mul_nonneg (w_nonneg t) (sq_nonneg _))
    have hI2 : ∫ t in a..b, w t * (deriv ψ t) ^ 2 ≤ P b + |lam| := by
      have hsub := P_sub_eq hψ hode a b
      have hPa : 0 ≤ P a := le_trans hδ.le (hge a ha)
      have hlam_bound : lam * (∫ t in a..b, w t * (ψ t) ^ 2) ≤ |lam| := by
        calc lam * (∫ t in a..b, w t * (ψ t) ^ 2)
            ≤ |lam| * (∫ t in a..b, w t * (ψ t) ^ 2) :=
              mul_le_mul_of_nonneg_right (le_abs_self lam) hI1_nn
          _ ≤ |lam| * 1 := mul_le_mul_of_nonneg_left hI1 (abs_nonneg lam)
          _ = |lam| := mul_one _
      dsimp [P] at hPa ⊢
      linarith
    have h2 : 2 * α ≤ α * 1 + (1 / α) * (P b + |lam|) := by
      have hA : α * (∫ t in a..b, w t * (ψ t) ^ 2) ≤ α * 1 :=
        mul_le_mul_of_nonneg_left hI1 hα_pos.le
      have hB : (1 / α) * (∫ t in a..b, w t * (deriv ψ t) ^ 2) ≤ (1 / α) * (P b + |lam|) :=
        mul_le_mul_of_nonneg_left hI2 (by positivity)
      linarith
    have h3 : α ≤ (1 / α) * (P b + |lam|) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 hα_pos.le
    have h5 : α * ((1 / α) * (P b + |lam|)) = P b + |lam| := by field_simp
    rw [h5, ← sq] at h4
    exact h4
  -- Bootstrap 1: P b ≥ (δ^2 / 8) * b^2 for all b ≥ X₁
  set c₁ := δ ^ 2 / 8
  have hc₁ : 0 < c₁ := by positivity
  set X₁ := max (max X₀ 1) (2 * |X₀| + Real.sqrt (|lam| / c₁) + 2)
  have hX₁_ge_X₀ : X₀ ≤ X₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hX₁_ge1 : 1 ≤ X₁ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hP_quad : ∀ b, X₁ ≤ b → c₁ * b ^ 2 ≤ P b := by
    intro b hb
    have hb_X₀ : X₀ ≤ b := le_trans hX₁_ge_X₀ hb
    have hb_big : 2 * |X₀| + Real.sqrt (|lam| / c₁) + 2 ≤ b :=
      le_trans (le_max_right _ _) hb
    have hhalf : b / 2 ≤ b - X₀ := by
      have : X₀ ≤ |X₀| := le_abs_self X₀
      have : 0 ≤ Real.sqrt (|lam| / c₁) := Real.sqrt_nonneg _
      linarith
    have hint_ge : δ * (b / 2) ≤ ∫ t in X₀..b, P t := by
      have hconst : ∫ _t in X₀..b, δ = δ * (b - X₀) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have h1 : ∫ _t in X₀..b, δ ≤ ∫ t in X₀..b, P t :=
        intervalIntegral.integral_mono_on hb_X₀ intervalIntegrable_const
          (hcP.intervalIntegrable X₀ b) (fun t ht => hge t ht.1)
      nlinarith
    have hsq := hcs X₀ b le_rfl hb_X₀
    have hb_pos : 0 < b := by
      have : 0 ≤ Real.sqrt (|lam| / c₁) := Real.sqrt_nonneg _
      have : 0 ≤ |X₀| := abs_nonneg _
      linarith
    have hsq1 : (δ * (b / 2)) ^ 2 ≤ (∫ t in X₀..b, P t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hint_ge 2
    have hlam_le : |lam| ≤ c₁ * b ^ 2 := by
      have hsb : Real.sqrt (|lam| / c₁) ≤ b := by
        have : 0 ≤ |X₀| := abs_nonneg _
        linarith
      have hsqb : |lam| / c₁ ≤ b ^ 2 := by
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsb 2
        rwa [Real.sq_sqrt (by positivity)] at h
      have := mul_le_mul_of_nonneg_left hsqb hc₁.le
      rwa [mul_div_cancel₀ _ hc₁.ne'] at this
    have hident : (δ * (b / 2)) ^ 2 = 2 * (c₁ * b ^ 2) := by dsimp [c₁]; ring
    linarith
  -- Bootstrap 2: P b ≥ c₂ * b^6 for all b ≥ X₂
  set c₂ := (c₁ / 8) ^ 2 / 2
  have hc₂ : 0 < c₂ := by positivity
  set X₂ := max (2 * X₁) (|lam| / c₂ + 2)
  have hX₂_ge_2X₁ : 2 * X₁ ≤ X₂ := le_max_left _ _
  have hX₂_ge2 : 2 ≤ X₂ := by linarith
  have hP_six : ∀ b, X₂ ≤ b → c₂ * b ^ 6 ≤ P b := by
    intro b hb
    have hb_ge_2X₁ : 2 * X₁ ≤ b := le_trans hX₂_ge_2X₁ hb
    have hb_ge2 : 2 ≤ b := le_trans hX₂_ge2 hb
    have hhalf_ge_X₁ : X₁ ≤ b / 2 := by linarith
    have hhalf_ge_X₀ : X₀ ≤ b / 2 := le_trans hX₁_ge_X₀ hhalf_ge_X₁
    have hhalf_le_b : b / 2 ≤ b := by linarith
    have hint_ge : (c₁ / 8) * b ^ 3 ≤ ∫ t in (b / 2)..b, P t := by
      have hconst : ∫ _t in (b / 2)..b, (c₁ * (b / 2) ^ 2) = (c₁ / 8) * b ^ 3 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hhalf_le_b intervalIntegrable_const
        (hcP.intervalIntegrable _ _) ?_
      intro t ht
      have h1 : c₁ * t ^ 2 ≤ P t := hP_quad t (le_trans hhalf_ge_X₁ ht.1)
      have h2 : (b / 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by linarith) ht.1 2
      nlinarith
    have hsq := hcs (b / 2) b hhalf_ge_X₀ hhalf_le_b
    have hsq1 : ((c₁ / 8) * b ^ 3) ^ 2 ≤ (∫ t in (b / 2)..b, P t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hint_ge 2
    have hlam_le : |lam| ≤ c₂ * b ^ 6 := by
      have hb1 : |lam| / c₂ ≤ b := by
        have := le_trans (le_max_right _ _) hb
        linarith
      have hb6 : b ≤ b ^ 6 := by
        have h1 : (1 : ℝ) ≤ b ^ 5 := one_le_pow₀ (by linarith)
        nlinarith
      have := mul_le_mul_of_nonneg_left (le_trans hb1 hb6) hc₂.le
      rwa [mul_div_cancel₀ _ hc₂.ne'] at this
    have hident : ((c₁ / 8) * b ^ 3) ^ 2 = 2 * (c₂ * b ^ 6) := by dsimp [c₂]; ring
    linarith
  -- Contradiction: (ψ^2)' ≥ 2 * c₂ * t^6 * exp(t^4 / 4) forces w x * ψ(x)^2 ≥ 1 for large x
  have hsq_deriv : ∀ x, HasDerivAt (fun t => (ψ t) ^ 2) (2 * ψ x * deriv ψ x) x := by
    intro x
    have h := (hψ_diff x).hasDerivAt.mul (hψ_diff x).hasDerivAt
    have hfun : (ψ * ψ) = fun t => (ψ t) ^ 2 := by funext t; simp [Pi.mul_apply, sq]
    have hval : deriv ψ x * ψ x + ψ x * deriv ψ x = 2 * ψ x * deriv ψ x := by ring
    rwa [hfun, hval] at h
  have hc_2ψ : Continuous (fun t => 2 * ψ t * deriv ψ t) :=
    (continuous_const.mul hψ_cont).mul hψ'_cont
  set K := c₂ * Real.exp (-1 / 2) / 64
  have hK : 0 < K := by positivity
  set X₃ := max (X₂ + 1) (1 / K + 1)
  have hge1 : ∀ x, X₃ ≤ x → (1 : ℝ) ≤ w x * (ψ x) ^ 2 := by
    intro x hx
    have hx_X₂ : X₂ + 1 ≤ x := le_trans (le_max_left _ _) hx
    have hx_K : 1 / K + 1 ≤ x := le_trans (le_max_right _ _) hx
    have hx3 : 3 ≤ x := by linarith
    set δx := 1 / (2 * x ^ 3)
    have hδx_pos : 0 < δx := by positivity
    have hδx_le : δx ≤ 1 := by
      dsimp [δx]
      rw [div_le_one (by positivity)]
      have h27 : (3 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx3 3
      norm_num at h27
      linarith
    have hxm_ge_X₂ : X₂ ≤ x - δx := by linarith
    have hxm_ge_half : x / 2 ≤ x - δx := by linarith
    have hftc : ∫ t in (x - δx)..x, 2 * ψ t * deriv ψ t = (ψ x) ^ 2 - (ψ (x - δx)) ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hsq_deriv t)
        (hc_2ψ.intervalIntegrable _ _)
    have hmono : δx * (2 * c₂ * (x / 2) ^ 6 * Real.exp (-1 / 2) * Real.exp (x ^ 4 / 4)) ≤
        ∫ t in (x - δx)..x, 2 * ψ t * deriv ψ t := by
      have hconst : ∫ _t in (x - δx)..x,
          (2 * c₂ * (x / 2) ^ 6 * Real.exp (-1 / 2) * Real.exp (x ^ 4 / 4)) =
          δx * (2 * c₂ * (x / 2) ^ 6 * Real.exp (-1 / 2) * Real.exp (x ^ 4 / 4)) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hc_2ψ.intervalIntegrable _ _) ?_
      intro t ht
      have ht_ge_X₂ : X₂ ≤ t := le_trans hxm_ge_X₂ ht.1
      have ht_ge_half : x / 2 ≤ t := le_trans hxm_ge_half ht.1
      have hPt : c₂ * t ^ 6 ≤ P t := hP_six t ht_ge_X₂
      have ht6 : (x / 2) ^ 6 ≤ t ^ 6 := pow_le_pow_left₀ (by linarith) ht_ge_half 6
      have hqd := quartic_diff_le (by linarith : 0 ≤ t) ht.2
      have hxd : x ^ 3 * (x - t) ≤ 1 / 2 := by
        have h1 : x - t ≤ δx := by linarith [ht.1]
        have h2 : x ^ 3 * (x - t) ≤ x ^ 3 * δx := mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : x ^ 3 * δx = 1 / 2 := by dsimp [δx]; field_simp
        linarith
      have hexp_le : Real.exp (-1 / 2) * Real.exp (x ^ 4 / 4) ≤ Real.exp (t ^ 4 / 4) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have h2ψ : 2 * ψ t * deriv ψ t = 2 * P t * Real.exp (t ^ 4 / 4) := by
        dsimp [P, w]
        have he : Real.exp (-t ^ 4 / 4) * Real.exp (t ^ 4 / 4) = 1 := by
          rw [← Real.exp_add]; have : -t ^ 4 / 4 + t ^ 4 / 4 = 0 := by ring
          rw [this, Real.exp_zero]
        calc 2 * ψ t * deriv ψ t
            = 2 * (Real.exp (-t ^ 4 / 4) * Real.exp (t ^ 4 / 4)) * ψ t * deriv ψ t := by
              rw [he]; ring
          _ = 2 * (Real.exp (-t ^ 4 / 4) * ψ t * deriv ψ t) * Real.exp (t ^ 4 / 4) := by ring
      rw [h2ψ]
      have h1 : 2 * c₂ * (x / 2) ^ 6 ≤ 2 * P t := by nlinarith
      have h3 : 0 ≤ Real.exp (-1 / 2) * Real.exp (x ^ 4 / 4) := by positivity
      have h4 : 0 ≤ 2 * P t := by linarith [show 0 ≤ 2 * c₂ * (x / 2) ^ 6 by positivity]
      calc 2 * c₂ * (x / 2) ^ 6 * Real.exp (-1 / 2) * Real.exp (x ^ 4 / 4)
          = (2 * c₂ * (x / 2) ^ 6) * (Real.exp (-1 / 2) * Real.exp (x ^ 4 / 4)) := by ring
        _ ≤ (2 * P t) * Real.exp (t ^ 4 / 4) := mul_le_mul h1 hexp_le h3 h4
    have hψx_ge : K * x ^ 3 * Real.exp (x ^ 4 / 4) ≤ (ψ x) ^ 2 := by
      have hsq_nn : 0 ≤ (ψ (x - δx)) ^ 2 := sq_nonneg _
      have hident : δx * (2 * c₂ * (x / 2) ^ 6 * Real.exp (-1 / 2) * Real.exp (x ^ 4 / 4)) =
          K * x ^ 3 * Real.exp (x ^ 4 / 4) := by
        dsimp [δx, K]
        have hxne : x ≠ 0 := by linarith
        field_simp
        ring
      linarith
    have hmul_w := mul_le_mul_of_nonneg_left hψx_ge (w_nonneg x)
    have hw_cancel : w x * (K * x ^ 3 * Real.exp (x ^ 4 / 4)) = K * x ^ 3 := by
      unfold w
      have he : Real.exp (-x ^ 4 / 4) * Real.exp (x ^ 4 / 4) = 1 := by
        rw [← Real.exp_add]; have : -x ^ 4 / 4 + x ^ 4 / 4 = 0 := by ring
        rw [this, Real.exp_zero]
      calc Real.exp (-x ^ 4 / 4) * (K * x ^ 3 * Real.exp (x ^ 4 / 4))
          = K * x ^ 3 * (Real.exp (-x ^ 4 / 4) * Real.exp (x ^ 4 / 4)) := by ring
        _ = K * x ^ 3 := by rw [he, mul_one]
    have h1_le_Kx : 1 ≤ K * x := by
      have := mul_le_mul_of_nonneg_left (show 1 / K ≤ x by linarith) hK.le
      rwa [mul_one_div_cancel hK.ne'] at this
    have hx_le_x3 : x ≤ x ^ 3 := by
      have h1 : (1 : ℝ) ≤ x ^ 2 := one_le_pow₀ (by linarith)
      nlinarith
    have hKx_le : K * x ≤ K * x ^ 3 := mul_le_mul_of_nonneg_left hx_le_x3 hK.le
    linarith
  have hint_two : (2 : ℝ) ≤ ∫ x in Ioc X₃ (X₃ + 2), w x * (ψ x) ^ 2 ∂volume := by
    calc (2 : ℝ) = ∫ _x in Ioc X₃ (X₃ + 2), (1 : ℝ) ∂volume := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (by linarith)]
          ring
      _ ≤ ∫ x in Ioc X₃ (X₃ + 2), w x * (ψ x) ^ 2 ∂volume :=
          setIntegral_mono_on (integrableOn_const (by simp)) hint_vol.integrableOn
            measurableSet_Ioc (fun x hx => hge1 x hx.1.le)
  have hle_one : ∫ x in Ioc X₃ (X₃ + 2), w x * (ψ x) ^ 2 ∂volume ≤ 1 := by
    rw [← hnorm_vol]
    exact setIntegral_le_integral hint_vol
      (Eventually.of_forall fun x => mul_nonneg (w_nonneg x) (sq_nonneg _))
  linarith

/-- The boundary flux `P(x) = w(x) * ψ(x) * ψ'(x)` tends to `0` as `x → +∞`. -/
private lemma tendsto_P_atTop {lam : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ)
    (hode : ∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -lam * ψ x)
    (hint : Integrable (fun x => (ψ x) ^ 2) (speedMeasure 1))
    (hnorm : (∫ x, (ψ x) ^ 2 ∂speedMeasure 1) = 1) :
    Tendsto (fun x => w x * ψ x * deriv ψ x) atTop (𝓝 0) := by
  have ⟨hψ_cont, _, _, _⟩ := contDiff_two_props hψ
  have hint_vol : Integrable (fun x => w x * (ψ x) ^ 2) volume :=
    (integrable_speedMeasure_iff _).mp hint
  have hnorm_vol : (∫ x, w x * (ψ x) ^ 2 ∂volume) = 1 := by
    rwa [integral_speedMeasure_eq] at hnorm
  have hc1 : Continuous (fun t => w t * (ψ t) ^ 2) := continuous_w.mul (hψ_cont.pow 2)
  have hint_ab_le_one : ∀ a b, a ≤ b → ∫ t in a..b, w t * (ψ t) ^ 2 ≤ 1 := by
    intro a b hab
    rw [intervalIntegral.integral_of_le hab, ← hnorm_vol]
    exact setIntegral_le_integral hint_vol
      (Eventually.of_forall fun x => mul_nonneg (w_nonneg x) (sq_nonneg _))
  have hno_neg := no_eventually_neg_P hψ
  have hno_pos := no_eventually_pos_P hψ hode hint hnorm
  set P : ℝ → ℝ := fun x => w x * ψ x * deriv ψ x
  set I : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, w t * (ψ t) ^ 2
  set Q : ℝ → ℝ := fun x => P x + lam * I x
  have hI_mono : Monotone I := by
    intro a b hab
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hc1.intervalIntegrable (μ := volume) 0 a) (hc1.intervalIntegrable (μ := volume) a b)
    have hnn : 0 ≤ ∫ t in a..b, w t * (ψ t) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun t _ => mul_nonneg (w_nonneg t) (sq_nonneg _))
    dsimp [I]; linarith
  have hI_bdd : BddAbove (range I) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, rfl⟩
    by_cases hx : 0 ≤ x
    · exact hint_ab_le_one 0 x hx
    · push Not at hx
      dsimp [I]
      rw [intervalIntegral.integral_symm]
      have hnn : 0 ≤ ∫ t in x..0, w t * (ψ t) ^ 2 :=
        intervalIntegral.integral_nonneg hx.le (fun t _ => mul_nonneg (w_nonneg t) (sq_nonneg _))
      linarith
  have hQ_mono : Monotone Q := by
    intro a b hab
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hc1.intervalIntegrable (μ := volume) 0 a) (hc1.intervalIntegrable (μ := volume) a b)
    have hsub := P_sub_eq hψ hode a b
    have hnn : 0 ≤ ∫ t in a..b, w t * (deriv ψ t) ^ 2 :=
      intervalIntegral.integral_nonneg hab (fun t _ => mul_nonneg (w_nonneg t) (sq_nonneg _))
    dsimp [Q, I, P]
    rw [← hadd]
    linarith
  have hQ_bdd : BddAbove (range Q) := by
    by_contra hnot
    have hQ_top : Tendsto Q atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      by_contra h
      push Not at h
      apply hnot
      refine ⟨b, ?_⟩
      rintro _ ⟨x, rfl⟩
      rcases h x with ⟨y, hxy, hy⟩
      exact le_trans (hQ_mono hxy) hy.le
    have hP_ge1 : ∃ X₀ : ℝ, ∀ x, X₀ ≤ x → 1 ≤ P x := by
      rw [tendsto_atTop_atTop] at hQ_top
      rcases hQ_top (1 + |lam|) with ⟨X₀, hX₀⟩
      refine ⟨max X₀ 0, fun x hx => ?_⟩
      have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
      have hQx : 1 + |lam| ≤ Q x := hX₀ x (le_trans (le_max_left _ _) hx)
      have hIx_nn : 0 ≤ I x :=
        intervalIntegral.integral_nonneg hx0 (fun t _ => mul_nonneg (w_nonneg t) (sq_nonneg _))
      have hIx_le : I x ≤ 1 := hint_ab_le_one 0 x hx0
      have hlamI : lam * I x ≤ |lam| := by
        calc lam * I x ≤ |lam| * I x := mul_le_mul_of_nonneg_right (le_abs_self lam) hIx_nn
          _ ≤ |lam| * 1 := mul_le_mul_of_nonneg_left hIx_le (abs_nonneg lam)
          _ = |lam| := mul_one _
      dsimp [Q] at hQx
      linarith
    rcases hP_ge1 with ⟨X₀, hX₀⟩
    exact hno_pos ⟨X₀, 1, one_pos, hX₀⟩
  have hI_lim : Tendsto I atTop (𝓝 (⨆ x, I x)) := tendsto_atTop_ciSup hI_mono hI_bdd
  have hQ_lim : Tendsto Q atTop (𝓝 (⨆ x, Q x)) := tendsto_atTop_ciSup hQ_mono hQ_bdd
  set L := (⨆ x, Q x) - lam * (⨆ x, I x)
  have hP_lim : Tendsto P atTop (𝓝 L) := by
    have hsub := hQ_lim.sub (hI_lim.const_mul lam)
    refine hsub.congr fun x => ?_
    dsimp [Q]; ring
  have hL0 : L = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : ∀ᶠ x in atTop, P x < L / 2 := hP_lim.eventually (gt_mem_nhds (by linarith))
      rw [eventually_atTop] at hev
      rcases hev with ⟨X₀, hX₀⟩
      exact hno_neg ⟨X₀, -L / 2, by linarith, fun x hx => by linarith [hX₀ x hx]⟩
    · have hev : ∀ᶠ x in atTop, L / 2 < P x := hP_lim.eventually (lt_mem_nhds (by linarith))
      rw [eventually_atTop] at hev
      rcases hev with ⟨X₀, hX₀⟩
      exact hno_pos ⟨X₀, L / 2, by linarith, fun x hx => (hX₀ x hx).le⟩
  rwa [hL0] at hP_lim

/-- Energy identity & nonnegativity: `0 ≤ lam` and `∫_a^b w (ψ')^2 ≤ lam` for all `a ≤ b`. -/
private lemma energy_bounds {lam : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ)
    (hode : ∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -lam * ψ x)
    (hint : Integrable (fun x => (ψ x) ^ 2) (speedMeasure 1))
    (hnorm : (∫ x, (ψ x) ^ 2 ∂speedMeasure 1) = 1) :
    0 ≤ lam ∧ ∀ a b, a ≤ b → ∫ t in a..b, w t * (deriv ψ t) ^ 2 ≤ lam := by
  have ⟨_, hψ_diff, hψ'_cont, _⟩ := contDiff_two_props hψ
  have hint_vol : Integrable (fun x => w x * (ψ x) ^ 2) volume :=
    (integrable_speedMeasure_iff _).mp hint
  have hnorm_vol : (∫ x, w x * (ψ x) ^ 2 ∂volume) = 1 := by
    rwa [integral_speedMeasure_eq] at hnorm
  set P : ℝ → ℝ := fun x => w x * ψ x * deriv ψ x
  have hP_pos : Tendsto P atTop (𝓝 0) := tendsto_P_atTop hψ hode hint hnorm
  have hP_neg : Tendsto (fun A => P (-A)) atTop (𝓝 0) := by
    have hsym := neg_preserves_hyp hψ hode hint hnorm
    have h1 := tendsto_P_atTop hsym.1 hsym.2.1 hsym.2.2.1 hsym.2.2.2
    have h2 : Tendsto (fun A => -(w A * ψ (-A) * deriv (fun x => ψ (-x)) A)) atTop (𝓝 0) := by
      simpa using h1.neg
    refine h2.congr fun A => ?_
    have hd : deriv (fun x => ψ (-x)) A = -deriv ψ (-A) := by
      have h := (hψ_diff (-A)).hasDerivAt.comp A (hasDerivAt_neg A)
      have h2 : HasDerivAt (fun x => ψ (-x)) (deriv ψ (-A) * (-1)) A := h
      simpa [mul_neg_one] using h2.deriv
    dsimp [P]
    rw [hd, w_neg]
    ring
  have hE_eq : ∀ A : ℝ, ∫ t in (-A)..A, w t * (deriv ψ t) ^ 2 =
      P A - P (-A) + lam * ∫ t in (-A)..A, w t * (ψ t) ^ 2 := by
    intro A
    have hsub := P_sub_eq hψ hode (-A) A
    dsimp [P]
    linarith
  have hI_lim : Tendsto (fun A : ℝ => ∫ t in (-A)..A, w t * (ψ t) ^ 2) atTop (𝓝 1) := by
    rw [← hnorm_vol]
    exact intervalIntegral_tendsto_integral hint_vol tendsto_neg_atTop_atBot tendsto_id
  have hE_lim : Tendsto (fun A : ℝ => ∫ t in (-A)..A, w t * (deriv ψ t) ^ 2) atTop (𝓝 lam) := by
    have h := (hP_pos.sub hP_neg).add (hI_lim.const_mul lam)
    simp only [sub_self, zero_add, mul_one] at h
    exact h.congr (fun A => (hE_eq A).symm)
  have hlam_nn : 0 ≤ lam := by
    refine ge_of_tendsto hE_lim ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with A hA
    exact intervalIntegral.integral_nonneg (by linarith)
      (fun t _ => mul_nonneg (w_nonneg t) (sq_nonneg _))
  have hbound : ∀ a b, a ≤ b → ∫ t in a..b, w t * (deriv ψ t) ^ 2 ≤ lam := by
    intro a b hab
    refine ge_of_tendsto hE_lim ?_
    filter_upwards [eventually_ge_atTop (max |a| |b|)] with A hA
    have haA : -A ≤ a := by
      have h1 : |a| ≤ A := le_trans (le_max_left _ _) hA
      linarith [neg_abs_le a]
    have hbA : b ≤ A := by
      have h1 : |b| ≤ A := le_trans (le_max_right _ _) hA
      linarith [le_abs_self b]
    have hc : Continuous (fun t => w t * (deriv ψ t) ^ 2) := continuous_w.mul (hψ'_cont.pow 2)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-A) a) (hc.intervalIntegrable (μ := volume) a b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-A) b) (hc.intervalIntegrable (μ := volume) b A)
    have hnn1 : 0 ≤ ∫ t in (-A)..a, w t * (deriv ψ t) ^ 2 :=
      intervalIntegral.integral_nonneg haA (fun t _ => mul_nonneg (w_nonneg t) (sq_nonneg _))
    have hnn2 : 0 ≤ ∫ t in b..A, w t * (deriv ψ t) ^ 2 :=
      intervalIntegral.integral_nonneg hbA (fun t _ => mul_nonneg (w_nonneg t) (sq_nonneg _))
    linarith
  exact ⟨hlam_nn, hbound⟩

/-- Case `lam = 0`: `ψ` is constant with `|ψ x| ≤ 1`. -/
private lemma bound_lam_zero {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ)
    (hode : ∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -(0 : ℝ) * ψ x)
    (hint : Integrable (fun x => (ψ x) ^ 2) (speedMeasure 1))
    (hnorm : (∫ x, (ψ x) ^ 2 ∂speedMeasure 1) = 1) :
    ∀ x, |ψ x| ≤ 1 := by
  have ⟨_, hψ_diff, hψ'_cont, _⟩ := contDiff_two_props hψ
  have henergy := (energy_bounds hψ hode hint hnorm).2
  have hderiv_zero : ∀ t, deriv ψ t = 0 := by
    intro t
    by_contra hne
    have hpos : 0 < w t * (deriv ψ t) ^ 2 := mul_pos (w_pos t) (sq_pos_of_ne_zero hne)
    have hc : Continuous (fun s => w s * (deriv ψ s) ^ 2) := continuous_w.mul (hψ'_cont.pow 2)
    have hnhds : ∀ᶠ s in 𝓝 t, (w t * (deriv ψ t) ^ 2) / 2 < w s * (deriv ψ s) ^ 2 :=
      hc.continuousAt.eventually (lt_mem_nhds (by linarith))
    rcases Metric.eventually_nhds_iff.mp hnhds with ⟨ε, hε, hball⟩
    have hle0 := henergy (t - ε / 2) (t + ε / 2) (by linarith)
    have hge : ε * ((w t * (deriv ψ t) ^ 2) / 2) ≤
        ∫ s in (t - ε / 2)..(t + ε / 2), w s * (deriv ψ s) ^ 2 := by
      have hconst : ∫ _s in (t - ε / 2)..(t + ε / 2), ((w t * (deriv ψ t) ^ 2) / 2) =
          ε * ((w t * (deriv ψ t) ^ 2) / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hc.intervalIntegrable _ _) ?_
      intro s hs
      have hdist : dist s t < ε := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hs.1, hs.2]
      exact (hball hdist).le
    have hprod_pos : 0 < ε * ((w t * (deriv ψ t) ^ 2) / 2) := by positivity
    linarith
  have hconst : ∀ x, ψ x = ψ 0 := by
    intro x
    have hftc : ∫ t in (0 : ℝ)..x, deriv ψ t = ψ x - ψ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hψ_diff t).hasDerivAt)
        (hψ'_cont.intervalIntegrable 0 x)
    have hzero : ∫ t in (0 : ℝ)..x, deriv ψ t = 0 := by simp [hderiv_zero]
    linarith
  have hint_vol : Integrable (fun x => w x * (ψ x) ^ 2) volume :=
    (integrable_speedMeasure_iff _).mp hint
  have hnorm_vol : (∫ x, w x * (ψ x) ^ 2 ∂volume) = 1 := by
    rwa [integral_speedMeasure_eq] at hnorm
  have hsub_le : ∫ x in Ioc (-1 : ℝ) 1, w x * (ψ 0) ^ 2 ∂volume ≤ 1 := by
    rw [← hnorm_vol]
    have heq : (fun x => w x * (ψ 0) ^ 2) = (fun x => w x * (ψ x) ^ 2) := by
      funext x; rw [hconst x]
    rw [heq]
    exact setIntegral_le_integral hint_vol
      (Eventually.of_forall fun x => mul_nonneg (w_nonneg x) (sq_nonneg _))
  have hge_half : (ψ 0) ^ 2 ≤ ∫ x in Ioc (-1 : ℝ) 1, w x * (ψ 0) ^ 2 ∂volume := by
    have hint_const : IntegrableOn (fun x => w x * (ψ 0) ^ 2) (Ioc (-1 : ℝ) 1) volume := by
      have heq : (fun x => w x * (ψ 0) ^ 2) = (fun x => w x * (ψ x) ^ 2) := by
        funext x; rw [hconst x]
      rw [heq]
      exact hint_vol.integrableOn
    calc (ψ 0) ^ 2 = ∫ _x in Ioc (-1 : ℝ) 1, ((1 / 2 : ℝ) * (ψ 0) ^ 2) ∂volume := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
          ring
      _ ≤ ∫ x in Ioc (-1 : ℝ) 1, w x * (ψ 0) ^ 2 ∂volume := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) hint_const measurableSet_Ioc ?_
          intro x hx
          have hxabs : x ^ 4 ≤ 1 := by
            have h1 : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le, hx.2⟩
            have h2 : x ^ 2 ≤ 1 := by
              have hsq : |x| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg x) h1 2
              rw [sq_abs] at hsq; linarith
            nlinarith [sq_nonneg x]
          have hw_ge : (1 / 2 : ℝ) ≤ w x := by
            unfold w
            have h1 : (-1 / 4 : ℝ) ≤ -x ^ 4 / 4 := by linarith
            have h2 : Real.exp (-1 / 4) ≤ Real.exp (-x ^ 4 / 4) := Real.exp_le_exp.mpr h1
            have h3 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 4) := by
              have := Real.add_one_le_exp (-1 / 4 : ℝ)
              linarith
            linarith
          exact mul_le_mul_of_nonneg_right hw_ge (sq_nonneg _)
  intro x
  rw [hconst x]
  have hsq_le : (ψ 0) ^ 2 ≤ 1 := le_trans hge_half hsub_le
  rw [← sq_abs] at hsq_le
  nlinarith [abs_nonneg (ψ 0)]

/-- 1D Sobolev bound on `[-R, R]` for `R ≥ 1` and `lam > 0`. -/
private lemma sobolev_bound_box {lam R : ℝ} {ψ : ℝ → ℝ}
    (hlam : 0 < lam) (hR : 1 ≤ R)
    (hψ : ContDiff ℝ 2 ψ)
    (hint : Integrable (fun x => (ψ x) ^ 2) (speedMeasure 1))
    (hnorm : (∫ x, (ψ x) ^ 2 ∂speedMeasure 1) = 1)
    (henergy : ∀ a b, a ≤ b → ∫ t in a..b, w t * (deriv ψ t) ^ 2 ≤ lam) :
    ∀ x, |x| ≤ R → |ψ x| ≤ (1 + Real.sqrt lam) * Real.exp (R ^ 4 / 8) := by
  have ⟨hψ_cont, hψ_diff, hψ'_cont, _⟩ := contDiff_two_props hψ
  have hint_vol : Integrable (fun x => w x * (ψ x) ^ 2) volume :=
    (integrable_speedMeasure_iff _).mp hint
  have hnorm_vol : (∫ x, w x * (ψ x) ^ 2 ∂volume) = 1 := by
    rwa [integral_speedMeasure_eq] at hnorm
  set M := Real.exp (R ^ 4 / 8)
  have hM_pos : 0 < M := Real.exp_pos _
  have hM_sq : M ^ 2 = Real.exp (R ^ 4 / 4) := by
    dsimp [M]; rw [sq, ← Real.exp_add]; congr 1; ring
  have hc_wψ2 : Continuous (fun t => w t * (ψ t) ^ 2) := continuous_w.mul (hψ_cont.pow 2)
  have hc_wψ'2 : Continuous (fun t => w t * (deriv ψ t) ^ 2) := continuous_w.mul (hψ'_cont.pow 2)
  intro x hx
  have hx_bounds := abs_le.mp hx
  have hex_a : ∃ a : ℝ, -R ≤ a ∧ a + 1 ≤ R ∧ a ≤ x ∧ x ≤ a + 1 := by
    by_cases hx0 : x ≤ 0
    · exact ⟨x, hx_bounds.1, by linarith, le_rfl, by linarith⟩
    · exact ⟨x - 1, by linarith, by linarith [hx_bounds.2], by linarith, by linarith⟩
  rcases hex_a with ⟨a, ha_lo, ha_hi, hax, hxa1⟩
  have hw_lower : ∀ t ∈ Icc a (a + 1), 1 ≤ M ^ 2 * w t := by
    intro t ht
    have ht_abs : |t| ≤ R := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht4 : t ^ 4 ≤ R ^ 4 := by
      have h1 : t ^ 2 ≤ R ^ 2 := by
        have hsq := pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
        rwa [sq_abs] at hsq
      nlinarith [sq_nonneg t, sq_nonneg R]
    rw [hM_sq]
    unfold w
    rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  have hL2_ψ : ∫ t in a..(a + 1), (ψ t) ^ 2 ≤ M ^ 2 := by
    have h1 : ∫ t in a..(a + 1), (ψ t) ^ 2 ≤ ∫ t in a..(a + 1), M ^ 2 * (w t * (ψ t) ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hψ_cont.pow 2).intervalIntegrable _ _)
        ((continuous_const.mul hc_wψ2).intervalIntegrable _ _) ?_
      intro t ht
      have h := hw_lower t ht
      calc (ψ t) ^ 2 = 1 * (ψ t) ^ 2 := (one_mul _).symm
        _ ≤ (M ^ 2 * w t) * (ψ t) ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
        _ = M ^ 2 * (w t * (ψ t) ^ 2) := by ring
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 : ∫ t in a..(a + 1), w t * (ψ t) ^ 2 ≤ 1 := by
      rw [intervalIntegral.integral_of_le (by linarith), ← hnorm_vol]
      exact setIntegral_le_integral hint_vol
        (Eventually.of_forall fun t => mul_nonneg (w_nonneg t) (sq_nonneg _))
    nlinarith [sq_nonneg M]
  have hL2_ψ' : ∫ t in a..(a + 1), (deriv ψ t) ^ 2 ≤ M ^ 2 * lam := by
    have h1 : ∫ t in a..(a + 1), (deriv ψ t) ^ 2 ≤
        ∫ t in a..(a + 1), M ^ 2 * (w t * (deriv ψ t) ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hψ'_cont.pow 2).intervalIntegrable _ _)
        ((continuous_const.mul hc_wψ'2).intervalIntegrable _ _) ?_
      intro t ht
      have h := hw_lower t ht
      calc (deriv ψ t) ^ 2 = 1 * (deriv ψ t) ^ 2 := (one_mul _).symm
        _ ≤ (M ^ 2 * w t) * (deriv ψ t) ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
        _ = M ^ 2 * (w t * (deriv ψ t) ^ 2) := by ring
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 := henergy a (a + 1) (by linarith)
    nlinarith [sq_nonneg M]
  have hL1_ψ : ∫ t in a..(a + 1), |ψ t| ≤ M := by
    have h1 : ∫ t in a..(a + 1), (2 * M * |ψ t|) ≤ ∫ t in a..(a + 1), ((ψ t) ^ 2 + M ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const.mul hψ_cont.abs).intervalIntegrable _ _)
        (((hψ_cont.pow 2).add continuous_const).intervalIntegrable _ _) ?_
      intro t _
      have hsq : 0 ≤ (|ψ t| - M) ^ 2 := sq_nonneg _
      have habs : |ψ t| ^ 2 = (ψ t) ^ 2 := sq_abs _
      nlinarith
    have hint_ψ2 : IntervalIntegrable (fun t => (ψ t) ^ 2) volume a (a + 1) :=
      (hψ_cont.pow 2).intervalIntegrable a (a + 1)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hint_ψ2 intervalIntegrable_const] at h1
    have hconst : ∫ _t in a..(a + 1), M ^ 2 = M ^ 2 := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst] at h1
    nlinarith
  have hL1_ψ' : ∫ t in a..(a + 1), |deriv ψ t| ≤ M * Real.sqrt lam := by
    set S := M * Real.sqrt lam
    have hS_pos : 0 < S := mul_pos hM_pos (Real.sqrt_pos.mpr hlam)
    have hS_sq : S ^ 2 = M ^ 2 * lam := by
      dsimp [S]; rw [mul_pow, Real.sq_sqrt hlam.le]
    have h1 : ∫ t in a..(a + 1), (2 * S * |deriv ψ t|) ≤
        ∫ t in a..(a + 1), ((deriv ψ t) ^ 2 + S ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const.mul hψ'_cont.abs).intervalIntegrable _ _)
        (((hψ'_cont.pow 2).add continuous_const).intervalIntegrable _ _) ?_
      intro t _
      have hsq : 0 ≤ (|deriv ψ t| - S) ^ 2 := sq_nonneg _
      have habs : |deriv ψ t| ^ 2 = (deriv ψ t) ^ 2 := sq_abs _
      nlinarith
    have hint_ψ'2 : IntervalIntegrable (fun t => (deriv ψ t) ^ 2) volume a (a + 1) :=
      (hψ'_cont.pow 2).intervalIntegrable a (a + 1)
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hint_ψ'2 intervalIntegrable_const] at h1
    have hconst : ∫ _t in a..(a + 1), S ^ 2 = S ^ 2 := by
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [hconst, hS_sq] at h1
    nlinarith
  have hpt : ∀ t ∈ Icc a (a + 1), |ψ x| ≤ |ψ t| + ∫ s in a..(a + 1), |deriv ψ s| := by
    intro t ht
    have hftc : ∫ s in t..x, deriv ψ s = ψ x - ψ t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (hψ_diff s).hasDerivAt)
        (hψ'_cont.intervalIntegrable t x)
    have habs_diff : |ψ x - ψ t| ≤ ∫ s in a..(a + 1), |deriv ψ s| := by
      rw [← hftc]
      by_cases htx : t ≤ x
      · have h1 : |∫ s in t..x, deriv ψ s| ≤ ∫ s in t..x, |deriv ψ s| := by
          simpa [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := deriv ψ) htx
        have hc : Continuous (fun s => |deriv ψ s|) := hψ'_cont.abs
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (μ := volume) a t) (hc.intervalIntegrable (μ := volume) t x)
        have h3 := intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (μ := volume) a x) (hc.intervalIntegrable (μ := volume) x (a + 1))
        have hnn1 : 0 ≤ ∫ s in a..t, |deriv ψ s| :=
          intervalIntegral.integral_nonneg ht.1 (fun _ _ => abs_nonneg _)
        have hnn2 : 0 ≤ ∫ s in x..(a + 1), |deriv ψ s| :=
          intervalIntegral.integral_nonneg hxa1 (fun _ _ => abs_nonneg _)
        linarith
      · push Not at htx
        rw [intervalIntegral.integral_symm, abs_neg]
        have h1 : |∫ s in x..t, deriv ψ s| ≤ ∫ s in x..t, |deriv ψ s| := by
          simpa [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := deriv ψ) htx.le
        have hc : Continuous (fun s => |deriv ψ s|) := hψ'_cont.abs
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (μ := volume) a x) (hc.intervalIntegrable (μ := volume) x t)
        have h3 := intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (μ := volume) a t) (hc.intervalIntegrable (μ := volume) t (a + 1))
        have hnn1 : 0 ≤ ∫ s in a..x, |deriv ψ s| :=
          intervalIntegral.integral_nonneg hax (fun _ _ => abs_nonneg _)
        have hnn2 : 0 ≤ ∫ s in t..(a + 1), |deriv ψ s| :=
          intervalIntegral.integral_nonneg ht.2 (fun _ _ => abs_nonneg _)
        linarith
    have htri : |ψ x| ≤ |ψ t| + |ψ x - ψ t| := by
      have := abs_add_le (ψ t) (ψ x - ψ t)
      simpa using this
    linarith
  have hint_pt : ∫ _t in a..(a + 1), |ψ x| ≤
      ∫ t in a..(a + 1), (|ψ t| + ∫ s in a..(a + 1), |deriv ψ s|) :=
    intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      ((hψ_cont.abs.intervalIntegrable _ _).add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add
    (hψ_cont.abs.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const] at hint_pt
  simp only [add_sub_cancel_left, smul_eq_mul, one_mul] at hint_pt
  linarith

/-- Maximum principle on `[R, ∞)` using the supersolution barrier `g(x) = exp(-lam / x^2)`. -/
private lemma barrier_upper_bound {lam : ℝ} {ψ : ℝ → ℝ}
    (hlam : 0 < lam)
    (hψ : ContDiff ℝ 2 ψ)
    (hode : ∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -lam * ψ x)
    (hint : Integrable (fun x => (ψ x) ^ 2) (speedMeasure 1)) :
    let R := (4 * lam + 1) ^ ((1 : ℝ) / 6)
    ∀ x, R ≤ x → ψ x * Real.exp (lam / x ^ 2) ≤ max (ψ R * Real.exp (lam / R ^ 2)) 0 := by
  intro R
  have ⟨hψ_cont, hψ_diff, hψ'_cont, hψ'_diff⟩ := contDiff_two_props hψ
  have h4lam_ge1 : (1 : ℝ) ≤ 4 * lam + 1 := by linarith
  have hR_ge1 : 1 ≤ R := Real.one_le_rpow h4lam_ge1 (by norm_num)
  have hR_pos : 0 < R := by linarith
  have hR6 : R ^ 6 = 4 * lam + 1 := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hint_vol : Integrable (fun x => w x * (ψ x) ^ 2) volume :=
    (integrable_speedMeasure_iff _).mp hint
  set g : ℝ → ℝ := fun x => Real.exp (-lam / x ^ 2)
  set h : ℝ → ℝ := fun x => ψ x * Real.exp (lam / x ^ 2)
  set h' : ℝ → ℝ := fun x => (deriv ψ x - 2 * lam / x ^ 3 * ψ x) * Real.exp (lam / x ^ 2)
  set W : ℝ → ℝ := fun x => (g x) ^ 2 * w x
  set q : ℝ → ℝ := fun x => lam + 6 * lam / x ^ 4 - 4 * lam ^ 2 / x ^ 6
  have hg_pos : ∀ x, 0 < g x := fun _ => Real.exp_pos _
  have hW_pos : ∀ x, 0 < W x := fun x => mul_pos (sq_pos_of_pos (hg_pos x)) (w_pos x)
  have hq_pos : ∀ x, R ≤ x → 0 < q x := by
    intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le hR_pos hx
    have hx6 : 4 * lam + 1 ≤ x ^ 6 := by
      rw [← hR6]; exact pow_le_pow_left₀ hR_pos.le hx 6
    have h4l2 : 4 * lam ^ 2 / x ^ 6 < lam := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    have h6l : 0 < 6 * lam / x ^ 4 := by positivity
    dsimp [q]
    linarith
  have hg_deriv : ∀ x, x ≠ 0 → HasDerivAt g (2 * lam / x ^ 3 * g x) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => -lam / t ^ 2) (2 * lam / x ^ 3) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hd := (hasDerivAt_const x (-lam)).div hp (pow_ne_zero 2 hx)
      have heq : (0 * x ^ 2 - (-lam) * (2 * x)) / (x ^ 2) ^ 2 = 2 * lam / x ^ 3 := by
        field_simp; ring
      rwa [heq] at hd
    have he := h1.exp
    have heq : Real.exp (-lam / x ^ 2) * (2 * lam / x ^ 3) = 2 * lam / x ^ 3 * g x := by
      dsimp [g]; ring
    rwa [heq] at he
  have hh_deriv : ∀ x, x ≠ 0 → HasDerivAt h (h' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => lam / t ^ 2) (-2 * lam / x ^ 3) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hd := (hasDerivAt_const x lam).div hp (pow_ne_zero 2 hx)
      have heq : (0 * x ^ 2 - lam * (2 * x)) / (x ^ 2) ^ 2 = -2 * lam / x ^ 3 := by
        field_simp; ring
      rwa [heq] at hd
    have hm := (hψ_diff x).hasDerivAt.mul h1.exp
    have heq : deriv ψ x * Real.exp (lam / x ^ 2) +
        ψ x * (Real.exp (lam / x ^ 2) * (-2 * lam / x ^ 3)) = h' x := by
      dsimp [h']; ring
    rwa [heq] at hm
  have hWh'_eq : ∀ x, W x * h' x = w x * (g x * deriv ψ x - (2 * lam / x ^ 3 * g x) * ψ x) := by
    intro x
    dsimp [W, h', g]
    have he : Real.exp (-lam / x ^ 2) * Real.exp (lam / x ^ 2) = 1 := by
      rw [← Real.exp_add]; have : -lam / x ^ 2 + lam / x ^ 2 = 0 := by ring
      rw [this, Real.exp_zero]
    calc Real.exp (-lam / x ^ 2) ^ 2 * w x *
          ((deriv ψ x - 2 * lam / x ^ 3 * ψ x) * Real.exp (lam / x ^ 2))
        = w x * (Real.exp (-lam / x ^ 2) * deriv ψ x -
            2 * lam / x ^ 3 * Real.exp (-lam / x ^ 2) * ψ x) *
          (Real.exp (-lam / x ^ 2) * Real.exp (lam / x ^ 2)) := by ring
      _ = w x * (Real.exp (-lam / x ^ 2) * deriv ψ x -
            2 * lam / x ^ 3 * Real.exp (-lam / x ^ 2) * ψ x) := by rw [he, mul_one]
  have hWh'_deriv : ∀ x, x ≠ 0 → HasDerivAt (fun t => W t * h' t) (W x * q x * h x) x := by
    intro x hx
    have hfun : (fun t => W t * h' t) =
        fun t => g t * (w t * deriv ψ t) - (2 * lam / t ^ 3 * g t * w t) * ψ t := by
      funext t; rw [hWh'_eq t]; ring
    rw [hfun]
    have hwψ' : HasDerivAt (fun t => w t * deriv ψ t) (-lam * w x * ψ x) x := by
      have hd := (hasDerivAt_w x).mul (hψ'_diff x).hasDerivAt
      have heq : (-x ^ 3 * w x) * deriv ψ x + w x * deriv (deriv ψ) x = -lam * w x * ψ x := by
        have h1 := hode x
        calc (-x ^ 3 * w x) * deriv ψ x + w x * deriv (deriv ψ) x
            = w x * (deriv (deriv ψ) x - x ^ 3 * deriv ψ x) := by ring
          _ = w x * (-lam * ψ x) := by rw [h1]
          _ = -lam * w x * ψ x := by ring
      rwa [heq] at hd
    have hterm1 := (hg_deriv x hx).mul hwψ'
    have h2lx : HasDerivAt (fun t : ℝ => 2 * lam / t ^ 3) (-6 * lam / x ^ 4) x := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      have hd := (hasDerivAt_const x (2 * lam)).div hp (pow_ne_zero 3 hx)
      have heq : (0 * x ^ 3 - 2 * lam * (3 * x ^ 2)) / (x ^ 3) ^ 2 = -6 * lam / x ^ 4 := by
        field_simp; ring
      rwa [heq] at hd
    have hcoef := (h2lx.mul (hg_deriv x hx)).mul (hasDerivAt_w x)
    have hterm2 := hcoef.mul (hψ_diff x).hasDerivAt
    have hsub := hterm1.sub hterm2
    have hg_h : g x * h x = ψ x := by
      dsimp [g, h]
      rw [mul_left_comm, ← Real.exp_add]
      have : -lam / x ^ 2 + lam / x ^ 2 = 0 := by ring
      rw [this, Real.exp_zero, mul_one]
    have hW_h : W x * h x = g x * w x * ψ x := by
      dsimp [W]
      calc g x ^ 2 * w x * h x = g x * w x * (g x * h x) := by ring
        _ = g x * w x * ψ x := by rw [hg_h]
    have hsub' : HasDerivAt (fun t => g t * (w t * deriv ψ t) - 2 * lam / t ^ 3 * g t * w t * ψ t)
        (2 * lam / x ^ 3 * g x * (w x * deriv ψ x) + g x * (-lam * w x * ψ x) -
          ((((-6 * lam / x ^ 4) * g x + 2 * lam / x ^ 3 * (2 * lam / x ^ 3 * g x)) * w x +
            2 * lam / x ^ 3 * g x * (-x ^ 3 * w x)) * ψ x +
          2 * lam / x ^ 3 * g x * w x * deriv ψ x)) x := hsub
    have hval : 2 * lam / x ^ 3 * g x * (w x * deriv ψ x) + g x * (-lam * w x * ψ x) -
        ((((-6 * lam / x ^ 4) * g x + 2 * lam / x ^ 3 * (2 * lam / x ^ 3 * g x)) * w x +
          2 * lam / x ^ 3 * g x * (-x ^ 3 * w x)) * ψ x +
        2 * lam / x ^ 3 * g x * w x * deriv ψ x) = W x * q x * h x := by
      calc _ = q x * (g x * w x * ψ x) := by dsimp [q]; field_simp; ring
        _ = q x * (W x * h x) := by rw [hW_h]
        _ = W x * q x * h x := by ring
    rwa [hval] at hsub'
  have hh_contOn : ContinuousOn h (Ici R) := by
    refine hψ_cont.continuousOn.mul ?_
    refine Real.continuous_exp.comp_continuousOn ?_
    exact continuousOn_const.div (continuousOn_pow 2)
      (fun t ht => pow_ne_zero 2 (by linarith [Set.mem_Ici.mp ht]))
  have hh'_contOn : ContinuousOn h' (Ici R) := by
    have h1 : ContinuousOn (fun t : ℝ => deriv ψ t - 2 * lam / t ^ 3 * ψ t) (Ici R) := by
      refine hψ'_cont.continuousOn.sub ?_
      refine (continuousOn_const.div (continuousOn_pow 3)
        (fun t ht => pow_ne_zero 3 (by linarith [Set.mem_Ici.mp ht]))).mul hψ_cont.continuousOn
    refine h1.mul (Real.continuous_exp.comp_continuousOn ?_)
    exact continuousOn_const.div (continuousOn_pow 2)
      (fun t ht => pow_ne_zero 2 (by linarith [Set.mem_Ici.mp ht]))
  have hW_contOn : ContinuousOn W (Ici R) := by
    have hg_cont : ContinuousOn g (Ici R) :=
      Real.continuous_exp.comp_continuousOn
        (continuousOn_const.div (continuousOn_pow 2)
          (fun t ht => pow_ne_zero 2 (by linarith [Set.mem_Ici.mp ht])))
    exact (hg_cont.pow 2).mul continuous_w.continuousOn
  -- Main contradiction argument
  intro x₁ hx₁
  by_contra hgt
  push Not at hgt
  set M₀ := max (h R) 0
  have hM₀_nn : 0 ≤ M₀ := le_max_right _ _
  have hx₁_gt_R : R < x₁ := by
    rcases eq_or_lt_of_le hx₁ with rfl | hlt
    · have : h R ≤ M₀ := le_max_left _ _
      linarith
    · exact hlt
  set S := {t ∈ Icc R x₁ | h t ≤ M₀}
  have hS_ne : S.Nonempty := ⟨R, ⟨le_rfl, hx₁⟩, le_max_left _ _⟩
  have hS_bdd : BddAbove S := ⟨x₁, fun t ht => ht.1.2⟩
  have hS_closed : IsClosed S := by
    have hsub : Icc R x₁ ⊆ Ici R := fun t ht => ht.1
    exact (hh_contOn.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set a := sSup S
  have ha_mem : a ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ha_lt : a < x₁ := by
    rcases eq_or_lt_of_le ha_mem.1.2 with heq | hlt
    · rw [heq] at ha_mem; linarith [ha_mem.2]
    · exact hlt
  have hsub_ax : Icc a x₁ ⊆ Ici R := fun t ht => le_trans ha_mem.1.1 ht.1
  have hmvt := exists_hasDerivAt_eq_slope h h' ha_lt (hh_contOn.mono hsub_ax)
    (fun t ht => hh_deriv t (by linarith [ha_mem.1.1, ht.1]))
  rcases hmvt with ⟨b, ⟨hab, hbx₁⟩, hb_slope⟩
  have hb_ge_R : R ≤ b := le_trans ha_mem.1.1 hab.le
  have hb_pos_h : 0 < h b := by
    by_contra hle
    push Not at hle
    have hb_in_S : b ∈ S := ⟨⟨hb_ge_R, hbx₁.le⟩, le_trans hle hM₀_nn⟩
    have hle_a : b ≤ a := le_csSup hS_bdd hb_in_S
    linarith
  have hb_pos_h' : 0 < h' b := by
    rw [hb_slope]
    exact div_pos (by linarith [ha_mem.2]) (by linarith)
  have hh'_pos_all : ∀ t, b ≤ t → 0 < h' t := by
    by_contra hnot
    push Not at hnot
    set T := {t ∈ Ici b | h' t ≤ 0}
    have hT_ne : T.Nonempty := hnot
    have hT_bdd : BddBelow T := ⟨b, fun t ht => ht.1⟩
    have hT_closed : IsClosed T :=
      (hh'_contOn.mono (fun t ht => le_trans hb_ge_R ht)).preimage_isClosed_of_isClosed
        isClosed_Ici isClosed_Iic
    set tstar := sInf T
    have htstar_mem : tstar ∈ T := hT_closed.csInf_mem hT_ne hT_bdd
    have hb_lt_ts : b < tstar := by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp htstar_mem.1) with heq | hlt
      · rw [← heq] at htstar_mem; linarith [htstar_mem.2]
      · exact hlt
    have hh_mono_ts : MonotoneOn h (Icc b tstar) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b tstar)
        (hh_contOn.mono (fun t ht => le_trans hb_ge_R ht.1))
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hh_deriv t (by linarith [ht.1])).hasDerivWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      by_contra hneg
      push Not at hneg
      have ht_in_T : t ∈ T := ⟨ht.1.le, hneg.le⟩
      have := csInf_le hT_bdd ht_in_T
      linarith [ht.2]
    have hWh'_cont : ContinuousOn (fun t => W t * h' t) (Icc b tstar) :=
      (hW_contOn.mono (fun t ht => le_trans hb_ge_R ht.1)).mul
        (hh'_contOn.mono (fun t ht => le_trans hb_ge_R ht.1))
    have hWh'_mono : MonotoneOn (fun t => W t * h' t) (Icc b tstar) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc b tstar) hWh'_cont
        (fun t ht => by
          rw [interior_Icc] at ht
          exact (hWh'_deriv t (by linarith [ht.1])).hasDerivWithinAt) ?_
      intro t ht
      rw [interior_Icc] at ht
      have hht : 0 < h t :=
        lt_of_lt_of_le hb_pos_h (hh_mono_ts ⟨le_rfl, hb_lt_ts.le⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le)
      have hqt : 0 < q t := hq_pos t (le_trans hb_ge_R ht.1.le)
      have hWt : 0 < W t := hW_pos t
      positivity
    have hge_ts : W b * h' b ≤ W tstar * h' tstar :=
      hWh'_mono ⟨le_rfl, hb_lt_ts.le⟩ ⟨hb_lt_ts.le, le_rfl⟩ hb_lt_ts.le
    have hpos_b : 0 < W b * h' b := mul_pos (hW_pos b) hb_pos_h'
    have hnonpos_ts : W tstar * h' tstar ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hW_pos tstar).le htstar_mem.2
    linarith
  have hh_mono_all : MonotoneOn h (Ici b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici b)
      (hh_contOn.mono (fun t ht => le_trans hb_ge_R ht))
      (fun t ht => by
        rw [interior_Ici] at ht
        exact (hh_deriv t (by linarith [Set.mem_Ioi.mp ht])).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    exact (hh'_pos_all t (Set.mem_Ioi.mp ht).le).le
  have hWh'_cont_all : ContinuousOn (fun t => W t * h' t) (Ici b) :=
    (hW_contOn.mono (fun t ht => le_trans hb_ge_R ht)).mul
      (hh'_contOn.mono (fun t ht => le_trans hb_ge_R ht))
  have hWh'_mono_all : MonotoneOn (fun t => W t * h' t) (Ici b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici b) hWh'_cont_all
      (fun t ht => by
        rw [interior_Ici] at ht
        exact (hWh'_deriv t (by linarith [Set.mem_Ioi.mp ht])).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    have htb : b ≤ t := (Set.mem_Ioi.mp ht).le
    have hht : 0 < h t := lt_of_lt_of_le hb_pos_h (hh_mono_all (Set.mem_Ici.mpr le_rfl) htb htb)
    have hqt : 0 < q t := hq_pos t (le_trans hb_ge_R htb)
    have hWt : 0 < W t := hW_pos t
    positivity
  set c₀ := W b * h' b
  have hc₀ : 0 < c₀ := mul_pos (hW_pos b) hb_pos_h'
  have hh'_ge_exp : ∀ t, b ≤ t → c₀ * Real.exp (t ^ 4 / 4) ≤ h' t := by
    intro t ht
    have hWh_ge : c₀ ≤ W t * h' t := hWh'_mono_all (Set.mem_Ici.mpr le_rfl) ht ht
    have hg_le1 : g t ≤ 1 := by
      dsimp [g]
      rw [Real.exp_le_one_iff, neg_div]
      have : 0 ≤ lam / t ^ 2 := by positivity
      linarith
    have hW_le_w : W t ≤ w t := by
      dsimp [W]
      have hsq : g t ^ 2 ≤ 1 := by nlinarith [hg_pos t]
      nlinarith [w_pos t]
    have hwh' : c₀ ≤ w t * h' t := by
      have : W t * h' t ≤ w t * h' t := mul_le_mul_of_nonneg_right hW_le_w (hh'_pos_all t ht).le
      linarith
    have hmul := mul_le_mul_of_nonneg_right hwh' (Real.exp_pos (t ^ 4 / 4)).le
    have hcancel : w t * h' t * Real.exp (t ^ 4 / 4) = h' t := by
      unfold w
      have he : Real.exp (-t ^ 4 / 4) * Real.exp (t ^ 4 / 4) = 1 := by
        rw [← Real.exp_add]; have : -t ^ 4 / 4 + t ^ 4 / 4 = 0 := by ring
        rw [this, Real.exp_zero]
      calc Real.exp (-t ^ 4 / 4) * h' t * Real.exp (t ^ 4 / 4)
          = h' t * (Real.exp (-t ^ 4 / 4) * Real.exp (t ^ 4 / 4)) := by ring
        _ = h' t := by rw [he, mul_one]
    linarith
  have hint_h : IntegrableOn (fun t => w t * (h t) ^ 2) (Ici b) volume := by
    have hdom : IntegrableOn (fun t => (1 / (g R) ^ 2) * (w t * (ψ t) ^ 2)) (Ici b) volume :=
      (hint_vol.const_mul (1 / (g R) ^ 2)).integrableOn
    refine hdom.mono' ?_ ?_
    · exact (continuous_w.continuousOn.mul
        ((hh_contOn.mono (fun t ht => le_trans hb_ge_R ht)).pow 2)).aestronglyMeasurable
        measurableSet_Ici
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (w_nonneg t) (sq_nonneg _))]
      have ht_ge_R : R ≤ t := le_trans hb_ge_R ht
      have hg_ge : g R ≤ g t := by
        dsimp [g]
        apply Real.exp_le_exp.mpr
        have hsq : R ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hR_pos.le ht_ge_R 2
        have hdiv : lam / t ^ 2 ≤ lam / R ^ 2 :=
          div_le_div_of_nonneg_left hlam.le (by positivity) hsq
        have h1 : -lam / R ^ 2 = -(lam / R ^ 2) := neg_div _ _
        have h2 : -lam / t ^ 2 = -(lam / t ^ 2) := neg_div _ _
        linarith
      have hgsq : (g R) ^ 2 ≤ (g t) ^ 2 := pow_le_pow_left₀ (hg_pos R).le hg_ge 2
      have hψ_eq : (ψ t) ^ 2 = (g t) ^ 2 * (h t) ^ 2 := by
        dsimp [g, h]
        have he : Real.exp (-lam / t ^ 2) * Real.exp (lam / t ^ 2) = 1 := by
          rw [← Real.exp_add]; have : -lam / t ^ 2 + lam / t ^ 2 = 0 := by ring
          rw [this, Real.exp_zero]
        calc (ψ t) ^ 2 = (ψ t * (Real.exp (-lam / t ^ 2) * Real.exp (lam / t ^ 2))) ^ 2 := by
              rw [he, mul_one]
          _ = Real.exp (-lam / t ^ 2) ^ 2 * (ψ t * Real.exp (lam / t ^ 2)) ^ 2 := by ring
      rw [hψ_eq]
      have h1 : (g R) ^ 2 * (w t * (h t) ^ 2) ≤ w t * ((g t) ^ 2 * (h t) ^ 2) := by
        have := mul_le_mul_of_nonneg_right hgsq (mul_nonneg (w_nonneg t) (sq_nonneg (h t)))
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / (g R) ^ 2 by positivity)
      have hne : g R ≠ 0 := (hg_pos R).ne'
      have hcancel : 1 / (g R) ^ 2 * ((g R) ^ 2 * (w t * (h t) ^ 2)) = w t * (h t) ^ 2 := by
        field_simp
      linarith
  exact not_integrableOn_of_deriv_ge_exp hc₀ (le_trans hR_ge1 hb_ge_R)
    (fun t ht => hh_deriv t (by linarith))
    (hh'_contOn.mono (fun t ht => le_trans hb_ge_R ht))
    hh'_ge_exp hint_h

/-- Full pointwise bound on `[R, ∞)` for `lam > 0`. -/
private lemma tail_bound_pos {lam : ℝ} {ψ : ℝ → ℝ}
    (hlam : 0 < lam)
    (hψ : ContDiff ℝ 2 ψ)
    (hode : ∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -lam * ψ x)
    (hint : Integrable (fun x => (ψ x) ^ 2) (speedMeasure 1))
    (hnorm : (∫ x, (ψ x) ^ 2 ∂speedMeasure 1) = 1)
    (henergy : ∀ a b, a ≤ b → ∫ t in a..b, w t * (deriv ψ t) ^ 2 ≤ lam) :
    let R := (4 * lam + 1) ^ ((1 : ℝ) / 6)
    ∀ x, R ≤ x → |ψ x| ≤ (1 + Real.sqrt lam) * Real.exp ((3 / 8) * (4 * lam + 1) ^ ((2 : ℝ) / 3)) := by
  intro R x hx
  have h4lam_ge1 : (1 : ℝ) ≤ 4 * lam + 1 := by linarith
  have hR_ge1 : 1 ≤ R := Real.one_le_rpow h4lam_ge1 (by norm_num)
  have hR_pos : 0 < R := by linarith
  have hR4 : R ^ 4 = (4 * lam + 1) ^ ((2 : ℝ) / 3) := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hR6 : R ^ 6 = 4 * lam + 1 := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have hpos := barrier_upper_bound hlam hψ hode hint x hx
  have hneg_ψ : ContDiff ℝ 2 (fun t => -ψ t) := hψ.neg
  have hneg_ode : ∀ t, deriv (deriv (fun s => -ψ s)) t - t ^ 3 * deriv (fun s => -ψ s) t =
      -lam * (-ψ t) := by
    intro t
    have hd1 : deriv (fun s => -ψ s) = fun s => -deriv ψ s := by
      funext s; exact deriv.neg
    rw [hd1]
    have hd2 : deriv (fun s => -deriv ψ s) t = -deriv (deriv ψ) t := deriv.neg
    rw [hd2]
    linarith [hode t]
  have hneg_int : Integrable (fun t => (-ψ t) ^ 2) (speedMeasure 1) := by
    simpa using hint
  have hneg := barrier_upper_bound hlam hneg_ψ hneg_ode hneg_int x hx
  have habs_h : |ψ x| * Real.exp (lam / x ^ 2) ≤ |ψ R| * Real.exp (lam / R ^ 2) := by
    have h1 : ψ x * Real.exp (lam / x ^ 2) ≤ |ψ R| * Real.exp (lam / R ^ 2) := by
      refine le_trans hpos (max_le ?_ (by positivity))
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    have h2 : -ψ x * Real.exp (lam / x ^ 2) ≤ |ψ R| * Real.exp (lam / R ^ 2) := by
      refine le_trans hneg (max_le ?_ (by positivity))
      exact mul_le_mul_of_nonneg_right (neg_le_abs _) (Real.exp_pos _).le
    have he_pos : 0 < Real.exp (lam / x ^ 2) := Real.exp_pos _
    have h3 : |ψ x| * Real.exp (lam / x ^ 2) = |ψ x * Real.exp (lam / x ^ 2)| := by
      rw [abs_mul, abs_of_pos he_pos]
    rw [h3]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hexp_ge1 : 1 ≤ Real.exp (lam / x ^ 2) := Real.one_le_exp (by positivity)
  have hψx_le : |ψ x| ≤ |ψ R| * Real.exp (lam / R ^ 2) := by
    calc |ψ x| = |ψ x| * 1 := (mul_one _).symm
      _ ≤ |ψ x| * Real.exp (lam / x ^ 2) := mul_le_mul_of_nonneg_left hexp_ge1 (abs_nonneg _)
      _ ≤ |ψ R| * Real.exp (lam / R ^ 2) := habs_h
  have hψR : |ψ R| ≤ (1 + Real.sqrt lam) * Real.exp (R ^ 4 / 8) :=
    sobolev_bound_box hlam hR_ge1 hψ hint hnorm henergy R (by rw [abs_of_pos hR_pos])
  have hlamR2 : lam / R ^ 2 ≤ R ^ 4 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 4 * lam ≤ R ^ 6 := by linarith
    nlinarith
  have hexp_R2 : Real.exp (lam / R ^ 2) ≤ Real.exp (R ^ 4 / 4) := Real.exp_le_exp.mpr hlamR2
  calc |ψ x| ≤ |ψ R| * Real.exp (lam / R ^ 2) := hψx_le
    _ ≤ ((1 + Real.sqrt lam) * Real.exp (R ^ 4 / 8)) * Real.exp (R ^ 4 / 4) :=
        mul_le_mul hψR hexp_R2 (Real.exp_pos _).le (by positivity)
    _ = (1 + Real.sqrt lam) * (Real.exp (R ^ 4 / 8) * Real.exp (R ^ 4 / 4)) := by ring
    _ = (1 + Real.sqrt lam) * Real.exp ((3 / 8) * R ^ 4) := by
        rw [← Real.exp_add]; congr 2; ring
    _ = (1 + Real.sqrt lam) * Real.exp ((3 / 8) * (4 * lam + 1) ^ ((2 : ℝ) / 3)) := by rw [hR4]

end

end OMA_mo_299043_R1_H3

theorem OMA.solution : OMA.R_mo_299043_R1.H3 := by
  intro lam ψ hψ hode hint hnorm
  have henergy := OMA_mo_299043_R1_H3.energy_bounds hψ hode hint hnorm
  refine ⟨henergy.1, ?_⟩
  rcases eq_or_lt_of_le henergy.1 with hlam0 | hlam_pos
  · subst hlam0
    intro x
    have h1 := OMA_mo_299043_R1_H3.bound_lam_zero hψ hode hint hnorm x
    have hexp : (1 : ℝ) ≤ Real.exp ((3 / 8) * (4 * (0 : ℝ) + 1) ^ ((2 : ℝ) / 3)) := by
      apply Real.one_le_exp
      positivity
    have hsqrt : Real.sqrt 0 = 0 := Real.sqrt_zero
    rw [hsqrt]
    nlinarith
  · set R := (4 * lam + 1) ^ ((1 : ℝ) / 6)
    have hR_ge1 : 1 ≤ R := Real.one_le_rpow (by linarith) (by norm_num)
    have hR4 : R ^ 4 = (4 * lam + 1) ^ ((2 : ℝ) / 3) := by
      dsimp [R]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    have hpref : 1 + Real.sqrt lam ≤ 3 + 2 * Real.sqrt lam := by
      linarith [Real.sqrt_nonneg lam]
    intro x
    by_cases hx_box : |x| ≤ R
    · have h1 := OMA_mo_299043_R1_H3.sobolev_bound_box hlam_pos hR_ge1 hψ hint hnorm henergy.2 x hx_box
      have hexp : Real.exp (R ^ 4 / 8) ≤ Real.exp ((3 / 8) * (4 * lam + 1) ^ ((2 : ℝ) / 3)) := by
        rw [← hR4]
        apply Real.exp_le_exp.mpr
        have : 0 ≤ R ^ 4 := by positivity
        linarith
      exact le_trans h1 (mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity))
    · push Not at hx_box
      rcases lt_or_ge 0 x with hx_pos | hx_nonpos
      · have hxR : R ≤ x := by rw [abs_of_pos hx_pos] at hx_box; exact hx_box.le
        have h1 := OMA_mo_299043_R1_H3.tail_bound_pos hlam_pos hψ hode hint hnorm henergy.2 x hxR
        exact le_trans h1 (mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le)
      · have hxR : R ≤ -x := by rw [abs_of_nonpos hx_nonpos] at hx_box; exact hx_box.le
        have hsym := OMA_mo_299043_R1_H3.neg_preserves_hyp hψ hode hint hnorm
        have henergy_sym := OMA_mo_299043_R1_H3.energy_bounds hsym.1 hsym.2.1 hsym.2.2.1 hsym.2.2.2
        have h1 := OMA_mo_299043_R1_H3.tail_bound_pos hlam_pos hsym.1 hsym.2.1 hsym.2.2.1
          hsym.2.2.2 henergy_sym.2 (-x) hxR
        have heq : ψ (-(-x)) = ψ x := by rw [neg_neg]
        rw [heq] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le)
