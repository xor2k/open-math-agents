import OMAReductions.R_mo_299043_R1
import Mathlib

-- Credit: @GusEllerm

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace

namespace OMA.P_mo_299043_R1_H2

open OMA.S_mo_299043

noncomputable section

private abbrev μ : Measure ℝ := speedMeasure 1
private abbrev H : Type := Lp ℝ 2 μ

/-! ### Section 1: Basic properties of `speedMeasure 1` -/

private lemma integrable_speedDensity :
    Integrable (fun x : ℝ => Real.exp (-(1 : ℝ) * x ^ 4 / 4)) volume := by
  have hdom : Integrable (fun x : ℝ => Real.exp 1 * Real.exp (-(1 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul (Real.exp 1)
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ (x ^ 2 / 2 - 1) ^ 2 := sq_nonneg _
  nlinarith

private lemma isFiniteMeasure_μ : IsFiniteMeasure μ := by
  refine ⟨?_⟩
  change (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-1 * x ^ 4 / 4)))) Set.univ < ⊤
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact integrable_speedDensity.hasFiniteIntegral.trans_le' (by
    refine lintegral_mono fun x => ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.exp_pos _).le])

private lemma μ_Ico_pos (n : ℕ) : 0 < μ (Ico (n : ℝ) (n + 1)) := by
  change 0 < (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-1 * x ^ 4 / 4))))
    (Ico (n : ℝ) (n + 1))
  rw [withDensity_apply _ measurableSet_Ico]
  have hne : (∫⁻ x in Ico (n : ℝ) (n + 1), ENNReal.ofReal (Real.exp (-1 * x ^ 4 / 4))) ≠ 0 := by
    intro hzero
    have hae := (lintegral_eq_zero_iff (by fun_prop)).mp hzero
    have hvol : volume (Ico (n : ℝ) (n + 1)) ≠ 0 := by
      rw [Real.volume_Ico]
      simp
    have hzero_ae : ∀ᵐ x ∂(volume.restrict (Ico (n : ℝ) (n + 1))), False := by
      filter_upwards [hae] with x hx
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-1 * x ^ 4 / 4)) :=
        ENNReal.ofReal_pos.mpr (Real.exp_pos _)
      exact hpos.ne' hx
    rw [ae_iff] at hzero_ae
    simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hzero_ae
    exact hvol hzero_ae
  exact pos_iff_ne_zero.mpr hne

/-! ### Section 2: General Hilbert space weak-subsequence extraction -/

private lemma exists_weak_subseq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (u : ℕ → E) (hu : ∀ n, ‖u n‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (v : E), StrictMono φ ∧ ‖v‖ ≤ 1 ∧
      ∀ w : E, Tendsto (fun n => ⟪u (φ n), w⟫) atTop (𝓝 ⟪v, w⟫) := by
  -- Build nested subsequences `ψ m : ℕ → ℕ` converging on `u 0, ..., u (m - 1)`
  have hstep : ∀ (m : ℕ) (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ c : ℝ,
        Tendsto (fun n => ⟪u (σ (τ n)), u m⟫) atTop (𝓝 c) := by
    intro m σ _hσ
    have hmem : ∀ n, ⟪u (σ n), u m⟫ ∈ Icc (-1 : ℝ) 1 := by
      intro n
      have hle : |⟪u (σ n), u m⟫| ≤ 1 := by
        calc |⟪u (σ n), u m⟫| ≤ ‖u (σ n)‖ * ‖u m‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * 1 := mul_le_mul (hu _) (hu _) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      exact abs_le.mp hle
    obtain ⟨c, _, τ, hτ, hlim⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨τ, hτ, c, hlim⟩
  -- Inductively define `ψ : ℕ → ℕ → ℕ`
  choose stepτ hstepτ_mono hstep_lim using hstep
  let ψ : ℕ → {f : ℕ → ℕ // StrictMono f} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev =>
      ⟨prev.1 ∘ stepτ m prev.1 prev.2, prev.2.comp (hstepτ_mono m prev.1 prev.2)⟩
  -- For `m ≤ k`, `ψ k` factors through `ψ m` via a strictly monotone map
  have hfactor : ∀ m d, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (ψ (m + d)).1 = (ψ m).1 ∘ ρ := by
    intro m d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      obtain ⟨ρ, hρ, hEq⟩ := ih
      refine ⟨ρ ∘ stepτ (m + d) (ψ (m + d)).1 (ψ (m + d)).2,
        hρ.comp (hstepτ_mono _ _ _), ?_⟩
      funext n
      exact congr_fun hEq (stepτ (m + d) (ψ (m + d)).1 (ψ (m + d)).2 n)
  let φ : ℕ → ℕ := fun n => (ψ n).1 n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    change (ψ n).1 n < (ψ n).1 (stepτ n (ψ n).1 (ψ n).2 (n + 1))
    apply (ψ n).2
    have hge : n + 1 ≤ stepτ n (ψ n).1 (ψ n).2 (n + 1) :=
      (hstepτ_mono n (ψ n).1 (ψ n).2).id_le (n + 1)
    omega
  -- `⟪u (φ n), u m⟫` converges for every `m`
  have hconv_u : ∀ m : ℕ, ∃ c : ℝ, Tendsto (fun n => ⟪u (φ n), u m⟫) atTop (𝓝 c) := by
    intro m
    obtain ⟨c, hc⟩ := hstep_lim m (ψ m).1 (ψ m).2
    refine ⟨c, ?_⟩
    rw [Metric.tendsto_atTop] at hc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨max (m + 1) N, fun n hn => ?_⟩
    have hmn : m + 1 ≤ n := le_of_max_le_left hn
    have hNn : N ≤ n := le_of_max_le_right hn
    obtain ⟨ρ, hρ, hEq⟩ := hfactor (m + 1) (n - (m + 1))
    have hsum : m + 1 + (n - (m + 1)) = n := by omega
    rw [hsum] at hEq
    have hφn : φ n = (ψ (m + 1)).1 (ρ n) := by
      change (ψ n).1 n = _
      rw [hEq]; rfl
    rw [hφn]
    have hρn : N ≤ ρ n := le_trans hNn (hρ.id_le n)
    exact hN (ρ n) hρn
  -- Extend convergence to `Submodule.span ℝ (Set.range u)`
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range u)
  have hconv_span : ∀ w ∈ S, ∃ c : ℝ, Tendsto (fun n => ⟪u (φ n), w⟫) atTop (𝓝 c) := by
    intro w hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨m, rfl⟩
      exact hconv_u m
    · exact ⟨0, by simp⟩
    · rintro x y _ _ ⟨cx, hcx⟩ ⟨cy, hcy⟩
      refine ⟨cx + cy, ?_⟩
      simpa [inner_add_right] using hcx.add hcy
    · rintro a x _ ⟨cx, hcx⟩
      refine ⟨a * cx, ?_⟩
      simpa [inner_smul_right] using hcx.const_mul a
  -- Extend to `K := S.topologicalClosure` via Cauchy criterion
  let K : Submodule ℝ E := S.topologicalClosure
  have hconv_K : ∀ w ∈ K, ∃ c : ℝ, Tendsto (fun n => ⟪u (φ n), w⟫) atTop (𝓝 c) := by
    intro w hw
    have hcauchy : CauchySeq (fun n => ⟪u (φ n), w⟫) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hmem : w ∈ closure (S : Set E) := hw
      rw [Metric.mem_closure_iff] at hmem
      obtain ⟨y, hyS, hwy⟩ := hmem (ε / 3) (by linarith)
      obtain ⟨cy, hcy⟩ := hconv_span y hyS
      have hcy_cauchy := hcy.cauchySeq
      rw [Metric.cauchySeq_iff] at hcy_cauchy
      obtain ⟨N, hN⟩ := hcy_cauchy (ε / 3) (by linarith)
      refine ⟨N, fun i hi j hj => ?_⟩
      have h1 : |⟪u (φ i), w - y⟫| < ε / 3 := by
        calc |⟪u (φ i), w - y⟫| ≤ ‖u (φ i)‖ * ‖w - y‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * ‖w - y‖ := mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)
          _ = dist w y := by rw [one_mul, dist_eq_norm]
          _ < ε / 3 := hwy
      have h2 : |⟪u (φ j), w - y⟫| < ε / 3 := by
        calc |⟪u (φ j), w - y⟫| ≤ ‖u (φ j)‖ * ‖w - y‖ := abs_real_inner_le_norm _ _
          _ ≤ 1 * ‖w - y‖ := mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)
          _ = dist w y := by rw [one_mul, dist_eq_norm]
          _ < ε / 3 := hwy
      have h3 : |⟪u (φ i), y⟫ - ⟪u (φ j), y⟫| < ε / 3 := by
        simpa [Real.dist_eq] using hN i hi j hj
      rw [Real.dist_eq]
      have hdecomp : ⟪u (φ i), w⟫ - ⟪u (φ j), w⟫ =
          ⟪u (φ i), w - y⟫ + (⟪u (φ i), y⟫ - ⟪u (φ j), y⟫) - ⟪u (φ j), w - y⟫ := by
        rw [inner_sub_right, inner_sub_right]; ring
      rw [hdecomp]
      calc |⟪u (φ i), w - y⟫ + (⟪u (φ i), y⟫ - ⟪u (φ j), y⟫) - ⟪u (φ j), w - y⟫|
          ≤ |⟪u (φ i), w - y⟫ + (⟪u (φ i), y⟫ - ⟪u (φ j), y⟫)| + |⟪u (φ j), w - y⟫| :=
            abs_sub _ _
        _ ≤ |⟪u (φ i), w - y⟫| + |⟪u (φ i), y⟫ - ⟪u (φ j), y⟫| + |⟪u (φ j), w - y⟫| := by
            gcongr; exact abs_add_le _ _
        _ < ε / 3 + ε / 3 + ε / 3 := by linarith
        _ = ε := by ring
    exact cauchySeq_tendsto_of_complete hcauchy
  -- Build bounded linear functional `L : K →L[ℝ] ℝ`
  choose limK hlimK using hconv_K
  have hlimK_add : ∀ (x y : K), limK (x + y : E) (K.add_mem x.2 y.2) =
      limK x.1 x.2 + limK y.1 y.2 := by
    intro x y
    have h1 := hlimK (x + y : E) (K.add_mem x.2 y.2)
    have h2 : Tendsto (fun n => ⟪u (φ n), (x : E) + (y : E)⟫) atTop
        (𝓝 (limK x.1 x.2 + limK y.1 y.2)) := by
      simpa [inner_add_right] using (hlimK x.1 x.2).add (hlimK y.1 y.2)
    exact tendsto_nhds_unique h1 h2
  have hlimK_smul : ∀ (a : ℝ) (x : K), limK (a • (x : E)) (K.smul_mem a x.2) =
      a * limK x.1 x.2 := by
    intro a x
    have h1 := hlimK (a • (x : E)) (K.smul_mem a x.2)
    have h2 : Tendsto (fun n => ⟪u (φ n), a • (x : E)⟫) atTop (𝓝 (a * limK x.1 x.2)) := by
      simpa [inner_smul_right] using (hlimK x.1 x.2).const_mul a
    exact tendsto_nhds_unique h1 h2
  have hlimK_bound : ∀ (x : K), ‖limK x.1 x.2‖ ≤ 1 * ‖x‖ := by
    intro x
    rw [one_mul]
    have hle : ∀ n, ‖⟪u (φ n), (x : E)⟫‖ ≤ ‖x‖ := by
      intro n
      calc ‖⟪u (φ n), (x : E)⟫‖ = |⟪u (φ n), (x : E)⟫| := rfl
        _ ≤ ‖u (φ n)‖ * ‖(x : E)‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hu _) (norm_nonneg _)
        _ = ‖x‖ := one_mul _
    exact le_of_tendsto (hlimK x.1 x.2).norm (Eventually.of_forall hle)
  let Llin : K →ₗ[ℝ] ℝ :=
    { toFun := fun x => limK x.1 x.2
      map_add' := fun x y => hlimK_add x y
      map_smul' := fun a x => hlimK_smul a x }
  let L : StrongDual ℝ K := Llin.mkContinuous 1 hlimK_bound
  have : CompleteSpace K := S.isClosed_topologicalClosure.completeSpace_coe
  let v₀ : K := (InnerProductSpace.toDual ℝ K).symm L
  have hv₀_norm : ‖v₀‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => hlimK_bound x)
  refine ⟨φ, (v₀ : E), hφ_mono, hv₀_norm, fun w => ?_⟩
  have : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let w₁ : K := ⟨K.starProjection w, K.starProjection_apply_mem w⟩
  let w₂ : E := w - K.starProjection w
  have hw₂ : w₂ ∈ Kᗮ := K.sub_starProjection_mem_orthogonal w
  have huK : ∀ n, u (φ n) ∈ K := fun n =>
    Submodule.le_topologicalClosure S (Submodule.subset_span ⟨φ n, rfl⟩)
  have hinner_eq : ∀ n, ⟪u (φ n), w⟫ = ⟪u (φ n), (w₁ : E)⟫ := by
    intro n
    have hsplit : w = (w₁ : E) + w₂ := by simp [w₁, w₂]
    rw [hsplit, inner_add_right, Submodule.inner_right_of_mem_orthogonal (huK n) hw₂, add_zero]
  have hv_eq : ⟪(v₀ : E), w⟫ = ⟪(v₀ : E), (w₁ : E)⟫ := by
    have hsplit : w = (w₁ : E) + w₂ := by simp [w₁, w₂]
    rw [hsplit, inner_add_right, Submodule.inner_right_of_mem_orthogonal v₀.2 hw₂, add_zero]
  have hlim_w₁ : ⟪(v₀ : E), (w₁ : E)⟫ = limK w₁.1 w₁.2 := by
    change ⟪v₀, w₁⟫ = L w₁
    exact InnerProductSpace.toDual_symm_apply
  simp_rw [hinner_eq, hv_eq, hlim_w₁]
  exact hlimK w₁.1 w₁.2

/-! ### Section 3: Compact self-adjoint spectral theorem for an injective HS kernel -/

private lemma h2_proof : OMA.R_mo_299043_R1.H2 := by
  intro G hG_cont hG_symm hG_hs hG_diag hG_inj
  have : IsFiniteMeasure μ := isFiniteMeasure_μ
  -- Step 1: Each row `G x` is in `L²(μ)`
  have hGx_memLp : ∀ x : ℝ, MemLp (G x) 2 μ := by
    intro x
    refine MemLp.of_bound ?_ |G x x| (Eventually.of_forall fun y => by
      simpa [Real.norm_eq_abs] using hG_diag x y)
    exact (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  let gL2 : ℝ → H := fun x => (hGx_memLp x).toLp (G x)
  have hgL2_inner : ∀ (x : ℝ) (f : H), ⟪gL2 x, f⟫ = ∫ y, G x y * (f : ℝ → ℝ) y ∂μ := by
    intro x f
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hGx_memLp x).coeFn_toLp] with y hy
    rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]
  have hgL2_norm_sq : ∀ x : ℝ, ‖gL2 x‖ ^ 2 = ∫ y, (G x y) ^ 2 ∂μ := by
    intro x
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hGx_memLp x).coeFn_toLp] with y hy
    rw [hy, RCLike.inner_apply, conj_trivial, sq]
  have hnorm_gL2_sq_int : Integrable (fun x : ℝ => ‖gL2 x‖ ^ 2) μ := by
    simpa [hgL2_norm_sq] using hG_hs.integral_prod_left
  let C_HS : ℝ := ∫ x, ‖gL2 x‖ ^ 2 ∂μ
  have hC_HS_nonneg : 0 ≤ C_HS := integral_nonneg fun x => sq_nonneg _
  -- Step 2: Construct the bounded self-adjoint injective integral operator `T : H →L[ℝ] H`
  have hT_aestrong : ∀ f : H,
      AEStronglyMeasurable (fun x : ℝ => ∫ y, G x y * (f : ℝ → ℝ) y ∂μ) μ := by
    intro f
    have hprod_meas : AEStronglyMeasurable
        (fun xy : ℝ × ℝ => G xy.1 xy.2 * (f : ℝ → ℝ) xy.2) (μ.prod μ) :=
      hG_cont.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable f).comp_snd)
    exact hprod_meas.integral_prod_right'
  have hT_memLp : ∀ f : H, MemLp (fun x : ℝ => ∫ y, G x y * (f : ℝ → ℝ) y ∂μ) 2 μ := by
    intro f
    rw [memLp_two_iff_integrable_sq (hT_aestrong f)]
    refine (hnorm_gL2_sq_int.mul_const (‖f‖ ^ 2)).mono'
      ((hT_aestrong f).pow 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← hgL2_inner x f]
    have hcs := abs_real_inner_le_norm (gL2 x) f
    have hsq : (⟪gL2 x, f⟫) ^ 2 ≤ (‖gL2 x‖ * ‖f‖) ^ 2 := by
      simpa [sq_abs] using sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact hcs)
    linarith [mul_pow ‖gL2 x‖ ‖f‖ 2]
  have hT_fun_add : ∀ (f g : H) (x : ℝ),
      ∫ y, G x y * ((f + g : H) : ℝ → ℝ) y ∂μ =
        (∫ y, G x y * (f : ℝ → ℝ) y ∂μ) + (∫ y, G x y * (g : ℝ → ℝ) y ∂μ) := by
    intro f g x
    rw [← hgL2_inner, ← hgL2_inner, ← hgL2_inner, inner_add_right]
  have hT_fun_smul : ∀ (a : ℝ) (f : H) (x : ℝ),
      ∫ y, G x y * ((a • f : H) : ℝ → ℝ) y ∂μ =
        a * ∫ y, G x y * (f : ℝ → ℝ) y ∂μ := by
    intro a f x
    rw [← hgL2_inner, ← hgL2_inner, inner_smul_right]
  let Tlin : H →ₗ[ℝ] H :=
    { toFun := fun f => (hT_memLp f).toLp (fun x => ∫ y, G x y * (f : ℝ → ℝ) y ∂μ)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(hT_memLp (f + g)).coeFn_toLp,
          Lp.coeFn_add ((hT_memLp f).toLp _) ((hT_memLp g).toLp _),
          (hT_memLp f).coeFn_toLp, (hT_memLp g).coeFn_toLp] with x h1 h2 h3 h4
        rw [h1, h2, Pi.add_apply, h3, h4, hT_fun_add]
      map_smul' := fun a f => by
        apply Lp.ext
        filter_upwards [(hT_memLp (a • f)).coeFn_toLp,
          Lp.coeFn_smul a ((hT_memLp f).toLp _),
          (hT_memLp f).coeFn_toLp] with x h1 h2 h3
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, h3, hT_fun_smul] }
  have hT_norm_sq : ∀ f : H, ‖Tlin f‖ ^ 2 ≤ C_HS * ‖f‖ ^ 2 := by
    intro f
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hEq : ∫ x, ⟪(Tlin f : ℝ → ℝ) x, (Tlin f : ℝ → ℝ) x⟫ ∂μ =
        ∫ x, (⟪gL2 x, f⟫) ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [(hT_memLp f).coeFn_toLp] with x hx
      change ⟪((hT_memLp f).toLp (fun x => ∫ y, G x y * (f : ℝ → ℝ) y ∂μ) : ℝ → ℝ) x,
        ((hT_memLp f).toLp (fun x => ∫ y, G x y * (f : ℝ → ℝ) y ∂μ) : ℝ → ℝ) x⟫ = _
      rw [hx, RCLike.inner_apply, conj_trivial, ← hgL2_inner x f, sq]
    rw [hEq]
    calc ∫ x, (⟪gL2 x, f⟫) ^ 2 ∂μ
        ≤ ∫ x, ‖gL2 x‖ ^ 2 * ‖f‖ ^ 2 ∂μ := by
          refine integral_mono ?_ (hnorm_gL2_sq_int.mul_const _) fun x => ?_
          · have h1 := (hT_memLp f).integrable_sq
            exact h1.congr (Eventually.of_forall fun y => by dsimp only; rw [hgL2_inner])
          · have hcs := abs_real_inner_le_norm (gL2 x) f
            have hsq : (⟪gL2 x, f⟫) ^ 2 ≤ (‖gL2 x‖ * ‖f‖) ^ 2 := by
              simpa [sq_abs] using sq_le_sq.mpr (by
                rw [abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
                exact hcs)
            linarith [mul_pow ‖gL2 x‖ ‖f‖ 2]
      _ = C_HS * ‖f‖ ^ 2 := integral_mul_const _ _
  let T : H →L[ℝ] H := Tlin.mkContinuous (Real.sqrt C_HS) fun f => by
    have h1 := hT_norm_sq f
    have h2 : ‖Tlin f‖ ^ 2 ≤ (Real.sqrt C_HS * ‖f‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC_HS_nonneg]
      exact h1
    have hnn : 0 ≤ Real.sqrt C_HS * ‖f‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg (Tlin f), hnn]
  have hT_coeFn : ∀ f : H, (T f : ℝ → ℝ) =ᵐ[μ] fun x => ∫ y, G x y * (f : ℝ → ℝ) y ∂μ :=
    fun f => (hT_memLp f).coeFn_toLp
  have hT_inner_eq : ∀ f g : H,
      ⟪T f, g⟫ = ∫ x, (∫ y, G x y * (f : ℝ → ℝ) y ∂μ) * (g : ℝ → ℝ) x ∂μ := by
    intro f g
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hT_coeFn f] with x hx
    rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
  have hT_symm : ∀ f g : H, ⟪T f, g⟫ = ⟪f, T g⟫ := by
    intro f g
    have hint : Integrable (fun xy : ℝ × ℝ =>
        G xy.1 xy.2 * (f : ℝ → ℝ) xy.2 * (g : ℝ → ℝ) xy.1) (μ.prod μ) := by
      have hmeas : AEStronglyMeasurable
          (fun xy : ℝ × ℝ => G xy.1 xy.2 * (f : ℝ → ℝ) xy.2 * (g : ℝ → ℝ) xy.1) (μ.prod μ) :=
        (hG_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd).mul
          (Lp.aestronglyMeasurable g).comp_fst
      have hfg_sq : Integrable (fun xy : ℝ × ℝ => ((g : ℝ → ℝ) xy.1) ^ 2 * ((f : ℝ → ℝ) xy.2) ^ 2)
          (μ.prod μ) :=
        (Lp.memLp g).integrable_sq.mul_prod (Lp.memLp f).integrable_sq
      refine (hG_hs.add hfg_sq).mono' hmeas (Eventually.of_forall fun xy => ?_)
      rw [Real.norm_eq_abs]
      have hsq : 0 ≤ (|G xy.1 xy.2| - |(g : ℝ → ℝ) xy.1 * (f : ℝ → ℝ) xy.2|) ^ 2 := sq_nonneg _
      have h1 : |G xy.1 xy.2 * (f : ℝ → ℝ) xy.2 * (g : ℝ → ℝ) xy.1| =
          |G xy.1 xy.2| * |(g : ℝ → ℝ) xy.1 * (f : ℝ → ℝ) xy.2| := by
        rw [abs_mul, abs_mul, abs_mul]; ring
      have h2 : |G xy.1 xy.2| ^ 2 = (G xy.1 xy.2) ^ 2 := sq_abs _
      have h3 : |(g : ℝ → ℝ) xy.1 * (f : ℝ → ℝ) xy.2| ^ 2 =
          ((g : ℝ → ℝ) xy.1) ^ 2 * ((f : ℝ → ℝ) xy.2) ^ 2 := by
        rw [sq_abs, mul_pow]
      have hnn1 : 0 ≤ (G xy.1 xy.2) ^ 2 := sq_nonneg _
      have hnn2 : 0 ≤ ((g : ℝ → ℝ) xy.1) ^ 2 * ((f : ℝ → ℝ) xy.2) ^ 2 :=
        mul_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [Pi.add_apply]
      nlinarith
    rw [hT_inner_eq f g, real_inner_comm, hT_inner_eq g f]
    have h1 : ∫ x, (∫ y, G x y * (f : ℝ → ℝ) y ∂μ) * (g : ℝ → ℝ) x ∂μ =
        ∫ x, ∫ y, G x y * (f : ℝ → ℝ) y * (g : ℝ → ℝ) x ∂μ ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← integral_mul_const]
    have h2 : ∫ y, (∫ x, G y x * (g : ℝ → ℝ) x ∂μ) * (f : ℝ → ℝ) y ∂μ =
        ∫ y, ∫ x, G x y * (f : ℝ → ℝ) y * (g : ℝ → ℝ) x ∂μ ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      rw [← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [hG_symm y x]; ring
    rw [h1, h2]
    exact integral_integral_swap hint
  have hT_inj : ∀ f : H, T f = 0 → f = 0 := by
    intro f hf
    have hzero : ∀ᵐ x ∂μ, ∫ y, G x y * (f : ℝ → ℝ) y ∂μ = 0 := by
      filter_upwards [hT_coeFn f, show (T f : ℝ → ℝ) =ᵐ[μ] 0 by rw [hf]; exact Lp.coeFn_zero ℝ 2 μ]
        with x h1 h2
      rw [← h1, h2]; rfl
    have hfae := hG_inj (f : ℝ → ℝ) (Lp.memLp f) hzero
    apply Lp.ext
    filter_upwards [hfae, Lp.coeFn_zero ℝ 2 μ] with x h1 h2
    rw [h1, h2]
  -- Step 3: Weak-to-norm continuity of `T` via Dominated Convergence
  have hT_weak_to_norm : ∀ (u : ℕ → H) (v : H), (∀ n, ‖u n‖ ≤ 1) → ‖v‖ ≤ 1 →
      (∀ w : H, Tendsto (fun n => ⟪u n, w⟫) atTop (𝓝 ⟪v, w⟫)) →
      Tendsto (fun n => T (u n)) atTop (𝓝 (T v)) := by
    intro u v hu hv hweak
    have hsq_lim : Tendsto (fun n => ‖T (u n) - T v‖ ^ 2) atTop (𝓝 0) := by
      have hrewrite : ∀ n, ‖T (u n) - T v‖ ^ 2 = ∫ x, (⟪gL2 x, u n - v⟫) ^ 2 ∂μ := by
        intro n
        rw [← map_sub, ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hT_coeFn (u n - v)] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, ← hgL2_inner x (u n - v), sq]
      simp_rw [hrewrite]
      have h0 : (0 : ℝ) = ∫ _x : ℝ, (0 : ℝ) ∂μ := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence (fun x => 4 * ‖gL2 x‖ ^ 2) ?_ ?_ ?_ ?_
      · intro n
        have h1 := (hT_aestrong (u n - v)).pow 2
        exact h1.congr (Eventually.of_forall fun x => by dsimp only [Pi.pow_apply]; rw [hgL2_inner])
      · exact hnorm_gL2_sq_int.const_mul 4
      · intro n
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hcs : |⟪gL2 x, u n - v⟫| ≤ ‖gL2 x‖ * ‖u n - v‖ := abs_real_inner_le_norm _ _
        have hunv : ‖u n - v‖ ≤ 2 := by
          calc ‖u n - v‖ ≤ ‖u n‖ + ‖v‖ := norm_sub_le _ _
            _ ≤ 1 + 1 := add_le_add (hu n) hv
            _ = 2 := by norm_num
        have hle : |⟪gL2 x, u n - v⟫| ≤ 2 * ‖gL2 x‖ := by
          calc |⟪gL2 x, u n - v⟫| ≤ ‖gL2 x‖ * 2 :=
                hcs.trans (mul_le_mul_of_nonneg_left hunv (norm_nonneg _))
            _ = 2 * ‖gL2 x‖ := mul_comm _ _
        have hsq : (⟪gL2 x, u n - v⟫) ^ 2 ≤ (2 * ‖gL2 x‖) ^ 2 := by
          simpa [sq_abs] using sq_le_sq.mpr (by
            rw [abs_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))]
            exact hle)
        linarith [mul_pow (2 : ℝ) ‖gL2 x‖ 2]
      · refine Eventually.of_forall fun x => ?_
        have hlim : Tendsto (fun n => ⟪u n, gL2 x⟫ - ⟪v, gL2 x⟫) atTop (𝓝 0) := by
          simpa [sub_self] using (hweak (gL2 x)).sub (tendsto_const_nhds (x := ⟪v, gL2 x⟫))
        have hEq : (fun n => (⟪gL2 x, u n - v⟫) ^ 2) =
            (fun n => (⟪u n, gL2 x⟫ - ⟪v, gL2 x⟫) ^ 2) := by
          funext n
          rw [inner_sub_right, real_inner_comm (gL2 x) (u n), real_inner_comm (gL2 x) v]
        rw [hEq]
        simpa using hlim.pow 2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  -- Step 4: Infinite-dimensionality of `H` (orthogonal complement of any `Fin k → H` is nontrivial)
  have hinf_dim : ∀ (k : ℕ) (e : Fin k → H), ∃ w : H, w ≠ 0 ∧ ∀ j : Fin k, ⟪w, e j⟫ = 0 := by
    intro k e
    let χ_mem : ∀ i : Fin (k + 1), MemLp ((Ico (i.1 : ℝ) (i.1 + 1)).indicator (1 : ℝ → ℝ)) 2 μ :=
      fun _ => MemLp.indicator measurableSet_Ico (memLp_const (1 : ℝ))
    let χ : Fin (k + 1) → H := fun i =>
      (χ_mem i).toLp ((Ico (i.1 : ℝ) (i.1 + 1)).indicator (1 : ℝ → ℝ))
    have hχ_norm_pos : ∀ i : Fin (k + 1), 0 < ‖χ i‖ ^ 2 := by
      intro i
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hEq : ∫ x, ⟪(χ i : ℝ → ℝ) x, (χ i : ℝ → ℝ) x⟫ ∂μ =
          ∫ x, (Ico (i.1 : ℝ) (i.1 + 1)).indicator (1 : ℝ → ℝ) x ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(χ_mem i).coeFn_toLp] with x hx
        change ⟪((χ_mem i).toLp _ : ℝ → ℝ) x, ((χ_mem i).toLp _ : ℝ → ℝ) x⟫ = _
        rw [hx, RCLike.inner_apply, conj_trivial]
        by_cases hxi : x ∈ Ico (i.1 : ℝ) (i.1 + 1) <;> simp [hxi]
      rw [hEq, integral_indicator_one measurableSet_Ico]
      exact ENNReal.toReal_pos (μ_Ico_pos i.1).ne' (measure_ne_top μ _)
    have hχ_orth : ∀ i j : Fin (k + 1), i ≠ j → ⟪χ i, χ j⟫ = 0 := by
      intro i j hij
      rw [L2.inner_def]
      have hzero : (fun x => ⟪(χ i : ℝ → ℝ) x, (χ j : ℝ → ℝ) x⟫) =ᵐ[μ] (fun _ => (0 : ℝ)) := by
        filter_upwards [(χ_mem i).coeFn_toLp, (χ_mem j).coeFn_toLp] with x hi hj
        change ⟪((χ_mem i).toLp _ : ℝ → ℝ) x, ((χ_mem j).toLp _ : ℝ → ℝ) x⟫ = 0
        rw [hi, hj, RCLike.inner_apply, conj_trivial]
        by_cases hxi : x ∈ Ico (i.1 : ℝ) (i.1 + 1)
        · have hxj : x ∉ Ico (j.1 : ℝ) (j.1 + 1) := by
            intro hxj
            have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
            have h1 : (i.1 : ℝ) ≤ x ∧ x < i.1 + 1 := hxi
            have h2 : (j.1 : ℝ) ≤ x ∧ x < j.1 + 1 := hxj
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have : (i.1 : ℝ) + 1 ≤ j.1 := by exact_mod_cast hlt
              linarith
            · have : (j.1 : ℝ) + 1 ≤ i.1 := by exact_mod_cast hgt
              linarith
          simp [hxi, hxj]
        · simp [hxi]
      rw [integral_congr_ae hzero, integral_zero]
    let f : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := fun c j => ∑ i : Fin (k + 1), c i * ⟪χ i, e j⟫
        map_add' := fun c d => by
          ext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun a c => by
          ext j; simp [Finset.mul_sum, mul_assoc] }
    have hker : LinearMap.ker f ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hbot
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp at hle
    obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    let w : H := ∑ i : Fin (k + 1), c i • χ i
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hc_ne
      ext i
      have h0 : ⟪w, χ i⟫ = 0 := by rw [hw0, inner_zero_left]
      have h1 : ⟪w, χ i⟫ = c i * ‖χ i‖ ^ 2 := by
        simp only [w, sum_inner, real_inner_smul_left]
        rw [Finset.sum_eq_single i]
        · rw [real_inner_self_eq_norm_sq]
        · intro j _ hji
          rw [hχ_orth j i hji, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [h1] at h0
      exact (mul_eq_zero.mp h0).resolve_right (hχ_norm_pos i).ne'
    refine ⟨w, hw_ne, fun j => ?_⟩
    have hfj := congr_fun (LinearMap.mem_ker.mp hc_mem) j
    simpa [w, f, sum_inner, real_inner_smul_left] using hfj
  -- Step 5: Single-step Rayleigh quotient eigenvector on `V = {w | ∀ j : Fin k, ⟪w, e j⟫ = 0}`
  have hrayleigh : ∀ (k : ℕ) (e : Fin k → H) (lam : Fin k → ℝ),
      (∀ j, T (e j) = lam j • e j) →
      ∃ (ν : ℝ) (v : H), ν ≠ 0 ∧ ‖v‖ = 1 ∧ (∀ j, ⟪v, e j⟫ = 0) ∧ T v = ν • v ∧
        (∀ w : H, (∀ j, ⟪w, e j⟫ = 0) → ‖T w‖ ≤ |ν| * ‖w‖) := by
    intro k e lam he_eig
    let inV : H → Prop := fun w => ∀ j : Fin k, ⟪w, e j⟫ = 0
    have hV_zero : inV 0 := fun j => inner_zero_left _
    have hV_add : ∀ {x y}, inV x → inV y → inV (x + y) := fun {_ _} hx hy j => by
      rw [inner_add_left, hx j, hy j, add_zero]
    have hV_sub : ∀ {x y}, inV x → inV y → inV (x - y) := fun {_ _} hx hy j => by
      rw [inner_sub_left, hx j, hy j, sub_zero]
    have hV_smul : ∀ (a : ℝ) {x}, inV x → inV (a • x) := fun a {_} hx j => by
      rw [real_inner_smul_left, hx j, mul_zero]
    have hV_T : ∀ {x}, inV x → inV (T x) := fun {_} hx j => by
      rw [hT_symm, he_eig j, real_inner_smul_right, hx j, mul_zero]
    let Q : Set ℝ := {r : ℝ | ∃ x : H, inV x ∧ ‖x‖ ≤ 1 ∧ r = |⟪T x, x⟫|}
    have hQ_ne : Q.Nonempty := ⟨0, 0, hV_zero, by simp, by simp⟩
    have hQ_bdd : BddAbove Q := by
      refine ⟨‖T‖, ?_⟩
      rintro r ⟨x, _, hx1, rfl⟩
      calc |⟪T x, x⟫| ≤ ‖T x‖ * ‖x‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg _)
        _ ≤ (‖T‖ * 1) * 1 := by
            have h1 : ‖T‖ * ‖x‖ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)
            exact mul_le_mul h1 hx1 (norm_nonneg _) (by positivity)
        _ = ‖T‖ := by ring
    let M : ℝ := sSup Q
    have hM_nonneg : 0 ≤ M := le_csSup hQ_bdd ⟨0, hV_zero, by simp, by simp⟩
    have hM_quad : ∀ x : H, inV x → |⟪T x, x⟫| ≤ M * ‖x‖ ^ 2 := by
      intro x hx
      by_cases hx0 : x = 0
      · simp [hx0]
      · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let y : H := (‖x‖⁻¹) • x
        have hyV : inV y := hV_smul _ hx
        have hy1 : ‖y‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
        have hle : |⟪T y, y⟫| ≤ M := le_csSup hQ_bdd ⟨y, hyV, hy1, rfl⟩
        have hscale : |⟪T y, y⟫| = (‖x‖ ^ 2)⁻¹ * |⟪T x, x⟫| := by
          simp only [y, map_smul, real_inner_smul_left, real_inner_smul_right, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr hpos.le)]
          field_simp [hpos.ne']
        rw [hscale] at hle
        have hsq_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos hpos
        calc |⟪T x, x⟫| = ‖x‖ ^ 2 * ((‖x‖ ^ 2)⁻¹ * |⟪T x, x⟫|) := by field_simp [hsq_pos.ne']
          _ ≤ ‖x‖ ^ 2 * M := mul_le_mul_of_nonneg_left hle hsq_pos.le
          _ = M * ‖x‖ ^ 2 := mul_comm _ _
    -- Polarization: `∀ x ∈ V, ‖T x‖ ≤ M * ‖x‖`
    have hM_op : ∀ x : H, inV x → ‖T x‖ ≤ M * ‖x‖ := by
      intro x hx
      by_cases hTx0 : T x = 0
      · rw [hTx0, norm_zero]; exact mul_nonneg hM_nonneg (norm_nonneg _)
      · have hx0 : x ≠ 0 := fun h => hTx0 (by rw [h, map_zero])
        have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hTxn : 0 < ‖T x‖ := norm_pos_iff.mpr hTx0
        let y : H := (‖x‖ / ‖T x‖) • T x
        have hyV : inV y := hV_smul _ (hV_T hx)
        have hyn : ‖y‖ = ‖x‖ := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hxn.le hTxn.le),
            div_mul_cancel₀ _ hTxn.ne']
        have hpol : 4 * ⟪T x, y⟫ = ⟪T (x + y), x + y⟫ - ⟪T (x - y), x - y⟫ := by
          have h1 : ⟪T (x + y), x + y⟫ = ⟪T x, x⟫ + 2 * ⟪T x, y⟫ + ⟪T y, y⟫ := by
            rw [map_add, inner_add_left, inner_add_right, inner_add_right, hT_symm y x,
              real_inner_comm y (T x)]
            ring
          have h2 : ⟪T (x - y), x - y⟫ = ⟪T x, x⟫ - 2 * ⟪T x, y⟫ + ⟪T y, y⟫ := by
            rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hT_symm y x,
              real_inner_comm y (T x)]
            ring
          linarith
        have hxy : ⟪T x, y⟫ = ‖x‖ * ‖T x‖ := by
          simp only [y, real_inner_smul_right, real_inner_self_eq_norm_sq]
          field_simp [hTxn.ne']
        have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          rw [inner_add_left, inner_add_right, inner_add_right,
            inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm y x]
          ring
        have hle1 := (le_abs_self _).trans (hM_quad (x + y) (hV_add hx hyV))
        have hle2 := (neg_le_abs _).trans (hM_quad (x - y) (hV_sub hx hyV))
        have h4 : 4 * (‖x‖ * ‖T x‖) ≤ 4 * (M * ‖x‖ ^ 2) := by
          calc 4 * (‖x‖ * ‖T x‖) = ⟪T (x + y), x + y⟫ - ⟪T (x - y), x - y⟫ := by
                rw [← hxy, hpol]
            _ ≤ M * ‖x + y‖ ^ 2 + M * ‖x - y‖ ^ 2 := by linarith
            _ = M * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by ring
            _ = M * (2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) := by rw [hpar]
            _ = 4 * (M * ‖x‖ ^ 2) := by rw [hyn]; ring
        nlinarith
    have hM_pos : 0 < M := by
      obtain ⟨w, hw_ne, hwV⟩ := hinf_dim k e
      have hTw_ne : T w ≠ 0 := fun h => hw_ne (hT_inj w h)
      have h1 : 0 < ‖T w‖ := norm_pos_iff.mpr hTw_ne
      have h2 := hM_op w hwV
      nlinarith [norm_pos_iff.mpr hw_ne]
    -- Choose maximizing sequence `u : ℕ → H` in `V` with `‖u n‖ ≤ 1` and `|⟪T (u n), u n⟫| → M`
    have hex_seq : ∀ n : ℕ, ∃ x : H, inV x ∧ ‖x‖ ≤ 1 ∧ M - 1 / ((n : ℝ) + 1) < |⟪T x, x⟫| := by
      intro n
      have hlt : M - 1 / ((n : ℝ) + 1) < sSup Q := by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      obtain ⟨r, ⟨x, hxV, hx1, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hQ_ne hlt
      exact ⟨x, hxV, hx1, hr⟩
    choose u huV hu1 hu_near using hex_seq
    have hu_abs_lim : Tendsto (fun n => |⟪T (u n), u n⟫|) atTop (𝓝 M) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun n : ℕ => M - 1 / ((n : ℝ) + 1)) (h := fun _ => M) ?_ tendsto_const_nhds
        (fun n => (hu_near n).le) (fun n => le_csSup hQ_bdd ⟨u n, huV n, hu1 n, rfl⟩)
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub h0
    -- Extract weakly convergent subsequence `u (φ n) ⇀ v`
    obtain ⟨φ, v, hφ_mono, hv1, hweak⟩ := exists_weak_subseq u hu1
    have hvV : inV v := fun j => by
      have h0 : Tendsto (fun n => ⟪u (φ n), e j⟫) atTop (𝓝 0) := by
        simp [huV _ j]
      exact tendsto_nhds_unique (hweak (e j)) h0
    have hTv_lim : Tendsto (fun n => T (u (φ n))) atTop (𝓝 (T v)) :=
      hT_weak_to_norm (u ∘ φ) v (fun n => hu1 (φ n)) hv1 hweak
    -- Show `⟪T (u (φ n)), u (φ n)⟫ → ⟪T v, v⟫`
    have hquad_lim : Tendsto (fun n => ⟪T (u (φ n)), u (φ n)⟫) atTop (𝓝 ⟪T v, v⟫) := by
      have hdiff : Tendsto (fun n => ⟪T (u (φ n)), u (φ n)⟫ - ⟪T v, v⟫) atTop (𝓝 0) := by
        have hrewrite : ∀ n, ⟪T (u (φ n)), u (φ n)⟫ - ⟪T v, v⟫ =
            ⟪T (u (φ n)) - T v, u (φ n)⟫ + (⟪u (φ n), T v⟫ - ⟪v, T v⟫) := by
          intro n
          rw [inner_sub_left, real_inner_comm (u (φ n)) (T v), real_inner_comm v (T v)]
          ring
        simp_rw [hrewrite]
        have h1 : Tendsto (fun n => ⟪T (u (φ n)) - T v, u (φ n)⟫) atTop (𝓝 0) := by
          refine squeeze_zero_norm (a := fun n => ‖T (u (φ n)) - T v‖) (fun n => ?_) ?_
          · calc ‖⟪T (u (φ n)) - T v, u (φ n)⟫‖
                ≤ ‖T (u (φ n)) - T v‖ * ‖u (φ n)‖ := abs_real_inner_le_norm _ _
              _ ≤ ‖T (u (φ n)) - T v‖ * 1 :=
                mul_le_mul_of_nonneg_left (hu1 _) (norm_nonneg _)
              _ = ‖T (u (φ n)) - T v‖ := mul_one _
          · exact tendsto_iff_norm_sub_tendsto_zero.mp hTv_lim
        have h2 : Tendsto (fun n => ⟪u (φ n), T v⟫ - ⟪v, T v⟫) atTop (𝓝 0) := by
          simpa [sub_self] using (hweak (T v)).sub (tendsto_const_nhds (x := ⟪v, T v⟫))
        simpa using h1.add h2
      simpa using hdiff.add (tendsto_const_nhds (x := ⟪T v, v⟫))
    let ν : ℝ := ⟪T v, v⟫
    have hν_abs : |ν| = M := by
      have h1 : Tendsto (fun n => |⟪T (u (φ n)), u (φ n)⟫|) atTop (𝓝 |ν|) := hquad_lim.abs
      have h2 : Tendsto (fun n => |⟪T (u (φ n)), u (φ n)⟫|) atTop (𝓝 M) :=
        hu_abs_lim.comp hφ_mono.tendsto_atTop
      exact tendsto_nhds_unique h1 h2
    have hν_ne : ν ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hν_abs
      linarith
    have hv_norm : ‖v‖ = 1 := by
      have hle1 : M ≤ M * ‖v‖ ^ 2 := by
        calc M = |ν| := hν_abs.symm
          _ ≤ M * ‖v‖ ^ 2 := hM_quad v hvV
      have hsq : 1 ≤ ‖v‖ ^ 2 := by nlinarith
      nlinarith [norm_nonneg v]
    have hTv_eq : T v = ν • v := by
      have hnorm0 : ‖T v - ν • v‖ ^ 2 ≤ 0 := by
        have hexp : ‖T v - ν • v‖ ^ 2 = ‖T v‖ ^ 2 - 2 * ν * ⟪T v, v⟫ + ν ^ 2 * ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm v (T v)]
          ring
        have hTvb : ‖T v‖ ≤ M := by simpa [hv_norm] using hM_op v hvV
        have hTvsq : ‖T v‖ ^ 2 ≤ ν ^ 2 := by
          have : ‖T v‖ ^ 2 ≤ |ν| ^ 2 := by
            rw [hν_abs]
            exact sq_le_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM_nonneg]
              exact hTvb)
          simpa [sq_abs] using this
        rw [hexp, hv_norm]
        change ‖T v‖ ^ 2 - 2 * ν * ν + ν ^ 2 * 1 ^ 2 ≤ 0
        linarith
      have h0 : ‖T v - ν • v‖ = 0 := by nlinarith [norm_nonneg (T v - ν • v)]
      exact sub_eq_zero.mp (norm_eq_zero.mp h0)
    refine ⟨ν, v, hν_ne, hv_norm, hvV, hTv_eq, fun w hw => ?_⟩
    rw [hν_abs]
    exact hM_op w hw
  -- Step 6: Inductively build the full orthonormal sequence of eigenvectors `(ν k, u k)`
  choose nextν nextv hnextν_ne hnextv_norm hnextv_orth hnextv_eig hnextv_op using hrayleigh
  let Seq (k : ℕ) :=
    { p : (Fin k → ℝ) × (Fin k → H) //
      (∀ j, p.1 j ≠ 0) ∧
      (∀ j, ‖p.2 j‖ = 1) ∧
      (∀ i j, i ≠ j → ⟪p.2 i, p.2 j⟫ = 0) ∧
      (∀ j, T (p.2 j) = p.1 j • p.2 j) ∧
      (∀ j : Fin k, ∀ w : H, (∀ i : Fin k, i.1 < j.1 → ⟪w, p.2 i⟫ = 0) → ‖T w‖ ≤ |p.1 j| * ‖w‖) }
  let stepSeq : ∀ k, Seq k → Seq (k + 1) := fun k s =>
    let lam := s.1.1
    let e := s.1.2
    let hne := s.2.1
    let hnm := s.2.2.1
    let horth := s.2.2.2.1
    let heig := s.2.2.2.2.1
    let hop := s.2.2.2.2.2
    let ν₀ := nextν k e lam heig
    let v₀ := nextv k e lam heig
    ⟨(Fin.snoc lam ν₀, Fin.snoc e v₀),
      ⟨fun j => Fin.lastCases (by simpa [Fin.snoc_last] using hnextν_ne k e lam heig)
         (fun j' => by simpa [Fin.snoc_castSucc] using hne j') j,
       fun j => Fin.lastCases (by simpa [Fin.snoc_last] using hnextv_norm k e lam heig)
         (fun j' => by simpa [Fin.snoc_castSucc] using hnm j') j,
       fun i j => by
         refine Fin.lastCases ?_ (fun i' => ?_) i
         · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
           simpa [Fin.snoc_last, Fin.snoc_castSucc] using hnextv_orth k e lam heig j'
         · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
           · simp only [Fin.snoc_castSucc, Fin.snoc_last]
             rw [real_inner_comm]
             exact hnextv_orth k e lam heig i'
           · simp only [Fin.snoc_castSucc]
             exact horth i' j' (fun hEq => h (congrArg Fin.castSucc hEq)),
       fun j => Fin.lastCases (by simpa [Fin.snoc_last] using hnextv_eig k e lam heig)
         (fun j' => by simpa [Fin.snoc_castSucc] using heig j') j,
       fun j w => by
         refine Fin.lastCases (fun hw => ?_) (fun j' hw => ?_) j
         · simp only [Fin.snoc_last]
           exact hnextv_op k e lam heig w (fun i => by
             simpa [Fin.snoc_castSucc] using hw i.castSucc i.isLt)
         · simp only [Fin.snoc_castSucc]
           exact hop j' w (fun i hi => by
             simpa [Fin.snoc_castSucc] using hw i.castSucc hi)⟩⟩
  let seq : ∀ k, Seq k :=
    Nat.rec ⟨(Fin.elim0, Fin.elim0), ⟨fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun i => Fin.elim0 i, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩⟩ stepSeq
  have hseq_ext : ∀ (k : ℕ) (i : Fin k),
      (seq (k + 1)).1.1 i.castSucc = (seq k).1.1 i ∧
      (seq (k + 1)).1.2 i.castSucc = (seq k).1.2 i := fun k i =>
    ⟨by simp [seq, stepSeq, Fin.snoc_castSucc],
     by simp [seq, stepSeq, Fin.snoc_castSucc]⟩
  have hseq_agree : ∀ (m n : ℕ) (hmn : m ≤ n) (i : Fin m),
      (seq n).1.1 ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ = (seq m).1.1 i ∧
      (seq n).1.2 ⟨i.1, lt_of_lt_of_le i.2 hmn⟩ = (seq m).1.2 i := by
    intro m n hmn
    induction hmn with
    | refl => intro i; exact ⟨rfl, rfl⟩
    | @step k hmk ih =>
      intro i
      have h1 := hseq_ext k ⟨i.1, lt_of_lt_of_le i.2 hmk⟩
      have h2 := ih i
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  let ν : ℕ → ℝ := fun k => (seq (k + 1)).1.1 (Fin.last k)
  let u : ℕ → H := fun k => (seq (k + 1)).1.2 (Fin.last k)
  have hseq_at : ∀ (n : ℕ) (i : Fin n),
      (seq n).1.1 i = ν i.1 ∧ (seq n).1.2 i = u i.1 := by
    intro n i
    have h := hseq_agree (i.1 + 1) n i.2 (Fin.last i.1)
    exact ⟨h.1, h.2⟩
  have hν_ne : ∀ k, ν k ≠ 0 := fun k => (seq (k + 1)).2.1 (Fin.last k)
  have hu_norm : ∀ k, ‖u k‖ = 1 := fun k => (seq (k + 1)).2.2.1 (Fin.last k)
  have hu_orth : ∀ j k, j ≠ k → ⟪u j, u k⟫ = 0 := by
    intro j k hjk
    let n := max j k + 1
    have hj : j < n := by omega
    have hk : k < n := by omega
    rw [← (hseq_at n ⟨j, hj⟩).2, ← (hseq_at n ⟨k, hk⟩).2]
    exact (seq n).2.2.2.1 ⟨j, hj⟩ ⟨k, hk⟩ (by simpa [Fin.ext_iff] using hjk)
  have hu_on : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]
    intro j k
    by_cases hjk : j = k
    · subst hjk; rw [if_pos rfl, real_inner_self_eq_norm_sq, hu_norm, one_pow]
    · rw [if_neg hjk, hu_orth j k hjk]
  have hu_eig : ∀ k, T (u k) = ν k • u k := fun k => (seq (k + 1)).2.2.2.2.1 (Fin.last k)
  have hu_op : ∀ k (w : H), (∀ j < k, ⟪w, u j⟫ = 0) → ‖T w‖ ≤ |ν k| * ‖w‖ := by
    intro k w hw
    exact (seq (k + 1)).2.2.2.2.2 (Fin.last k) w fun i hi => by
      rw [(hseq_at (k + 1) i).2]
      exact hw i.1 hi
  -- Step 7: Bessel summability `Summable (fun k => (ν k) ^ 2)` and `|ν k| → 0`
  have hν_sq_sum : Summable (fun k => (ν k) ^ 2) := by
    refine summable_of_sum_le (c := C_HS) (fun k => sq_nonneg _) fun s => ?_
    have hterm : ∀ k : ℕ, (ν k) ^ 2 = ∫ x, (⟪gL2 x, u k⟫) ^ 2 ∂μ := by
      intro k
      have h1 : (ν k) ^ 2 = ‖T (u k)‖ ^ 2 := by
        rw [hu_eig k, norm_smul, hu_norm k, mul_one, Real.norm_eq_abs, sq_abs]
      rw [h1, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hT_coeFn (u k)] with x hx
      rw [hx, RCLike.inner_apply, conj_trivial, ← hgL2_inner x (u k), sq]
    simp_rw [hterm]
    rw [← integral_finsetSum]
    · refine integral_mono ?_ hnorm_gL2_sq_int fun x => ?_
      · refine integrable_finsetSum s fun k _ => ?_
        have h1 := (hT_memLp (u k)).integrable_sq
        exact h1.congr (Eventually.of_forall fun y => by dsimp only; rw [hgL2_inner])
      · have hb := hu_on.sum_inner_products_le (gL2 x) (s := s)
        simpa [real_inner_comm (u _) (gL2 x), Real.norm_eq_abs, sq_abs] using hb
    · intro k _
      have h1 := (hT_memLp (u k)).integrable_sq
      exact h1.congr (Eventually.of_forall fun y => by dsimp only; rw [hgL2_inner])
  have hν_abs_zero : Tendsto (fun k => |ν k|) atTop (𝓝 0) := by
    have hsq := hν_sq_sum.tendsto_atTop_zero
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using hsqrt
  -- Step 8: Parseval identity for every `f : H`
  have hparseval : ∀ f : H, HasSum (fun k => (⟪f, u k⟫) ^ 2) (‖f‖ ^ 2) := by
    intro f
    let S : ℕ → H := fun N => ∑ k ∈ Finset.range N, ⟪f, u k⟫ • u k
    let r : ℕ → H := fun N => f - S N
    have hr_orth : ∀ N j, j < N → ⟪r N, u j⟫ = 0 := by
      intro N j hj
      simp only [r, S, inner_sub_left, sum_inner, real_inner_smul_left]
      rw [Finset.sum_eq_single j]
      · rw [real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, sub_self]
      · intro k _ hkj; rw [hu_orth k j hkj, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
    have hS_norm_sq : ∀ N, ‖S N‖ ^ 2 = ∑ k ∈ Finset.range N, (⟪f, u k⟫) ^ 2 := by
      intro N
      rw [← real_inner_self_eq_norm_sq]
      simp only [S, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.sum_eq_single k]
      · rw [real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, sq]
      · intro j _ hjk; rw [hu_orth j k hjk, mul_zero, mul_zero]
      · intro hnot; exact absurd hk hnot
    have hpyth : ∀ N, ‖f‖ ^ 2 = (∑ k ∈ Finset.range N, (⟪f, u k⟫) ^ 2) + ‖r N‖ ^ 2 := by
      intro N
      have hSr : ⟪r N, S N⟫ = 0 := by
        simp only [S, inner_sum, real_inner_smul_right]
        exact Finset.sum_eq_zero fun k hk => by rw [hr_orth N k (Finset.mem_range.mp hk), mul_zero]
      have hf : f = S N + r N := by simp [r]
      calc ‖f‖ ^ 2 = ⟪S N + r N, S N + r N⟫ := by rw [← hf, real_inner_self_eq_norm_sq]
        _ = ‖S N‖ ^ 2 + 2 * ⟪r N, S N⟫ + ‖r N‖ ^ 2 := by
            rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm (S N) (r N),
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
        _ = (∑ k ∈ Finset.range N, (⟪f, u k⟫) ^ 2) + ‖r N‖ ^ 2 := by
            rw [hSr, hS_norm_sq]; ring
    have hcoeff_sum : Summable (fun k => (⟪f, u k⟫) ^ 2) := by
      refine summable_of_sum_range_le (c := ‖f‖ ^ 2) (fun k => sq_nonneg _) fun N => ?_
      linarith [hpyth N, sq_nonneg ‖r N‖]
    -- Show `r` is Cauchy in `H`, hence converges to `r_inf`
    have hr_diff_sq : ∀ {M N : ℕ}, M ≤ N →
        ‖r N - r M‖ ^ 2 = (∑ k ∈ Finset.range N, (⟪f, u k⟫) ^ 2) -
          (∑ k ∈ Finset.range M, (⟪f, u k⟫) ^ 2) := by
      intro M N hMN
      have heq : r N - r M = -(S N - S M) := by simp [r]
      rw [heq, norm_neg, ← real_inner_self_eq_norm_sq]
      have hSM_sub : S N - S M = ∑ k ∈ Finset.Ico M N, ⟪f, u k⟫ • u k := by
        have hsplit := Finset.sum_range_add_sum_Ico (fun k => ⟪f, u k⟫ • u k) hMN
        exact (eq_sub_of_add_eq' hsplit).symm
      rw [hSM_sub]
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
      have hsum_ico : (∑ k ∈ Finset.Ico M N, ∑ j ∈ Finset.Ico M N,
          ⟪f, u k⟫ * (⟪f, u j⟫ * ⟪u j, u k⟫)) = ∑ k ∈ Finset.Ico M N, (⟪f, u k⟫) ^ 2 := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.sum_eq_single k]
        · rw [real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, sq]
        · intro j _ hjk; rw [hu_orth j k hjk, mul_zero, mul_zero]
        · intro hnot; exact absurd hk hnot
      rw [hsum_ico]
      have hsplit2 := Finset.sum_range_add_sum_Ico (fun k => (⟪f, u k⟫) ^ 2) hMN
      linarith
    have hr_cauchy : CauchySeq r := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hcs := hcoeff_sum.hasSum.tendsto_sum_nat.cauchySeq
      rw [Metric.cauchySeq_iff] at hcs
      obtain ⟨N, hN⟩ := hcs (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun i hi j hj => ?_⟩
      rw [dist_eq_norm]
      have hsq_lt : ‖r i - r j‖ ^ 2 < ε ^ 2 := by
        rcases le_total j i with hji | hij
        · rw [hr_diff_sq hji]
          have h1 := hN i hi j hj
          rw [Real.dist_eq] at h1
          exact (le_abs_self _).trans_lt h1
        · rw [norm_sub_rev, hr_diff_sq hij]
          have h1 := hN j hj i hi
          rw [Real.dist_eq] at h1
          exact (le_abs_self _).trans_lt h1
      nlinarith [norm_nonneg (r i - r j)]
    obtain ⟨r_inf, hr_lim⟩ := cauchySeq_tendsto_of_complete hr_cauchy
    have hr_inf_orth : ∀ j : ℕ, ⟪r_inf, u j⟫ = 0 := by
      intro j
      have hlim1 : Tendsto (fun N => ⟪r N, u j⟫) atTop (𝓝 ⟪r_inf, u j⟫) :=
        ((continuous_id.inner continuous_const).tendsto r_inf).comp hr_lim
      have hlim2 : Tendsto (fun N => ⟪r N, u j⟫) atTop (𝓝 0) :=
        tendsto_atTop_of_eventually_const (i₀ := j + 1) fun N hN => hr_orth N j (by omega)
      exact tendsto_nhds_unique hlim1 hlim2
    have hTr_inf_zero : T r_inf = 0 := by
      have hle0 : ‖T r_inf‖ ≤ 0 := by
        have hlim : Tendsto (fun k => |ν k| * ‖r_inf‖) atTop (𝓝 0) := by
          simpa using hν_abs_zero.mul_const ‖r_inf‖
        exact ge_of_tendsto' hlim fun k => hu_op k r_inf fun j _ => hr_inf_orth j
      exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
    have hr_inf_zero : r_inf = 0 := hT_inj r_inf hTr_inf_zero
    rw [hr_inf_zero] at hr_lim
    have hr_norm_sq_zero : Tendsto (fun N => ‖r N‖ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N => ‖r N‖) atTop (𝓝 0) := by
        simpa using hr_lim.norm
      simpa using h1.pow 2
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => sq_nonneg _)]
    have hEq : (fun N => ∑ k ∈ Finset.range N, (⟪f, u k⟫) ^ 2) =
        (fun N => ‖f‖ ^ 2 - ‖r N‖ ^ 2) := by
      funext N; linarith [hpyth N]
    rw [hEq]
    simpa using tendsto_const_nhds.sub hr_norm_sq_zero
  -- Step 9: Lift `u k` to pointwise eigenfunctions `ψ k`
  let ψ : ℕ → ℝ → ℝ := fun k x => (ν k)⁻¹ * ∫ y, G x y * (u k : ℝ → ℝ) y ∂μ
  have hψ_ae : ∀ k, ψ k =ᵐ[μ] (u k : ℝ → ℝ) := by
    intro k
    have h1 : (T (u k) : ℝ → ℝ) =ᵐ[μ] fun x => ν k * (u k : ℝ → ℝ) x := by
      rw [hu_eig k]
      filter_upwards [Lp.coeFn_smul (ν k) (u k)] with x hx
      simpa [smul_eq_mul] using hx
    filter_upwards [hT_coeFn (u k), h1] with x hx1 hx2
    change (ν k)⁻¹ * ∫ y, G x y * (u k : ℝ → ℝ) y ∂μ = (u k : ℝ → ℝ) x
    rw [← hx1, hx2, inv_mul_cancel_left₀ (hν_ne k)]
  refine ⟨ν, ψ, hν_ne, hν_sq_sum, ?_, ?_, ?_, ?_⟩
  · intro k
    exact (Lp.memLp (u k)).ae_eq (hψ_ae k).symm
  · intro j k
    have hEq : ∫ x, ψ j x * ψ k x ∂μ = ⟪u j, u k⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hψ_ae j, hψ_ae k] with x hj hk
      rw [hj, hk, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hEq]
    by_cases hjk : j = k
    · subst hjk; rw [if_pos rfl, real_inner_self_eq_norm_sq, hu_norm, one_pow]
    · rw [if_neg hjk, hu_orth j k hjk]
  · intro k x
    have hEq : ∫ y, G x y * ψ k y ∂μ = ∫ y, G x y * (u k : ℝ → ℝ) y ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hψ_ae k] with y hy
      rw [hy]
    rw [hEq]
    change _ = ν k * ((ν k)⁻¹ * ∫ y, G x y * (u k : ℝ → ℝ) y ∂μ)
    rw [mul_inv_cancel_left₀ (hν_ne k)]
  · intro f hf
    let fL2 : H := hf.toLp f
    have h1 : ∀ k, (∫ x, f x * ψ k x ∂μ) ^ 2 = (⟪fL2, u k⟫) ^ 2 := by
      intro k
      congr 1
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp, hψ_ae k] with x hfx hψx
      rw [hfx, hψx, RCLike.inner_apply, conj_trivial, mul_comm]
    have h2 : ∫ x, (f x) ^ 2 ∂μ = ‖fL2‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with x hfx
      rw [hfx, RCLike.inner_apply, conj_trivial, sq]
    simp_rw [h1, h2]
    exact hparseval fL2

end

end OMA.P_mo_299043_R1_H2

theorem OMA.solution : OMA.R_mo_299043_R1.H2 := OMA.P_mo_299043_R1_H2.h2_proof
