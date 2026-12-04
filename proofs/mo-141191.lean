import OMAStatements.S_mo_141191

open OMA.S_mo_141191
open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace ENNReal NNReal

lemma mo_support (g : ℝ) :
    sSup ((fun y : ℝ ↦ ⟪g, y⟫_ℝ) '' Metric.closedBall 0 1) = |g| := by
  have hb : ∀ z ∈ ((fun y : ℝ ↦ ⟪g, y⟫_ℝ) '' Metric.closedBall 0 1), z ≤ |g| := by
    rintro z ⟨y, hy, rfl⟩
    have hy' : |y| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hy
    calc
      ⟪g, y⟫_ℝ ≤ |⟪g, y⟫_ℝ| := le_abs_self _
      _ = |g| * |y| := by simp [abs_mul, mul_comm]
      _ ≤ |g| := by
        simpa using mul_le_mul_of_nonneg_left hy' (abs_nonneg g)
  have hm : |g| ∈ ((fun y : ℝ ↦ ⟪g, y⟫_ℝ) '' Metric.closedBall 0 1) := by
    by_cases hg : 0 ≤ g
    · refine ⟨1, ?_, ?_⟩
      · norm_num [Metric.mem_closedBall, Real.dist_eq]
      · simp [abs_of_nonneg hg]
    · refine ⟨-1, ?_, ?_⟩
      · norm_num [Metric.mem_closedBall, Real.dist_eq]
      · simp [abs_of_neg (lt_of_not_ge hg)]
  exact le_antisymm (csSup_le ⟨_, hm⟩ hb) (le_csSup ⟨_, hb⟩ hm)

lemma mo_gauss_lt : (∫ g, |g| ∂(stdGaussian ℝ)) < 1 := by
  let μ := stdGaussian ℝ
  change (∫ x, |x| ∂μ) < 1
  have hm : MemLp (fun x : ℝ => x) 2 μ := IsGaussian.memLp_two_fun_id
  have hs : (∫ x : ℝ, x ^ 2 ∂μ) = 1 := by
    have hc := covarianceBilin_apply (μ := stdGaussian ℝ)
      IsGaussian.memLp_two_fun_id (1 : ℝ) (1 : ℝ)
    rw [covarianceBilin_stdGaussian] at hc
    have hone : innerSL ℝ (1 : ℝ) (1 : ℝ) = 1 := by
      change ⟪(1 : ℝ), (1 : ℝ)⟫_ℝ = 1
      simp
    simpa [μ, integral_id_stdGaussian, pow_two, hone] using hc.symm
  have hv : Var[id; μ] = 1 := by
    rw [variance_eq_integral measurable_id.aemeasurable]
    simpa [μ, integral_id_stdGaussian] using hs
  have hμ : μ = gaussianReal 0 1 := by
    calc
      μ = gaussianReal (∫ x, id x ∂μ) (Var[id; μ]).toNNReal :=
        IsGaussian.eq_gaussianReal μ inferInstance
      _ = gaussianReal 0 1 := by simp [hv, μ, integral_id_stdGaussian]
  have : NullSingletonClass μ := by
    rw [hμ]
    constructor
    intro x
    rw [gaussianReal]
    simp
  have h₁ : Integrable (fun x : ℝ => |x|) μ := by
    simpa only [Real.norm_eq_abs] using (hm.integrable (by norm_num)).norm
  have h₂ : Integrable (fun x : ℝ => x ^ 2) μ := by
    exact (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mp hm
  let f : ℝ → ℝ := fun x => x ^ 2 + 1 - 2 * |x|
  have hf : Integrable f μ :=
    (h₂.add (integrable_const 1)).sub (h₁.const_mul 2)
  have heq (x : ℝ) : f x = (|x| - 1) ^ 2 := by
    dsimp [f]
    nlinarith [sq_abs x]
  have hnonneg (x : ℝ) : 0 ≤ f x := by rw [heq]; positivity
  have hne (a : ℝ) : ∀ᵐ x ∂μ, x ≠ a := by
    rw [ae_iff]
    simp
  have hpos : ∀ᵐ x ∂μ, 0 < f x := by
    filter_upwards [hne 1, hne (-1)] with x hx hy
    rw [heq]
    apply sq_pos_of_ne_zero
    apply sub_ne_zero.mpr
    by_cases h : 0 ≤ x
    · simpa [abs_of_nonneg h] using hx
    · rw [abs_of_neg (lt_of_not_ge h)]
      exact fun he => hy (by linarith)
  have hi : 0 < ∫ x, f x ∂μ := by
    by_contra! h
    have hz : (∫ x, f x ∂μ) = 0 := le_antisymm h (integral_nonneg hnonneg)
    have hfa := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnonneg) hf).mp hz
    have hfalse : ∀ᵐ _ ∂μ, False := by
      filter_upwards [hfa, hpos] with x hx hp
      exact (ne_of_gt hp) hx
    have hμzero : μ = 0 := by simpa using hfalse
    have hu : μ univ = 1 := measure_univ
    rw [hμzero] at hu
    simp at hu
  have heval : (∫ x, f x ∂μ) =
      (∫ x : ℝ, x ^ 2 ∂μ) + (∫ _ : ℝ, (1 : ℝ) ∂μ) -
        2 * (∫ x : ℝ, |x| ∂μ) := by
    calc
      _ = (∫ x : ℝ, x ^ 2 + 1 ∂μ) - (∫ x : ℝ, 2 * |x| ∂μ) :=
        integral_sub (h₂.add (integrable_const 1)) (h₁.const_mul 2)
      _ = _ := by
        have hadd : (∫ x : ℝ, x ^ 2 + 1 ∂μ) =
            (∫ x : ℝ, x ^ 2 ∂μ) + (∫ _ : ℝ, (1 : ℝ) ∂μ) :=
          integral_add h₂ (integrable_const 1)
        rw [hadd, integral_const_mul]
  rw [heval, hs] at hi
  simp at hi
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141191.main) := by
  intro h
  let K : Set ℝ := Metric.closedBall 0 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hA : K ∩ ⋃ i : Fin 1, ((⊤ : Submodule ℝ ℝ) : Set ℝ) = K := by
    apply inter_eq_left.mpr
    intro x hx
    exact mem_iUnion.mpr ⟨0, Submodule.mem_top⟩
  have hzero : (0 : ℝ) ∈ interior K :=
    Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)
  have hneg : ∀ x ∈ K, -x ∈ K := by
    intro x hx
    simpa [K, Metric.mem_closedBall, Real.dist_eq, abs_neg] using hx
  have hKI : K = Icc (-1 : ℝ) 1 := by
    ext x
    simp [K, Metric.mem_closedBall, abs_le]
  have hv : (volume K).toReal ≠ 0 := by
    rw [hKI, Real.volume_Icc]
    norm_num
  specialize h ℝ K 1 (fun _ => ⊤) (by simp) (by decide)
    hK (convex_closedBall _ _) hzero hneg
  dsimp only at h
  rw [hA, div_self hv] at h
  have hs : (fun g : ℝ => sSup ((fun y : ℝ => ⟪g, y⟫_ℝ) '' K)) =
      (fun g : ℝ => |g|) := funext mo_support
  rw [hs] at h
  norm_num [Module.finrank_self] at h
  exact (not_le_of_gt mo_gauss_lt) h
