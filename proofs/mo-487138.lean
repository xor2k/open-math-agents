import OMAStatements.S_mo_487138

/-!
# Proof of MO 487138

We establish all four parts of `OMA.S_mo_487138.main`:
1. Lower semicontinuity of the Schatten 1-norm under Schatten 2-norm convergence on any complex
   Hilbert space.
2. An explicit counterexample on `L²(ℝ^d, ℂ)` showing that a Hilbert-Schmidt limit of trace-class
   operators need not be trace class when the trace norms are unbounded.
3. An explicit counterexample on `L²(ℝ^d, ℂ)` of operators with trace norm `1` converging in
   Hilbert-Schmidt norm to `0`.
4. The corresponding Fatou inequality for `L¹`-convergence in Schatten 2-norm of operator-valued
   random variables.
-/

namespace OMA.Mo487138Proof

open Filter MeasureTheory OMA.S_mo_487138
open scoped BigOperators InnerProductSpace Topology

section BasicNorms

private lemma ofReal_norm_apply_le_schatten2Norm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {v : H} (hv : ‖v‖ = 1) :
    ENNReal.ofReal ‖T v‖ ≤ schatten2Norm T := by
  let e : Fin 1 → H := fun _ => v
  have he : Orthonormal ℂ e :=
    ⟨fun _ => hv, fun i j h => (h (Subsingleton.elim i j)).elim⟩
  have hle : ENNReal.ofReal (‖T v‖ ^ 2) ≤
      ⨆ (n : ℕ) (e : Fin n → H) (_ : Orthonormal ℂ e),
        ∑ i : Fin n, ENNReal.ofReal (‖T (e i)‖ ^ 2) := by
    refine le_iSup_of_le 1 (le_iSup_of_le e (le_iSup_of_le he ?_))
    simp [e]
  have hr := ENNReal.rpow_le_rpow hle (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num),
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)] at hr
  simpa [schatten2Norm] using hr

private lemma schatten1Norm_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    schatten1Norm (0 : H →L[ℂ] H) = 0 := by
  simp [schatten1Norm]

private lemma schatten2Norm_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    schatten2Norm (0 : H →L[ℂ] H) = 0 := by
  simp [schatten2Norm, ENNReal.zero_rpow_of_pos]

private lemma schatten2Norm_neg
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) :
    schatten2Norm (-T) = schatten2Norm T := by
  simp [schatten2Norm]

end BasicNorms

section Part1And4

private lemma part1
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : ℕ → H →L[ℂ] H) (x₀ : H →L[ℂ] H)
    (hx : Tendsto (fun n : ℕ => schatten2Norm (x n - x₀)) atTop (𝓝 0)) :
    schatten1Norm x₀ ≤ liminf (fun n : ℕ => schatten1Norm (x n)) atTop := by
  unfold schatten1Norm
  refine iSup_le fun m => iSup_le fun e => iSup_le fun f => iSup_le fun he => iSup_le fun hf => ?_
  have hterm : ∀ i : Fin m,
      Tendsto (fun n : ℕ => ENNReal.ofReal ‖⟪e i, x n (f i)⟫_ℂ‖) atTop
        (𝓝 (ENNReal.ofReal ‖⟪e i, x₀ (f i)⟫_ℂ‖)) := by
    intro i
    have hle : ∀ n : ℕ, ENNReal.ofReal ‖(x n - x₀) (f i)‖ ≤ schatten2Norm (x n - x₀) :=
      fun n => ofReal_norm_apply_le_schatten2Norm _ (hf.1 i)
    have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal ‖(x n - x₀) (f i)‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hx (fun _ => zero_le) hle
    have hdiff : Tendsto (fun n : ℕ => ‖(x n - x₀) (f i)‖) atTop (𝓝 0) := by
      have h0' := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0
      simp only [Function.comp_def, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_zero]
        at h0'
      exact h0'
    have hbound : ∀ n : ℕ,
        ‖‖⟪e i, x n (f i)⟫_ℂ‖ - ‖⟪e i, x₀ (f i)⟫_ℂ‖‖ ≤ ‖(x n - x₀) (f i)‖ := by
      intro n
      calc ‖‖⟪e i, x n (f i)⟫_ℂ‖ - ‖⟪e i, x₀ (f i)⟫_ℂ‖‖
          = |‖⟪e i, x n (f i)⟫_ℂ‖ - ‖⟪e i, x₀ (f i)⟫_ℂ‖| := Real.norm_eq_abs _
        _ ≤ ‖⟪e i, x n (f i)⟫_ℂ - ⟪e i, x₀ (f i)⟫_ℂ‖ := abs_norm_sub_norm_le _ _
        _ = ‖⟪e i, (x n - x₀) (f i)⟫_ℂ‖ := by
            rw [← inner_sub_right, FunLike.coe_sub, Pi.sub_apply]
        _ ≤ ‖e i‖ * ‖(x n - x₀) (f i)‖ := norm_inner_le_norm _ _
        _ = ‖(x n - x₀) (f i)‖ := by rw [he.1 i, one_mul]
    have hnorm : Tendsto (fun n : ℕ => ‖⟪e i, x n (f i)⟫_ℂ‖) atTop (𝓝 ‖⟪e i, x₀ (f i)⟫_ℂ‖) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hbound hdiff)
    exact ENNReal.tendsto_ofReal hnorm
  have hsum : Tendsto (fun n : ℕ => ∑ i : Fin m, ENNReal.ofReal ‖⟪e i, x n (f i)⟫_ℂ‖) atTop
      (𝓝 (∑ i : Fin m, ENNReal.ofReal ‖⟪e i, x₀ (f i)⟫_ℂ‖)) :=
    tendsto_finsetSum Finset.univ (fun i _ => hterm i)
  rw [← hsum.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
  exact le_iSup_of_le m (le_iSup_of_le e (le_iSup_of_le f (le_iSup_of_le he (le_iSup_of_le hf le_rfl))))

private lemma part4
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → H →L[ℂ] H) (X₀ : Ω → H →L[ℂ] H)
    (h1 : ∀ n : ℕ, AEMeasurable (fun ω : Ω => schatten1Norm (X n ω)) μ)
    (h2 : ∀ n : ℕ, AEMeasurable (fun ω : Ω => schatten2Norm (X n ω - X₀ ω)) μ)
    (ht : Tendsto (fun n : ℕ => ∫⁻ ω : Ω, schatten2Norm (X n ω - X₀ ω) ∂μ) atTop (𝓝 0)) :
    ∫⁻ ω : Ω, schatten1Norm (X₀ ω) ∂μ ≤
      liminf (fun n : ℕ => ∫⁻ ω : Ω, schatten1Norm (X n ω) ∂μ) atTop := by
  set L : ENNReal := liminf (fun n : ℕ => ∫⁻ ω : Ω, schatten1Norm (X n ω) ∂μ) atTop
  by_cases hL : L = ⊤
  · simp [hL]
  have hgeom : ∑' k : ℕ, (2⁻¹ : ENNReal) ^ k ≠ ⊤ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr (by norm_num)
  have hchoice : ∀ k : ℕ, ∃ n : ℕ,
      ∫⁻ ω : Ω, schatten1Norm (X n ω) ∂μ < L + (2⁻¹ : ENNReal) ^ k ∧
      ∫⁻ ω : Ω, schatten2Norm (X n ω - X₀ ω) ∂μ < (2⁻¹ : ENNReal) ^ k := by
    intro k
    have hpos : (0 : ENNReal) < (2⁻¹ : ENNReal) ^ k := ENNReal.pow_pos (by norm_num) k
    have hfreq : ∃ᶠ n in atTop, ∫⁻ ω : Ω, schatten1Norm (X n ω) ∂μ < L + (2⁻¹ : ENNReal) ^ k :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) (ENNReal.lt_add_right hL hpos.ne')
    have hev : ∀ᶠ n in atTop, ∫⁻ ω : Ω, schatten2Norm (X n ω - X₀ ω) ∂μ < (2⁻¹ : ENNReal) ^ k :=
      ht.eventually (gt_mem_nhds hpos)
    exact (hfreq.and_eventually hev).exists
  choose φ hφ1 hφ2 using hchoice
  have htsum_int : ∫⁻ ω : Ω, ∑' k : ℕ, schatten2Norm (X (φ k) ω - X₀ ω) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum (fun k => h2 (φ k))]
    exact ne_top_of_le_ne_top hgeom (ENNReal.tsum_le_tsum fun k => (hφ2 k).le)
  have hae_tsum : ∀ᵐ ω ∂μ, ∑' k : ℕ, schatten2Norm (X (φ k) ω - X₀ ω) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun k => h2 (φ k)) htsum_int
  have hae_le : ∀ᵐ ω ∂μ, schatten1Norm (X₀ ω) ≤
      liminf (fun k : ℕ => schatten1Norm (X (φ k) ω)) atTop := by
    filter_upwards [hae_tsum] with ω hω
    have hω_tendsto : Tendsto (fun k : ℕ => schatten2Norm (X (φ k) ω - X₀ ω)) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
    exact part1 H (fun k => X (φ k) ω) (X₀ ω) hω_tendsto
  calc ∫⁻ ω : Ω, schatten1Norm (X₀ ω) ∂μ
      ≤ ∫⁻ ω : Ω, liminf (fun k : ℕ => schatten1Norm (X (φ k) ω)) atTop ∂μ :=
        lintegral_mono_ae hae_le
    _ ≤ liminf (fun k : ℕ => ∫⁻ ω : Ω, schatten1Norm (X (φ k) ω) ∂μ) atTop :=
        lintegral_liminf_le' (fun k => h1 (φ k))
    _ ≤ liminf (fun k : ℕ => L + (2⁻¹ : ENNReal) ^ k) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k => (hφ1 k).le)
    _ = L := by
        have ht0 : Tendsto (fun k : ℕ => (2⁻¹ : ENNReal) ^ k) atTop (𝓝 0) :=
          ENNReal.tendsto_atTop_zero_of_tsum_ne_top hgeom
        have htL : Tendsto (fun k : ℕ => L + (2⁻¹ : ENNReal) ^ k) atTop (𝓝 L) := by
          simpa using tendsto_const_nhds.add ht0
        exact htL.liminf_eq

end Part1And4

section OrthonormalLp

private lemma exists_orthonormal_Lp (d : ℕ) (hd : 0 < d) :
    ∃ u : ℕ → Lp ℂ 2 (volume : Measure (Fin d → ℝ)), Orthonormal ℂ u := by
  let i₀ : Fin d := ⟨0, hd⟩
  let box : ℕ → Set (Fin d → ℝ) := fun k =>
    Set.univ.pi fun i => if i = i₀ then Set.Ico (k : ℝ) (k + 1 : ℝ) else Set.Ico (0 : ℝ) 1
  have hbox_meas : ∀ k : ℕ, MeasurableSet (box k) := by
    intro k
    refine MeasurableSet.univ_pi fun i => ?_
    split_ifs <;> exact measurableSet_Ico
  have hbox_vol : ∀ k : ℕ, (volume : Measure (Fin d → ℝ)) (box k) = 1 := by
    intro k
    rw [volume_pi, Measure.pi_pi]
    refine Finset.prod_eq_one fun i _ => ?_
    split_ifs with hi
    · rw [Real.volume_Ico]
      simp
    · rw [Real.volume_Ico]
      simp
  have hbox_ne_top : ∀ k : ℕ, (volume : Measure (Fin d → ℝ)) (box k) ≠ ⊤ := by
    intro k
    rw [hbox_vol k]
    exact ENNReal.one_ne_top
  have hbox_disj : ∀ j k : ℕ, j ≠ k → Disjoint (box j) (box k) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro x hxj hxk
    have hj0 := hxj i₀ (Set.mem_univ i₀)
    have hk0 := hxk i₀ (Set.mem_univ i₀)
    dsimp only [box] at hj0 hk0
    rw [if_pos rfl, Set.mem_Ico] at hj0 hk0
    rcases lt_or_gt_of_ne hjk with hlt | hlt
    · have h1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
      linarith
    · have h1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      linarith
  let u : ℕ → Lp ℂ 2 (volume : Measure (Fin d → ℝ)) :=
    fun k => indicatorConstLp 2 (hbox_meas k) (hbox_ne_top k) (1 : ℂ)
  refine ⟨u, ?_, ?_⟩
  · intro k
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [Measure.real, hbox_vol k]
  · intro j k hjk
    rw [L2.inner_indicatorConstLp_indicatorConstLp (hbox_meas j) (hbox_meas k)
      (hbox_ne_top j) (hbox_ne_top k)]
    rw [(hbox_disj j k hjk).inter_eq]
    simp

end OrthonormalLp

section DiagonalOperators

private noncomputable def diagTerm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : ℕ → H) (a : ℕ → ℝ) (v : H) (k : ℕ) : H :=
  ((a k : ℂ) * ⟪u k, v⟫_ℂ) • u k

private lemma norm_diagTerm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : ℕ → H) (hu : Orthonormal ℂ u)
    (a : ℕ → ℝ) (ha_nn : ∀ k, 0 ≤ a k) (v : H) (k : ℕ) :
    ‖diagTerm u a v k‖ = a k * ‖⟪u k, v⟫_ℂ‖ := by
  simp only [diagTerm, norm_smul, hu.1 k, mul_one, Complex.norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (ha_nn k)]

private lemma summable_norm_diagTerm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : ℕ → H) (hu : Orthonormal ℂ u)
    (a : ℕ → ℝ) (ha_nn : ∀ k, 0 ≤ a k) (ha_sq : Summable (fun k => a k ^ 2)) (v : H) :
    Summable (fun k => ‖diagTerm u a v k‖) := by
  have hsum_bound : Summable (fun k => (a k ^ 2 + ‖⟪u k, v⟫_ℂ‖ ^ 2) / 2) :=
    (ha_sq.add (hu.inner_products_summable v)).div_const 2
  refine hsum_bound.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
  rw [norm_diagTerm u hu a ha_nn v k]
  nlinarith [sq_nonneg (a k - ‖⟪u k, v⟫_ℂ‖)]

private lemma summable_diagTerm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : ℕ → H) (hu : Orthonormal ℂ u)
    (a : ℕ → ℝ) (ha_nn : ∀ k, 0 ≤ a k) (ha_sq : Summable (fun k => a k ^ 2)) (v : H) :
    Summable (diagTerm u a v) :=
  (summable_norm_diagTerm u hu a ha_nn ha_sq v).of_norm

private noncomputable def diagFun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u : ℕ → H) (a : ℕ → ℝ) (v : H) : H :=
  ∑' k : ℕ, diagTerm u a v k

private lemma inner_diagFun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : ℕ → H) (hu : Orthonormal ℂ u)
    (a : ℕ → ℝ) (ha_nn : ∀ k, 0 ≤ a k) (ha_sq : Summable (fun k => a k ^ 2))
    (j : ℕ) (v : H) :
    ⟪u j, diagFun u a v⟫_ℂ = (a j : ℂ) * ⟪u j, v⟫_ℂ := by
  unfold diagFun
  change (innerSL ℂ (u j)) (∑' k : ℕ, diagTerm u a v k) = (a j : ℂ) * ⟪u j, v⟫_ℂ
  rw [(innerSL ℂ (u j)).map_tsum (summable_diagTerm u hu a ha_nn ha_sq v)]
  rw [tsum_eq_single j]
  · simp [diagTerm, inner_self_eq_norm_sq_to_K, hu.1 j]
  · intro k hkj
    simp [diagTerm, hu.2 hkj.symm]

private lemma norm_sq_diagFun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : ℕ → H) (hu : Orthonormal ℂ u)
    (a : ℕ → ℝ) (ha_nn : ∀ k, 0 ≤ a k) (ha_sq : Summable (fun k => a k ^ 2))
    (v : H) :
    ‖diagFun u a v‖ ^ 2 = ∑' k : ℕ, a k ^ 2 * ‖⟪u k, v⟫_ℂ‖ ^ 2 := by
  have hs := summable_diagTerm u hu a ha_nn ha_sq v
  have hinner : ⟪diagFun u a v, diagFun u a v⟫_ℂ =
      ∑' k : ℕ, ((a k ^ 2 * ‖⟪u k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    have hself : ⟪diagFun u a v, diagFun u a v⟫_ℂ = star ⟪diagFun u a v, diagFun u a v⟫_ℂ := by
      apply Complex.ext <;> simp
    calc ⟪diagFun u a v, diagFun u a v⟫_ℂ
        = star ⟪diagFun u a v, diagFun u a v⟫_ℂ := hself
      _ = star ((innerSL ℂ (diagFun u a v)) (∑' k : ℕ, diagTerm u a v k)) := rfl
      _ = star (∑' k : ℕ, ⟪diagFun u a v, diagTerm u a v k⟫_ℂ) := by
          rw [(innerSL ℂ (diagFun u a v)).map_tsum hs]
          rfl
      _ = ∑' k : ℕ, star ⟪diagFun u a v, diagTerm u a v k⟫_ℂ := by
          exact Complex.conjCLE.map_tsum
      _ = ∑' k : ℕ, ⟪diagTerm u a v k, diagFun u a v⟫_ℂ := by
          refine tsum_congr fun k => inner_conj_symm _ _
      _ = ∑' k : ℕ, ((a k ^ 2 * ‖⟪u k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          refine tsum_congr fun k => ?_
          simp only [diagTerm, inner_smul_left, inner_diagFun u hu a ha_nn ha_sq k v]
          rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal]
          have hconj : (starRingEnd ℂ) ⟪u k, v⟫_ℂ * ⟪u k, v⟫_ℂ = (‖⟪u k, v⟫_ℂ‖ ^ 2 : ℝ) := by
            rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
          calc ↑(a k) * (starRingEnd ℂ) ⟪u k, v⟫_ℂ * (↑(a k) * ⟪u k, v⟫_ℂ)
              = (↑(a k) * ↑(a k)) * ((starRingEnd ℂ) ⟪u k, v⟫_ℂ * ⟪u k, v⟫_ℂ) := by ring
            _ = (↑(a k) * ↑(a k)) * ↑(‖⟪u k, v⟫_ℂ‖ ^ 2) := by rw [hconj]
            _ = ↑(a k ^ 2 * ‖⟪u k, v⟫_ℂ‖ ^ 2) := by push_cast; ring
  have hre : ‖diagFun u a v‖ ^ 2 = (⟪diagFun u a v, diagFun u a v⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [pow_two]
  rw [hre, hinner]
  have hs_real : Summable (fun k : ℕ => a k ^ 2 * ‖⟪u k, v⟫_ℂ‖ ^ 2) := by
    refine (ha_sq.mul_right (‖v‖ ^ 2)).of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    gcongr
    calc ‖⟪u k, v⟫_ℂ‖ ≤ ‖u k‖ * ‖v‖ := norm_inner_le_norm _ _
      _ = ‖v‖ := by rw [hu.1 k, one_mul]
  have hs_cplx : Summable (fun k : ℕ => ((a k ^ 2 * ‖⟪u k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.summable hs_real
  change Complex.reCLM (∑' k : ℕ, ((a k ^ 2 * ‖⟪u k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) =
    ∑' k : ℕ, a k ^ 2 * ‖⟪u k, v⟫_ℂ‖ ^ 2
  rw [Complex.reCLM.map_tsum hs_cplx]
  simp only [Complex.reCLM_apply, Complex.ofReal_re]

private noncomputable def diagOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : ℕ → H) (hu : Orthonormal ℂ u)
    (a : ℕ → ℝ) (ha_nn : ∀ k, 0 ≤ a k) (ha_sq : Summable (fun k => a k ^ 2)) :
    H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := diagFun u a
      map_add' := fun x y => by
        unfold diagFun
        have hcongr : (fun k => diagTerm u a (x + y) k) =
            (fun k => diagTerm u a x k + diagTerm u a y k) := by
          ext k
          simp [diagTerm, mul_add, add_smul]
        rw [hcongr, (summable_diagTerm u hu a ha_nn ha_sq x).tsum_add
          (summable_diagTerm u hu a ha_nn ha_sq y)]
      map_smul' := fun c x => by
        unfold diagFun
        have hcongr : (fun k => diagTerm u a (c • x) k) =
            (fun k => c • diagTerm u a x k) := by
          ext k
          simp only [diagTerm, inner_smul_right, smul_smul]
          ring_nf
        rw [hcongr, tsum_const_smul'' c]
        rfl }
    (Real.sqrt (∑' k : ℕ, a k ^ 2))
    (fun v => by
      have hsq : ‖diagFun u a v‖ ^ 2 ≤ (Real.sqrt (∑' k : ℕ, a k ^ 2) * ‖v‖) ^ 2 := by
        rw [norm_sq_diagFun u hu a ha_nn ha_sq v, mul_pow,
          Real.sq_sqrt (tsum_nonneg fun k => sq_nonneg _)]
        have hs_real : Summable (fun k : ℕ => a k ^ 2 * ‖⟪u k, v⟫_ℂ‖ ^ 2) := by
          refine (ha_sq.mul_right (‖v‖ ^ 2)).of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
          gcongr
          calc ‖⟪u k, v⟫_ℂ‖ ≤ ‖u k‖ * ‖v‖ := norm_inner_le_norm _ _
            _ = ‖v‖ := by rw [hu.1 k, one_mul]
        calc ∑' k : ℕ, a k ^ 2 * ‖⟪u k, v⟫_ℂ‖ ^ 2
            ≤ ∑' k : ℕ, a k ^ 2 * ‖v‖ ^ 2 := by
              refine Summable.tsum_le_tsum (fun k => ?_) hs_real (ha_sq.mul_right _)
              gcongr
              calc ‖⟪u k, v⟫_ℂ‖ ≤ ‖u k‖ * ‖v‖ := norm_inner_le_norm _ _
                _ = ‖v‖ := by rw [hu.1 k, one_mul]
          _ = (∑' k : ℕ, a k ^ 2) * ‖v‖ ^ 2 := tsum_mul_right
      exact le_of_sq_le_sq hsq (by positivity))

private lemma diagOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : ℕ → H) (hu : Orthonormal ℂ u)
    (a : ℕ → ℝ) (ha_nn : ∀ k, 0 ≤ a k) (ha_sq : Summable (fun k => a k ^ 2)) (v : H) :
    diagOp u hu a ha_nn ha_sq v = diagFun u a v := rfl

private lemma diagOp_apply_basis {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : ℕ → H) (hu : Orthonormal ℂ u)
    (a : ℕ → ℝ) (ha_nn : ∀ k, 0 ≤ a k) (ha_sq : Summable (fun k => a k ^ 2)) (j : ℕ) :
    diagOp u hu a ha_nn ha_sq (u j) = (a j : ℂ) • u j := by
  rw [diagOp_apply, diagFun, tsum_eq_single j]
  · simp [diagTerm, inner_self_eq_norm_sq_to_K, hu.1 j]
  · intro k hkj
    simp [diagTerm, hu.2 hkj]

private lemma schatten2Norm_diagOp_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : ℕ → H) (hu : Orthonormal ℂ u)
    (a : ℕ → ℝ) (ha_nn : ∀ k, 0 ≤ a k) (ha_sq : Summable (fun k => a k ^ 2)) :
    schatten2Norm (diagOp u hu a ha_nn ha_sq) ≤
      (ENNReal.ofReal (∑' k : ℕ, a k ^ 2)) ^ ((1 : ℝ) / 2) := by
  unfold schatten2Norm
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  refine iSup_le fun m => iSup_le fun e => iSup_le fun he => ?_
  have hs_each : ∀ i : Fin m, Summable (fun k : ℕ => a k ^ 2 * ‖⟪u k, e i⟫_ℂ‖ ^ 2) := by
    intro i
    refine (ha_sq.mul_right (‖e i‖ ^ 2)).of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    gcongr
    calc ‖⟪u k, e i⟫_ℂ‖ ≤ ‖u k‖ * ‖e i‖ := norm_inner_le_norm _ _
      _ = ‖e i‖ := by rw [hu.1 k, one_mul]
  have hreal : ∑ i : Fin m, ‖diagOp u hu a ha_nn ha_sq (e i)‖ ^ 2 ≤ ∑' k : ℕ, a k ^ 2 := by
    calc ∑ i : Fin m, ‖diagOp u hu a ha_nn ha_sq (e i)‖ ^ 2
        = ∑ i : Fin m, ∑' k : ℕ, a k ^ 2 * ‖⟪u k, e i⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [diagOp_apply, norm_sq_diagFun u hu a ha_nn ha_sq (e i)]
      _ = ∑' k : ℕ, ∑ i : Fin m, a k ^ 2 * ‖⟪u k, e i⟫_ℂ‖ ^ 2 :=
          (Summable.tsum_finsetSum (fun i _ => hs_each i)).symm
      _ = ∑' k : ℕ, a k ^ 2 * ∑ i : Fin m, ‖⟪e i, u k⟫_ℂ‖ ^ 2 := by
          refine tsum_congr fun k => ?_
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_inner_symm]
      _ ≤ ∑' k : ℕ, a k ^ 2 := by
          have hs_prod : Summable (fun k : ℕ => a k ^ 2 * ∑ i : Fin m, ‖⟪e i, u k⟫_ℂ‖ ^ 2) := by
            refine ha_sq.of_nonneg_of_le
              (fun _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
              (fun k => ?_)
            have hb := he.sum_inner_products_le (u k) (s := Finset.univ)
            rw [hu.1 k, one_pow] at hb
            simpa using mul_le_of_le_one_right (sq_nonneg _) hb
          refine Summable.tsum_le_tsum (fun k => ?_) hs_prod ha_sq
          have hb := he.sum_inner_products_le (u k) (s := Finset.univ)
          rw [hu.1 k, one_pow] at hb
          simpa using mul_le_of_le_one_right (sq_nonneg _) hb
  calc ∑ i : Fin m, ENNReal.ofReal (‖diagOp u hu a ha_nn ha_sq (e i)‖ ^ 2)
      = ENNReal.ofReal (∑ i : Fin m, ‖diagOp u hu a ha_nn ha_sq (e i)‖ ^ 2) :=
        (ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)).symm
    _ ≤ ENNReal.ofReal (∑' k : ℕ, a k ^ 2) := ENNReal.ofReal_le_ofReal hreal

private lemma le_schatten1Norm_diagOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (u : ℕ → H) (hu : Orthonormal ℂ u)
    (a : ℕ → ℝ) (ha_nn : ∀ k, 0 ≤ a k) (ha_sq : Summable (fun k => a k ^ 2)) (N : ℕ) :
    ENNReal.ofReal (∑ i ∈ Finset.range N, a i) ≤ schatten1Norm (diagOp u hu a ha_nn ha_sq) := by
  let e : Fin N → H := fun i => u i.val
  have he : Orthonormal ℂ e := hu.comp Fin.val Fin.val_injective
  refine le_trans ?_ (le_iSup_of_le N (le_iSup_of_le e (le_iSup_of_le e
    (le_iSup_of_le he (le_iSup_of_le he le_rfl)))))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  have hsum : ∑ i : Fin N, ‖⟪e i, diagOp u hu a ha_nn ha_sq (e i)⟫_ℂ‖ =
      ∑ i ∈ Finset.range N, a i := by
    calc ∑ i : Fin N, ‖⟪e i, diagOp u hu a ha_nn ha_sq (e i)⟫_ℂ‖
        = ∑ i : Fin N, a i.val := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [e, diagOp_apply_basis, inner_smul_right, inner_self_eq_norm_sq_to_K,
            hu.1 i.val]
          simp [Real.norm_of_nonneg (ha_nn i.val)]
      _ = ∑ i ∈ Finset.range N, a i := by
          rw [← Fin.sum_univ_eq_sum_range]
  rw [hsum]

private lemma schatten1Norm_diagOp_le_of_support {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (u : ℕ → H) (hu : Orthonormal ℂ u)
    (a : ℕ → ℝ) (ha_nn : ∀ k, 0 ≤ a k) (ha_sq : Summable (fun k => a k ^ 2))
    (N : ℕ) (hsupp : ∀ k, N ≤ k → a k = 0) :
    schatten1Norm (diagOp u hu a ha_nn ha_sq) ≤
      ENNReal.ofReal (∑ k ∈ Finset.range N, a k) := by
  unfold schatten1Norm
  refine iSup_le fun m => iSup_le fun e => iSup_le fun f => iSup_le fun he => iSup_le fun hf => ?_
  have happly : ∀ v : H,
      diagOp u hu a ha_nn ha_sq v = ∑ k ∈ Finset.range N, diagTerm u a v k := by
    intro v
    rw [diagOp_apply, diagFun, tsum_eq_sum]
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    simp [diagTerm, hsupp k hk]
  have hreal : ∑ i : Fin m, ‖⟪e i, diagOp u hu a ha_nn ha_sq (f i)⟫_ℂ‖ ≤
      ∑ k ∈ Finset.range N, a k := by
    calc ∑ i : Fin m, ‖⟪e i, diagOp u hu a ha_nn ha_sq (f i)⟫_ℂ‖
        = ∑ i : Fin m, ‖∑ k ∈ Finset.range N, ((a k : ℂ) * ⟪u k, f i⟫_ℂ) * ⟪e i, u k⟫_ℂ‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [happly (f i), inner_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [diagTerm, inner_smul_right]
      _ ≤ ∑ i : Fin m, ∑ k ∈ Finset.range N, a k * ‖⟪u k, f i⟫_ℂ‖ * ‖⟪e i, u k⟫_ℂ‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          simp only [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_nn k)]
          exact le_rfl
      _ = ∑ k ∈ Finset.range N, a k * ∑ i : Fin m, ‖⟪u k, f i⟫_ℂ‖ * ‖⟪e i, u k⟫_ℂ‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ k ∈ Finset.range N, a k *
            ∑ i : Fin m, ((‖⟪f i, u k⟫_ℂ‖ ^ 2 + ‖⟪e i, u k⟫_ℂ‖ ^ 2) / 2) := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (ha_nn k)
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_inner_symm (u k) (f i)]
          nlinarith [sq_nonneg (‖⟪f i, u k⟫_ℂ‖ - ‖⟪e i, u k⟫_ℂ‖)]
      _ ≤ ∑ k ∈ Finset.range N, a k := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hf_le := hf.sum_inner_products_le (u k) (s := Finset.univ)
          have he_le := he.sum_inner_products_le (u k) (s := Finset.univ)
          rw [hu.1 k, one_pow] at hf_le he_le
          have hsum_le : ∑ i : Fin m, ((‖⟪f i, u k⟫_ℂ‖ ^ 2 + ‖⟪e i, u k⟫_ℂ‖ ^ 2) / 2) ≤ 1 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
            linarith
          exact mul_le_of_le_one_right (ha_nn k) hsum_le
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hreal

end DiagonalOperators

section Parts2And3

private lemma part2 :
    ∀ (d : ℕ), 0 < d →
      let H := Lp ℂ 2 (volume : Measure (Fin d → ℝ))
      ∃ (x : ℕ → H →L[ℂ] H) (x₀ : H →L[ℂ] H),
        (∀ n : ℕ, schatten1Norm (x n) < ⊤) ∧
        schatten2Norm x₀ < ⊤ ∧
        Tendsto (fun n : ℕ => schatten2Norm (x n - x₀)) atTop (𝓝 0) ∧
        schatten1Norm x₀ = ⊤ := by
  intro d hd
  dsimp only
  obtain ⟨u, hu⟩ := exists_orthonormal_Lp d hd
  let a : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k => by positivity
  have ha_sq : Summable (fun k : ℕ => a k ^ 2) := by
    have h0 : Summable (fun k : ℕ => 1 / (k : ℝ) ^ (2 : ℕ)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    have h1 : Summable (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ (2 : ℕ)) :=
      (summable_nat_add_iff 1).mpr h0
    refine h1.congr fun k => ?_
    dsimp only [a]
    rw [one_div, ← inv_pow, one_div]
    push_cast
    rfl
  let aTrunc : ℕ → ℕ → ℝ := fun n k => if k < n then a k else 0
  have haTrunc_nn : ∀ n k : ℕ, 0 ≤ aTrunc n k := fun n k => by
    dsimp [aTrunc]; split_ifs <;> [exact ha_nn k; exact le_rfl]
  have haTrunc_sq : ∀ n : ℕ, Summable (fun k : ℕ => aTrunc n k ^ 2) := fun n =>
    ha_sq.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => by
      dsimp [aTrunc]; split_ifs <;> simp [sq_nonneg])
  let aTail : ℕ → ℕ → ℝ := fun n k => if k < n then 0 else a k
  have haTail_nn : ∀ n k : ℕ, 0 ≤ aTail n k := fun n k => by
    dsimp [aTail]; split_ifs <;> [exact le_rfl; exact ha_nn k]
  have haTail_sq : ∀ n : ℕ, Summable (fun k : ℕ => aTail n k ^ 2) := fun n =>
    ha_sq.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => by
      dsimp [aTail]; split_ifs <;> simp [sq_nonneg])
  let x : ℕ → _ →L[ℂ] _ := fun n => diagOp u hu (aTrunc n) (haTrunc_nn n) (haTrunc_sq n)
  let x₀ := diagOp u hu a ha_nn ha_sq
  refine ⟨x, x₀, ?_, ?_, ?_, ?_⟩
  · intro n
    refine lt_of_le_of_lt
      (schatten1Norm_diagOp_le_of_support u hu (aTrunc n) (haTrunc_nn n) (haTrunc_sq n) n
        (fun k hk => by dsimp only [aTrunc]; rw [if_neg (not_lt.mpr hk)]))
      ENNReal.ofReal_lt_top
  · refine lt_of_le_of_lt (schatten2Norm_diagOp_le u hu a ha_nn ha_sq) ?_
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  · have hdiff : ∀ n : ℕ, x n - x₀ = -diagOp u hu (aTail n) (haTail_nn n) (haTail_sq n) := by
      intro n
      apply ContinuousLinearMap.ext
      intro v
      have hterm_eq : ∀ k : ℕ,
          diagTerm u (aTrunc n) v k - diagTerm u a v k = -diagTerm u (aTail n) v k := by
        intro k
        dsimp [diagTerm, aTrunc, aTail]
        split_ifs <;> simp
      dsimp only [x, x₀]
      simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_neg, Pi.neg_apply,
        diagOp_apply, diagFun]
      rw [← (summable_diagTerm u hu (aTrunc n) (haTrunc_nn n) (haTrunc_sq n) v).tsum_sub
        (summable_diagTerm u hu a ha_nn ha_sq v), ← tsum_neg]
      exact tsum_congr hterm_eq
    have htail_eq : ∀ n : ℕ,
        ∑' k : ℕ, aTail n k ^ 2 = (∑' k : ℕ, a k ^ 2) - ∑ k ∈ Finset.range n, a k ^ 2 := by
      intro n
      have hsplit : ∀ k : ℕ, aTail n k ^ 2 + aTrunc n k ^ 2 = a k ^ 2 := by
        intro k
        dsimp [aTail, aTrunc]
        split_ifs <;> ring
      have hsum_add : (∑' k : ℕ, aTail n k ^ 2) + ∑' k : ℕ, aTrunc n k ^ 2 =
          ∑' k : ℕ, a k ^ 2 := by
        rw [← (haTail_sq n).tsum_add (haTrunc_sq n)]
        exact tsum_congr hsplit
      have htrunc_sum : ∑' k : ℕ, aTrunc n k ^ 2 = ∑ k ∈ Finset.range n, a k ^ 2 := by
        rw [tsum_eq_sum (s := Finset.range n)]
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          dsimp only [aTrunc]
          rw [if_pos hk]
        · intro k hk
          rw [Finset.mem_range, not_lt] at hk
          dsimp only [aTrunc]
          rw [if_neg (not_lt.mpr hk), zero_pow (by norm_num)]
      linarith
    have htail_zero : Tendsto (fun n : ℕ => ∑' k : ℕ, aTail n k ^ 2) atTop (𝓝 0) := by
      simp_rw [htail_eq]
      have ht := ha_sq.hasSum.tendsto_sum_nat
      have hsub := tendsto_const_nhds (x := ∑' k : ℕ, a k ^ 2).sub ht
      simpa only [sub_self] using hsub
    have hrpow_zero :
        Tendsto (fun n : ℕ => (ENNReal.ofReal (∑' k : ℕ, aTail n k ^ 2)) ^ ((1 : ℝ) / 2))
          atTop (𝓝 0) := by
      have h1 := (ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2)).continuousAt.tendsto.comp
        (ENNReal.tendsto_ofReal htail_zero)
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrpow_zero
      (fun _ => zero_le) (fun n => ?_)
    rw [hdiff n, schatten2Norm_neg]
    exact schatten2Norm_diagOp_le u hu (aTail n) (haTail_nn n) (haTail_sq n)
  · refine eq_top_iff.mpr (le_of_forall_lt fun c hc => ?_)
    have hdiv := Real.tendsto_sum_range_one_div_nat_succ_atTop
    have hlt : ∃ N : ℕ, c.toReal < ∑ k ∈ Finset.range N, a k := by
      obtain ⟨N, hN⟩ := (tendsto_atTop.mp hdiv (c.toReal + 1)).exists
      refine ⟨N, ?_⟩
      change c.toReal < ∑ k ∈ Finset.range N, 1 / ((k : ℝ) + 1)
      linarith
    obtain ⟨N, hN⟩ := hlt
    have hc_lt : c < ENNReal.ofReal (∑ k ∈ Finset.range N, a k) := by
      rw [← ENNReal.ofReal_toReal hc.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hN)).mpr hN
    exact lt_of_lt_of_le hc_lt (le_schatten1Norm_diagOp u hu a ha_nn ha_sq N)

private lemma part3 :
    ∀ (d : ℕ), 0 < d →
      let H := Lp ℂ 2 (volume : Measure (Fin d → ℝ))
      ∃ (x : ℕ → H →L[ℂ] H) (x₀ : H →L[ℂ] H),
        (∀ n : ℕ, schatten1Norm (x n) = 1) ∧
        schatten2Norm x₀ < ⊤ ∧
        Tendsto (fun n : ℕ => schatten2Norm (x n - x₀)) atTop (𝓝 0) ∧
        schatten1Norm x₀ = 0 := by
  intro d hd
  dsimp only
  obtain ⟨u, hu⟩ := exists_orthonormal_Lp d hd
  let b : ℕ → ℕ → ℝ := fun n k => if k < n + 1 then 1 / ((n : ℝ) + 1) else 0
  have hb_nn : ∀ n k : ℕ, 0 ≤ b n k := fun n k => by
    dsimp [b]; split_ifs <;> positivity
  have hb_sq : ∀ n : ℕ, Summable (fun k : ℕ => b n k ^ 2) := fun n =>
    summable_of_ne_finset_zero (s := Finset.range (n + 1)) fun k hk => by
      rw [Finset.mem_range, not_lt] at hk
      dsimp only [b]
      rw [if_neg (not_lt.mpr hk), zero_pow (by norm_num)]
  let x : ℕ → _ →L[ℂ] _ := fun n => diagOp u hu (b n) (hb_nn n) (hb_sq n)
  refine ⟨x, 0, ?_, ?_, ?_, schatten1Norm_zero⟩
  · intro n
    have hsum_b : ∑ k ∈ Finset.range (n + 1), b n k = 1 := by
      calc ∑ k ∈ Finset.range (n + 1), b n k
          = ∑ _k ∈ Finset.range (n + 1), (1 / ((n : ℝ) + 1)) := by
            refine Finset.sum_congr rfl fun k hk => ?_
            rw [Finset.mem_range] at hk
            dsimp only [b]
            rw [if_pos hk]
        _ = ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            push_cast
            rfl
        _ = 1 := by field_simp
    refine le_antisymm ?_ ?_
    · calc schatten1Norm (x n)
          ≤ ENNReal.ofReal (∑ k ∈ Finset.range (n + 1), b n k) :=
            schatten1Norm_diagOp_le_of_support u hu (b n) (hb_nn n) (hb_sq n) (n + 1)
              (fun k hk => by dsimp only [b]; rw [if_neg (not_lt.mpr hk)])
        _ = 1 := by rw [hsum_b, ENNReal.ofReal_one]
    · calc (1 : ENNReal)
          = ENNReal.ofReal (∑ k ∈ Finset.range (n + 1), b n k) := by rw [hsum_b, ENNReal.ofReal_one]
        _ ≤ schatten1Norm (x n) :=
            le_schatten1Norm_diagOp u hu (b n) (hb_nn n) (hb_sq n) (n + 1)
  · rw [schatten2Norm_zero]
    exact ENNReal.zero_lt_top
  · have hsum_sq : ∀ n : ℕ, ∑' k : ℕ, b n k ^ 2 = 1 / ((n : ℝ) + 1) := by
      intro n
      rw [tsum_eq_sum (s := Finset.range (n + 1))]
      · calc ∑ k ∈ Finset.range (n + 1), b n k ^ 2
            = ∑ _k ∈ Finset.range (n + 1), (1 / ((n : ℝ) + 1)) ^ 2 := by
              refine Finset.sum_congr rfl fun k hk => ?_
              rw [Finset.mem_range] at hk
              dsimp only [b]
              rw [if_pos hk]
          _ = ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              push_cast
              rfl
          _ = 1 / ((n : ℝ) + 1) := by
              have hne : (n : ℝ) + 1 ≠ 0 := by positivity
              field_simp
      · intro k hk
        rw [Finset.mem_range, not_lt] at hk
        dsimp only [b]
        rw [if_neg (not_lt.mpr hk), zero_pow (by norm_num)]
    have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hrpow_zero :
        Tendsto (fun n : ℕ => (ENNReal.ofReal (∑' k : ℕ, b n k ^ 2)) ^ ((1 : ℝ) / 2))
          atTop (𝓝 0) := by
      simp_rw [hsum_sq]
      have h1 := (ENNReal.continuous_rpow_const (y := (1 : ℝ) / 2)).continuousAt.tendsto.comp
        (ENNReal.tendsto_ofReal hzero)
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos] using h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrpow_zero
      (fun _ => zero_le) (fun n => ?_)
    simpa using schatten2Norm_diagOp_le u hu (b n) (hb_nn n) (hb_sq n)

end Parts2And3

end OMA.Mo487138Proof

theorem OMA.solution : type_of% @OMA.S_mo_487138.main :=
  ⟨OMA.Mo487138Proof.part1, OMA.Mo487138Proof.part2,
   OMA.Mo487138Proof.part3, OMA.Mo487138Proof.part4⟩
