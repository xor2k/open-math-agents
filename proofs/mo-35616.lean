import OMAStatements.S_mo_35616

open OMA.S_mo_35616

namespace OMA.P35616

open MeasureTheory ProbabilityTheory Filter Topology

/-! ### Small deviations of the characteristic function -/

theorem expo_zero {α : ℝ} (hα : 0 < α) (c : ℂ) : expo α c 0 = 0 := by
  simp [expo, Real.zero_rpow hα.ne']

theorem expo_neg {α : ℝ} (c : ℂ) {t : ℝ} (ht : 0 < t) : expo α c (-t) = (starRingEnd ℂ) (expo α c t) := by
  have h : ¬ 0 ≤ -t := by linarith
  rw [expo, expo, if_neg h, if_pos ht.le, neg_neg, map_mul, Complex.conj_ofReal]

theorem expo_cont {α : ℝ} (hα : 0 < α) (c : ℂ) : ContinuousAt (expo α c) 0 := by
  have h1 : Tendsto (fun t : ℝ => |t| ^ α * ‖c‖) (𝓝 0) (𝓝 0) := by
    have h2 : Continuous (fun t : ℝ => |t| ^ α * ‖c‖) :=
      ((continuous_abs).rpow_const (fun _ => Or.inr hα.le)).mul continuous_const
    have h3 := h2.tendsto 0
    simpa [Real.zero_rpow hα.ne'] using h3
  unfold ContinuousAt
  rw [expo_zero hα]
  refine squeeze_zero_norm (fun t => ?_) h1
  unfold expo
  split_ifs with h
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h _), abs_of_nonneg h]
  · have h0 : 0 ≤ -t := by linarith
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg h0 _), abs_of_neg (by linarith), RCLike.norm_conj]

theorem scale_pos {α : ℝ} (hα : 0 < α) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / α)) * a) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h := ((tendsto_rpow_neg_atTop (one_div_pos.2 hα)).comp tendsto_natCast_atTop_atTop).mul_const a
    rw [zero_mul] at h
    exact h
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h : (0 : ℝ) < n := by exact_mod_cast hn
    exact mul_pos (Real.rpow_pos_of_pos h _) ha

theorem scale_rpow {α : ℝ} (hα : 0 < α) {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * ((n : ℝ) ^ (-(1 / α)) * a) ^ α = a ^ α := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.mul_rpow (Real.rpow_nonneg h.le _) ha.le, ← Real.rpow_mul h.le]
  have e : -(1 / α) * α = -1 := by field_simp
  rw [e, Real.rpow_neg_one, ← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]

theorem dev_pos {α : ℝ} {c : ℂ} {μ : Measure ℝ} (hα : 0 < α) (h : Attracted α c μ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => (n : ℂ) * (1 - charFun μ ((n : ℝ) ^ (-(1 / α)) * a))) atTop (𝓝 (expo α c a)) := by
  have h1 := (h.comp (scale_pos hα ha)).const_mul (((a ^ α : ℝ) : ℂ))
  rw [show expo α c a = ((a ^ α : ℝ) : ℂ) * c by rw [expo, if_pos ha.le]]
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h2 := scale_rpow hα ha hn
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : (((n : ℝ) ^ (-(1 / α)) * a) ^ α : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hp _) ha) _).ne'
  have h4 : ((((n : ℝ) ^ (-(1 / α)) * a) ^ α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3
  rw [← h2]
  simp only [Function.comp_apply]
  rw [Complex.ofReal_mul (n : ℝ), Complex.ofReal_natCast]
  field_simp

theorem dev {α : ℝ} {c : ℂ} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hα : 0 < α) (h : Attracted α c μ) (a : ℝ) :
    Tendsto (fun n : ℕ => (n : ℂ) * (1 - charFun μ ((n : ℝ) ^ (-(1 / α)) * a))) atTop (𝓝 (expo α c a)) := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have h1 := dev_pos hα h (neg_pos.2 ha)
    have h2 := (Complex.continuous_conj.tendsto _).comp h1
    rw [← expo_neg c (neg_pos.2 ha), neg_neg] at h2
    refine h2.congr (fun n => ?_)
    simp only [Function.comp_apply]
    rw [map_mul, map_sub, map_one, Complex.conj_natCast, ← charFun_neg, mul_neg, neg_neg]
  · subst ha
    rw [expo_zero hα]
    have e : ∀ n : ℕ, (n : ℂ) * (1 - charFun μ ((n : ℝ) ^ (-(1 / α)) * 0)) = 0 := by
      intro n
      rw [mul_zero, charFun_zero]
      simp
    simp only [e]
    exact tendsto_const_nhds
  · exact dev_pos hα h ha

/-- powers of the characteristic function with exponents proportional to n -/
theorem pow_lim {α : ℝ} {c : ℂ} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hα : 0 < α) (h : Attracted α c μ) (a : ℝ)
    (k : ℕ → ℕ) {τ : ℝ} (hk : Tendsto (fun n => (k n : ℝ) / n) atTop (𝓝 τ)) :
    Tendsto (fun n : ℕ => charFun μ ((n : ℝ) ^ (-(1 / α)) * a) ^ k n) atTop
      (𝓝 (Complex.exp (-((τ : ℂ) * expo α c a)))) := by
  let g : ℕ → ℂ := fun n => charFun μ ((n : ℝ) ^ (-(1 / α)) * a) - 1
  have h1 : Tendsto (fun n : ℕ => (n : ℂ) * g n) atTop (𝓝 (-expo α c a)) := by
    refine (dev hα h a).neg.congr (fun n => ?_)
    simp only [g]
    ring
  have h2 := Complex.tendsto_nat_mul_log_one_add_of_tendsto h1
  have h3 : Tendsto (fun n => (((k n : ℝ) / n : ℝ) : ℂ)) atTop (𝓝 (τ : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp hk
  have h4 := (Complex.continuous_exp.tendsto _).comp (h3.mul h2)
  have h5 : Tendsto g atTop (𝓝 0) := by
    have h6 : Tendsto (fun n : ℕ => ((n : ℂ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    have h7 := h6.mul h1
    rw [zero_mul] at h7
    refine h7.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h8 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [← mul_assoc, inv_mul_cancel₀ h8, one_mul]
  rw [mul_neg] at h4
  refine h4.congr' ?_
  have h9 : ∀ᶠ n in atTop, g n ≠ -1 := h5.eventually_ne (by norm_num)
  filter_upwards [eventually_gt_atTop 0, h9] with n hn hg
  have h8 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h10 : 1 + g n ≠ 0 := by
    intro h11
    apply hg
    linear_combination h11
  have h12 : 1 + g n = charFun μ ((n : ℝ) ^ (-(1 / α)) * a) := by
    simp only [g]
    ring
  simp only [Function.comp_apply]
  rw [← h12]
  have h13 : (((k n : ℝ) / n : ℝ) : ℂ) * ((n : ℂ) * Complex.log (1 + g n)) = (k n : ℂ) * Complex.log (1 + g n) := by
    push_cast
    field_simp
  rw [h13, Complex.exp_nat_mul, Complex.exp_log h10]

/-! ### Independent sums -/

theorem char_sum {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hX : iIndepFun X P) (hL : ∀ i, HasLaw (X i) μ P) (s : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    charFun (P.map (fun ω => ∑ k ∈ s, a k * X k ω)) t = ∏ k ∈ s, charFun μ (a k * t) := by
  have h1 : iIndepFun (fun k ω => a k * X k ω) P := hX.comp (fun k x => a k * x) (fun k => measurable_const_mul (a k))
  have h2 : ∀ k, AEMeasurable (fun ω => a k * X k ω) P := fun k => (hL k).aemeasurable.const_mul (a k)
  rw [(h1.restrict _).charFun_map_fun_finsetSum_eq_prod (X := fun k ω => a k * X k ω) (fun k _ => h2 k), Finset.prod_apply]
  refine Finset.prod_congr rfl (fun k _ => ?_)
  rw [charFun_map_mul_comp (hL k).aemeasurable, (hL k).map_eq]

theorem char_norm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hX : iIndepFun X P) (hL : ∀ i, HasLaw (X i) μ P) (r t : ℝ) (n : ℕ) :
    charFun (P.map (fun ω => r * ∑ k ∈ Finset.range n, X k ω)) t = charFun μ (r * t) ^ n := by
  have h := char_sum hX hL (Finset.range n) (fun _ => r) t
  rw [Finset.prod_const, Finset.card_range] at h
  rw [← h]
  simp only [Finset.mul_sum]

theorem char_lim {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {α : ℝ} {c : ℂ} (hα : 0 < α) (h : Attracted α c μ)
    (hX : iIndepFun X P) (hL : ∀ i, HasLaw (X i) μ P) (t : ℝ) :
    Tendsto (fun n : ℕ => charFun (P.map (fun ω => (n : ℝ) ^ (-(1 / α)) * ∑ k ∈ Finset.range n, X k ω)) t) atTop
      (𝓝 (Complex.exp (-expo α c t))) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / n) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h8 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [div_self h8]
  have h2 := pow_lim hα h t (fun n => n) h1
  rw [Complex.ofReal_one, one_mul] at h2
  exact h2.congr (fun n => (char_norm hX hL _ t n).symm)

theorem sum_meas {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ : Measure ℝ}
    (hL : ∀ i, HasLaw (X i) μ P) (r : ℝ) (n : ℕ) : AEMeasurable (fun ω => r * ∑ k ∈ Finset.range n, X k ω) P :=
  (Finset.aemeasurable_fun_sum _ (fun k _ => (hL k).aemeasurable)).const_mul r

/-- the stable law exists -/
theorem exists_stable {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {c : ℂ} (hα : 0 < α) (h : Attracted α c μ) :
    ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν), ∀ t, charFun ν t = Complex.exp (-expo α c t) := by
  obtain ⟨Ω, _, P, X, -, hL, hX, hP⟩ := exists_iid ℕ μ
  let L : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨P.map (fun ω => (n : ℝ) ^ (-(1 / α)) * ∑ k ∈ Finset.range n, X k ω), Measure.isProbabilityMeasure_map (sum_meas hL _ n)⟩
  have h1 : ∀ t, Tendsto (fun n => charFun (L n : Measure ℝ) t) atTop (𝓝 (Complex.exp (-expo α c t))) :=
    fun t => char_lim hα h hX hL t
  have hc : ContinuousAt (fun t => Complex.exp (-expo α c t)) 0 :=
    Complex.continuous_exp.continuousAt.comp (expo_cont hα c).neg
  have h2 : IsTightMeasureSet (Set.range fun n => (L n : Measure ℝ)) := isTightMeasureSet_of_tendsto_charFun hc h1
  have h3 : IsTightMeasureSet {((ρ : ProbabilityMeasure ℝ) : Measure ℝ) | ρ ∈ Set.range L} := by
    refine h2.subset ?_
    rintro _ ⟨ρ, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  have h4 := isCompact_closure_of_isTightMeasureSet h3
  obtain ⟨ν, -, h5⟩ := h4.exists_mapClusterPt (f := atTop) (u := L)
    (tendsto_principal.2 (Eventually.of_forall fun n => subset_closure ⟨n, rfl⟩))
  obtain ⟨U, hU, h6⟩ := mapClusterPt_iff_ultrafilter.1 h5
  refine ⟨ν, ν.2, fun t => ?_⟩
  have h7 := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 h6 (BoundedContinuousFunction.innerProbChar t)
  simp_rw [← charFun_eq_integral_innerProbChar] at h7
  exact tendsto_nhds_unique h7 ((h1 t).mono_left hU)

/-- a linear combination of block sums is a linear combination of the variables -/
theorem blocks {N : ℕ → ℕ} (hN : Monotone N) (b : ℕ → ℝ) (m : ℕ) :
    ∃ a : ℕ → ℝ, (∀ x : ℕ → ℝ, ∑ j ∈ Finset.range m, b j * ∑ k ∈ Finset.Ico (N j) (N (j + 1)), x k =
        ∑ k ∈ Finset.Ico (N 0) (N m), a k * x k) ∧
      ∀ g : ℝ → ℂ, ∏ k ∈ Finset.Ico (N 0) (N m), g (a k) = ∏ j ∈ Finset.range m, g (b j) ^ (N (j + 1) - N j) := by
  induction m with
  | zero => exact ⟨fun _ => 0, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨a, h1, h2⟩ := ih
    have l1 : ∀ k ∈ Finset.Ico (N 0) (N m), (if k < N m then a k else b m) = a k := fun k hk =>
      if_pos (Finset.mem_Ico.1 hk).2
    have l2 : ∀ k ∈ Finset.Ico (N m) (N (m + 1)), (if k < N m then a k else b m) = b m := fun k hk =>
      if_neg (not_lt.2 (Finset.mem_Ico.1 hk).1)
    refine ⟨fun k => if k < N m then a k else b m, fun x => ?_, fun g => ?_⟩
    · rw [Finset.sum_range_succ, h1, ← Finset.sum_Ico_consecutive _ (hN (Nat.zero_le m)) (hN (Nat.le_succ m)), Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl (fun k hk => by beta_reduce; rw [l1 k hk])
      · exact Finset.sum_congr rfl (fun k hk => by beta_reduce; rw [l2 k hk])
    · rw [Finset.prod_range_succ, ← h2, ← Finset.prod_Ico_consecutive _ (hN (Nat.zero_le m)) (hN (Nat.le_succ m))]
      congr 1
      · exact Finset.prod_congr rfl (fun k hk => by beta_reduce; rw [l1 k hk])
      · have e : ∀ k ∈ Finset.Ico (N m) (N (m + 1)), g (if k < N m then a k else b m) = g (b m) := fun k hk => by
          rw [l2 k hk]
        exact (Finset.prod_congr rfl e).trans (by rw [Finset.prod_const, Nat.card_Ico])

theorem fdd {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {α : ℝ} {c : ℂ} (hα : 0 < α) (h : Attracted α c μ)
    (hX : iIndepFun X P) (hL : ∀ i, HasLaw (X i) μ P) {τ : ℕ → ℝ} (hτ : Monotone τ) (h0 : 0 ≤ τ 0) (θ : ℕ → ℝ) (m : ℕ) :
    Tendsto (fun n : ℕ => ∫ ω, Complex.exp (((∑ j ∈ Finset.range m, θ j * ((n : ℝ) ^ (-(1 / α)) *
        ∑ k ∈ Finset.Ico ⌊τ j * n⌋₊ ⌊τ (j + 1) * n⌋₊, X k ω) : ℝ) : ℂ) * Complex.I) ∂P) atTop
      (𝓝 (∏ j ∈ Finset.range m, Complex.exp (-(((τ (j + 1) - τ j : ℝ) : ℂ) * expo α c (θ j))))) := by
  have hpos : ∀ j, 0 ≤ τ j := fun j => h0.trans (hτ (Nat.zero_le j))
  have hN : ∀ n : ℕ, Monotone fun j => ⌊τ j * n⌋₊ := fun n i j hij =>
    Nat.floor_mono (mul_le_mul_of_nonneg_right (hτ hij) (Nat.cast_nonneg n))
  have key : ∀ n : ℕ, ∫ ω, Complex.exp (((∑ j ∈ Finset.range m, θ j * ((n : ℝ) ^ (-(1 / α)) *
        ∑ k ∈ Finset.Ico ⌊τ j * n⌋₊ ⌊τ (j + 1) * n⌋₊, X k ω) : ℝ) : ℂ) * Complex.I) ∂P =
      ∏ j ∈ Finset.range m, charFun μ ((n : ℝ) ^ (-(1 / α)) * θ j) ^ (⌊τ (j + 1) * n⌋₊ - ⌊τ j * n⌋₊) := by
    intro n
    obtain ⟨a, h1, h2⟩ := blocks (hN n) (fun j => (n : ℝ) ^ (-(1 / α)) * θ j) m
    have h3 := char_sum hX hL (Finset.Ico ⌊τ 0 * n⌋₊ ⌊τ m * n⌋₊) a 1
    simp only [mul_one] at h3
    rw [h2 (charFun μ)] at h3
    rw [← h3, charFun_apply_real, integral_map]
    · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      have h4 := h1 (fun k => X k ω)
      beta_reduce at h4 ⊢
      rw [← h4]
      congr 2
      rw [Complex.ofReal_one, one_mul]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    · exact Finset.aemeasurable_fun_sum _ (fun k _ => (hL k).aemeasurable.const_mul (a k))
    · exact Continuous.aestronglyMeasurable (by fun_prop)
  simp only [key]
  refine tendsto_finsetProd _ (fun j _ => ?_)
  refine pow_lim hα h (θ j) (fun n => ⌊τ (j + 1) * n⌋₊ - ⌊τ j * n⌋₊) ?_
  have h5 := ((tendsto_nat_floor_mul_div_atTop (hpos (j + 1))).comp (tendsto_natCast_atTop_atTop (R := ℝ))).sub
    ((tendsto_nat_floor_mul_div_atTop (hpos j)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine h5.congr (fun n => ?_)
  simp only [Function.comp_apply]
  rw [Nat.cast_sub (hN n (Nat.le_succ j)), sub_div]

/-! ### Infinite moments -/

theorem no_mean {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {c : ℂ} (h : Attracted α c μ) (h1 : α < 1)
    (hi : Integrable id μ) : c = 0 := by
  have h2 : ContDiff ℝ 1 (charFun μ) := by
    have h3 : MemLp id ((1 : ℕ) : ENNReal) μ := by
      rw [Nat.cast_one]
      exact memLp_one_iff_integrable.2 hi
    exact_mod_cast contDiff_charFun h3
  have h4 := ((h2.differentiable one_ne_zero).differentiableAt (x := 0)).hasDerivAt.tendsto_slope_zero
  have h5 := h4.mono_left (nhdsWithin_mono (0 : ℝ) (fun x (hx : 0 < x) => hx.ne'))
  have h6 : Tendsto (fun t : ℝ => ((t ^ (1 - α) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have h7 : Tendsto (fun t : ℝ => t ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
      have h8 := (Real.continuousAt_rpow_const (0 : ℝ) (1 - α) (Or.inr (by linarith))).tendsto
      rw [Real.zero_rpow (by linarith)] at h8
      exact h8.mono_left nhdsWithin_le_nhds
    have h9 := (Complex.continuous_ofReal.tendsto _).comp h7
    rw [Complex.ofReal_zero] at h9
    exact h9
  have h10 := (h5.mul h6).neg
  rw [mul_zero, neg_zero] at h10
  refine tendsto_nhds_unique h (h10.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  have e0 : charFun μ 0 = 1 := by
    rw [charFun_zero]
    simp
  rw [zero_add, e0, Real.rpow_sub ht0, Real.rpow_one]
  have e1 : ((t ^ α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos ht0 α).ne'
  have e2 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  rw [Complex.real_smul]
  push_cast
  field_simp
  ring

theorem no_var {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℝ} {c : ℂ} (h : Attracted α c μ) (h1 : α < 2)
    (hi : MemLp id 2 μ) : c.re = 0 := by
  have hs : Integrable (fun x : ℝ => x ^ 2) μ := hi.integrable_sq
  have hre := (Complex.continuous_re.tendsto _).comp h
  have hint : ∀ t : ℝ, Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) μ := by
    intro t
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (Eventually.of_forall fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hcos : ∀ t : ℝ, (charFun μ t).re = ∫ x, Real.cos (t * x) ∂μ := by
    intro t
    rw [charFun_apply_real]
    have h2 := integral_re (hint t)
    simp only [RCLike.re_eq_complex_re] at h2
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hcosi : ∀ t : ℝ, Integrable (fun x : ℝ => Real.cos (t * x)) μ := by
    intro t
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (Eventually.of_forall fun x => ?_)
    exact Real.abs_cos_le_one _
  have hlow : ∀ t : ℝ, 0 ≤ 1 - (charFun μ t).re := by
    intro t
    have h2 : ∫ x, Real.cos (t * x) ∂μ ≤ ∫ _x, (1 : ℝ) ∂μ :=
      integral_mono (hcosi t) (integrable_const _) (fun x => Real.cos_le_one _)
    rw [integral_const, probReal_univ, one_smul] at h2
    rw [hcos]
    linarith
  have hup : ∀ t : ℝ, 1 - (charFun μ t).re ≤ t ^ 2 * ((∫ x, x ^ 2 ∂μ) / 2) := by
    intro t
    have h2 : ∫ x, (1 - t ^ 2 / 2 * x ^ 2) ∂μ ≤ ∫ x, Real.cos (t * x) ∂μ := by
      refine integral_mono ((integrable_const _).sub (hs.const_mul _)) (hcosi t) (fun x => ?_)
      have h3 := Real.one_sub_sq_div_two_le_cos (x := t * x)
      simp only
      calc 1 - t ^ 2 / 2 * x ^ 2 = 1 - (t * x) ^ 2 / 2 := by ring
        _ ≤ _ := h3
    rw [integral_sub (integrable_const _) (hs.const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul] at h2
    rw [hcos]
    linarith
  have h6 : Tendsto (fun t : ℝ => t ^ (2 - α) * ((∫ x, x ^ 2 ∂μ) / 2)) (𝓝[>] 0) (𝓝 0) := by
    have h8 := (Real.continuousAt_rpow_const (0 : ℝ) (2 - α) (Or.inr (by linarith))).tendsto
    rw [Real.zero_rpow (by linarith)] at h8
    have h9 := (h8.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul_const ((∫ x, x ^ 2 ∂μ) / 2)
    rw [zero_mul] at h9
    exact h9
  have hval : ∀ t : ℝ, ((1 - charFun μ t) / ((t ^ α : ℝ) : ℂ)).re = (1 - (charFun μ t).re) / t ^ α := by
    intro t
    rw [Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]
  refine tendsto_nhds_unique hre (squeeze_zero' ?_ ?_ h6)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    simp only [Function.comp_apply]
    rw [hval]
    exact div_nonneg (hlow t) (Real.rpow_pos_of_pos ht0 α).le
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0 : ℝ) < t := ht
    have hp := Real.rpow_pos_of_pos ht0 α
    simp only [Function.comp_apply]
    rw [hval, div_le_iff₀ hp]
    refine (hup t).trans_eq ?_
    have e : t ^ (2 - α) * t ^ α = t ^ 2 := by
      rw [← Real.rpow_add ht0, sub_add_cancel]
      exact Real.rpow_natCast t 2
    calc t ^ 2 * ((∫ x, x ^ 2 ∂μ) / 2) = (t ^ (2 - α) * t ^ α) * ((∫ x, x ^ 2 ∂μ) / 2) := by rw [e]
      _ = _ := by ring

/-! ### The law of Sibuya -/

/-- the probability of a value larger than n -/
noncomputable def tail (α : ℝ) (n : ℕ) : ℝ := ∏ j ∈ Finset.range n, (1 - α / (j + 1))

/-- the probability of the value n + 1 -/
noncomputable def mass (α : ℝ) (n : ℕ) : ℝ := tail α n * (α / (n + 1))

theorem factor_nonneg {α : ℝ} (h1 : α < 1) (j : ℕ) : 0 ≤ 1 - α / (j + 1) := by
  have h : (0 : ℝ) < j + 1 := by positivity
  have h2 : α / (j + 1) ≤ 1 := by
    rw [div_le_one h]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  linarith

theorem tail_nonneg {α : ℝ} (h1 : α < 1) (n : ℕ) : 0 ≤ tail α n :=
  Finset.prod_nonneg (fun j _ => factor_nonneg h1 j)

theorem mass_nonneg {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (n : ℕ) : 0 ≤ mass α n :=
  mul_nonneg (tail_nonneg h1 n) (by positivity)

theorem tail_succ (α : ℝ) (n : ℕ) : tail α (n + 1) = tail α n * (1 - α / (n + 1)) := Finset.prod_range_succ _ _

theorem mass_eq (α : ℝ) (n : ℕ) : mass α n = tail α n - tail α (n + 1) := by
  rw [tail_succ, mass]
  ring

theorem tail_lim {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : Tendsto (tail α) atTop (𝓝 0) := by
  have h2 : ∀ n, tail α n ≤ Real.exp (-(α * ∑ i ∈ Finset.range n, (1 / (i + 1) : ℝ))) := by
    intro n
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun j _ => factor_nonneg h1 j) (fun j _ => ?_)
    have h3 := Real.add_one_le_exp (-(α * (1 / ((j : ℝ) + 1))))
    calc 1 - α / ((j : ℝ) + 1) = -(α * (1 / ((j : ℝ) + 1))) + 1 := by ring
      _ ≤ _ := h3
  have h4 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop h0)
  exact squeeze_zero (tail_nonneg h1) h2 h4

theorem mass_sum {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : HasSum (mass α) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (mass_nonneg h0 h1)]
  have h2 : ∀ n, ∑ i ∈ Finset.range n, mass α i = 1 - tail α n := by
    intro n
    simp only [mass_eq]
    rw [Finset.sum_range_sub']
    simp [tail]
  simp only [h2]
  have h3 := (tail_lim h0 h1).const_sub 1
  rw [sub_zero] at h3
  exact h3

theorem choose_step (a : ℂ) (n : ℕ) : ((n : ℂ) + 1) * Ring.choose a (n + 1) = Ring.choose a n * (a - n) := by
  have h := Ring.choose_smul_choose a (Nat.le_succ n)
  rw [Nat.succ_eq_add_one, Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right, nsmul_eq_mul] at h
  push_cast at h
  exact h

theorem choose_mass (α : ℝ) (n : ℕ) : Ring.choose (α : ℂ) (n + 1) * (-1) ^ (n + 1) = -((mass α n : ℝ) : ℂ) := by
  induction n with
  | zero =>
    rw [zero_add, Ring.choose_one_right]
    simp [mass, tail]
  | succ n ih =>
    have h := choose_step (α : ℂ) (n + 1)
    have e1 : ((n : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    have e2 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have e3 : ((mass α (n + 1) : ℝ) : ℂ) * ((n : ℂ) + 1 + 1) = ((mass α n : ℝ) : ℂ) * ((n : ℂ) + 1 - α) := by
      rw [mass, mass, tail_succ]
      push_cast
      field_simp
    apply mul_left_cancel₀ e1
    push_cast at h
    have h2 : ((n : ℂ) + 1 + 1) * (Ring.choose (α : ℂ) (n + 1 + 1) * (-1) ^ (n + 1 + 1)) =
        (Ring.choose (α : ℂ) (n + 1) * (-1) ^ (n + 1)) * (-(α - (n + 1))) := by
      rw [pow_succ (-1 : ℂ) (n + 1)]
      linear_combination (-(-1 : ℂ) ^ (n + 1)) * h
    rw [h2, ih]
    linear_combination e3

theorem pgf_ball (α : ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => ((mass α n : ℝ) : ℂ) * z ^ (n + 1)) (1 - (1 - z) ^ (α : ℂ)) := by
  have h1 := (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (α : ℂ))).hasSum (y := -z) (by
    rw [Metric.mem_eball, edist_zero_right, enorm_neg]
    rw [← ofReal_norm]
    exact ENNReal.ofReal_lt_one.2 hz)
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul, zero_add] at h1
  rw [← hasSum_nat_add_iff' 1] at h1
  simp only [Finset.range_one, Finset.sum_singleton, Ring.choose_zero_right, pow_zero, mul_one] at h1
  have h2 := h1.neg
  have e1 : (fun n : ℕ => -(Ring.choose (α : ℂ) (n + 1) * (-z) ^ (n + 1))) =
      fun n : ℕ => ((mass α n : ℝ) : ℂ) * z ^ (n + 1) := by
    funext n
    have h3 := choose_mass α n
    rw [neg_pow z (n + 1)]
    linear_combination (-z ^ (n + 1)) * h3
  have e2 : -((1 + -z) ^ (α : ℂ) - 1) = 1 - (1 - z) ^ (α : ℂ) := by
    rw [← sub_eq_add_neg]
    ring
  rw [e1, e2] at h2
  exact h2

theorem pgf {α : ℝ} (h0 : 0 < α) (h1 : α < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∑' n : ℕ, ((mass α n : ℝ) : ℂ) * z ^ (n + 1) = 1 - (1 - z) ^ (α : ℂ) := by
  have e1 : Set.EqOn (fun z : ℂ => ∑' n : ℕ, ((mass α n : ℝ) : ℂ) * z ^ (n + 1)) (fun z => 1 - (1 - z) ^ (α : ℂ))
      (Metric.ball 0 1) := by
    intro w hw
    exact (pgf_ball α (by simpa using hw)).tsum_eq
  have c1 : ContinuousOn (fun z : ℂ => ∑' n : ℕ, ((mass α n : ℝ) : ℂ) * z ^ (n + 1)) (Metric.closedBall 0 1) := by
    refine continuousOn_tsum (fun n => by fun_prop) (mass_sum h0 h1).summable (fun n w hw => ?_)
    have hw1 : ‖w‖ ≤ 1 := by simpa using hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mass_nonneg h0 h1 n), norm_pow]
    exact mul_le_of_le_one_right (mass_nonneg h0 h1 n) (pow_le_one₀ (norm_nonneg _) hw1)
  have c2 : ContinuousOn (fun z : ℂ => 1 - (1 - z) ^ (α : ℂ)) (Metric.closedBall 0 1) := by
    intro w hw
    have hw1 : ‖w‖ ≤ 1 := by simpa using hw
    have hw2 : 0 ≤ (1 - w).re := by
      have := (Complex.re_le_norm w).trans hw1
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have h3 : ContinuousAt (fun x : ℂ => x ^ (α : ℂ)) (1 - w) :=
      Complex.continuousAt_cpow_const_of_re_pos (Or.inl hw2) (by simpa using h0)
    have h4 : ContinuousAt (fun z : ℂ => 1 - z) w := by fun_prop
    exact (continuousAt_const.sub (ContinuousAt.comp (f := fun z : ℂ => 1 - z) h3 h4)).continuousWithinAt
  have h5 := e1.of_subset_closure c1 c2 Metric.ball_subset_closedBall (by rw [closure_ball _ one_ne_zero])
  exact h5 (by simpa using hz)

/-- the law of Sibuya with parameter α on the positive integers -/
noncomputable def sib (α : ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ => ENNReal.ofReal (mass α n) • Measure.dirac ((n + 1 : ℕ) : ℝ)

theorem sib_prob {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : IsProbabilityMeasure (sib α) := by
  constructor
  rw [sib, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (mass_nonneg h0 h1) (mass_sum h0 h1).summable, (mass_sum h0 h1).tsum_eq,
    ENNReal.ofReal_one]

theorem sib_supp (α : ℝ) : sib α (Set.range fun n : ℕ => ((n + 1 : ℕ) : ℝ))ᶜ = 0 := by
  have hm : MeasurableSet (Set.range fun n : ℕ => ((n + 1 : ℕ) : ℝ))ᶜ := (Set.countable_range _).measurableSet.compl
  rw [sib, Measure.sum_apply _ hm, ENNReal.tsum_eq_zero]
  intro n
  rw [Measure.smul_apply, Measure.dirac_apply' _ hm, Set.indicator_of_notMem, smul_zero]
  exact fun h => h ⟨n, rfl⟩

theorem sib_char {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (t : ℝ) :
    charFun (sib α) t = 1 - (1 - Complex.exp (t * Complex.I)) ^ (α : ℂ) := by
  have hP := sib_prob h0 h1
  have hi : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) (sib α) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 (Eventually.of_forall fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h2 := hasSum_integral_measure hi
  rw [← pgf h0 h1 (z := Complex.exp (t * Complex.I)) (by rw [Complex.norm_exp_ofReal_mul_I]), charFun_apply_real]
  refine h2.tsum_eq.symm.trans (tsum_congr fun n => ?_)
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (mass_nonneg h0 h1 n), Complex.real_smul,
    ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem sib_attr {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    Attracted α (Complex.exp (-((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I)) (sib α) := by
  let w : ℝ → ℂ := fun t => (t⁻¹ : ℝ) • (1 - Complex.exp (t * Complex.I))
  have hw : Tendsto w (𝓝[>] 0) (𝓝 (-Complex.I)) := by
    have d1 : HasDerivAt (fun t : ℝ => 1 - Complex.exp (t * Complex.I)) (-Complex.I) 0 := by
      have d2 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) (1 * Complex.I) 0 :=
        (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
      have d3 := (d2.cexp).const_sub 1
      simpa using d3
    have d4 := d1.tendsto_slope_zero.mono_left (nhdsWithin_mono (0 : ℝ) (fun x (hx : 0 < x) => hx.ne'))
    refine d4.congr (fun t => ?_)
    simp [w]
  have hI : (-Complex.I) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    simp
  have h2 := (continuousAt_cpow_const (b := (α : ℂ)) hI).tendsto.comp hw
  have e : (-Complex.I) ^ (α : ℂ) = Complex.exp (-((Real.pi * α / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.2 Complex.I_ne_zero), Complex.log_neg_I]
    congr 1
    push_cast
    ring
  rw [e] at h2
  refine h2.congr' ?_
  have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), w t ≠ 0 := hw.eventually_ne (neg_ne_zero.2 Complex.I_ne_zero)
  filter_upwards [self_mem_nhdsWithin, h3] with t ht hwt
  have ht0 : (0 : ℝ) < t := ht
  have e2 : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  have e3 : 1 - Complex.exp (t * Complex.I) = (t : ℂ) * w t := by
    simp only [w]
    rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ e2, one_mul]
  have e4 : ((t ^ α : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos ht0 α).ne'
  simp only [Function.comp_apply]
  rw [sib_char h0 h1, sub_sub_cancel, e3, eq_div_iff e4, Complex.ofReal_cpow ht0.le,
    Complex.cpow_def_of_ne_zero hwt, Complex.cpow_def_of_ne_zero e2, Complex.cpow_def_of_ne_zero (mul_ne_zero e2 hwt),
    Complex.log_ofReal_mul ht0 hwt, ← Complex.exp_add, ← Complex.ofReal_log ht0.le]
  congr 1
  ring

end OMA.P35616

open MeasureTheory ProbabilityTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_35616.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α c μ _ hα h
    obtain ⟨ν, hν, h1⟩ := OMA.P35616.exists_stable hα h
    refine ⟨ν, hν, h1, ?_⟩
    intro Ω _ P _ X hX hL
    refine ⟨?_, fun τ hτ h0 θ m => OMA.P35616.fdd hα h hX hL hτ h0 θ m⟩
    refine ⟨fun n => OMA.P35616.sum_meas hL _ n, aemeasurable_id, ?_⟩
    refine ProbabilityMeasure.tendsto_iff_tendsto_charFun.2 (fun t => ?_)
    have h2 := OMA.P35616.char_lim hα h hX hL t
    rw [← h1] at h2
    simpa only [ProbabilityMeasure.coe_mk, Measure.map_id] using h2
  · intro α c μ _ h
    exact ⟨fun h1 hc hi => hc (OMA.P35616.no_mean h h1 hi), fun h1 hc hi => hc (OMA.P35616.no_var h h1 hi)⟩
  · intro α h0 h1
    exact ⟨OMA.P35616.sib α, OMA.P35616.sib_prob h0 h1, OMA.P35616.sib_supp α, OMA.P35616.sib_attr h0 h1⟩
