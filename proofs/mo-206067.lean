import OMAStatements.S_mo_206067

/-!
# Proof: Almost-everywhere initial convergence of heat kernels

We prove that any family of measurable nonnegative kernels satisfying a Gaussian
upper bound and converging in total mass to `1` almost everywhere converges back to
the initial `L^2` function `f` almost everywhere as `t → 0+`.

At any Lebesgue point of the zero-extension of `f` where the kernel mass tends to `1`,
we split `∫ K(t,x,y) f(y) dμ(y) - f(x)` into `∫ K(t,x,y) (f(y) - f(x)) dμ(y)` plus
`f(x) (∫ K(t,x,y) dμ(y) - 1)`. For a given tolerance `η > 0`, we choose a small radius
`δ > 0` on which the `L^1`-oscillation averages of `f - f(x)` are small, then split
the domain into the ball `closedBall x δ` (covered by the core `closedBall x (√t)` and
dyadic annuli `2^k √t < ‖x - y‖ ≤ 2^(k+1) √t`) and its complement. On the dyadic
annuli, the Gaussian decay beats the volume factor `2^(d(k+1))` summably in `k`; on the
complement, the Gaussian tail yields a factor `O(√t)`.
-/

namespace Mo206067Proof

open Filter MeasureTheory
open scoped Topology

private lemma dyadic_exp_bound (d : ℕ) {c : ℝ} (hc : 0 < c) (k : ℕ) :
    (2 : ℝ) ^ (d * (k + 1)) * Real.exp (-(((2 : ℝ) ^ k) ^ 2) / c) ≤
      ((2 : ℝ) ^ d * c ^ (d + 1) * ((d + 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h2k_ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  let u : ℝ := ((2 : ℝ) ^ k) ^ 2 / c
  have hu_nonneg : 0 ≤ u := by dsimp [u]; positivity
  have hpow_le : ((2 : ℝ) ^ k / c) ^ (d + 1) / ((d + 1).factorial : ℝ) ≤ Real.exp u := by
    have h1 : (2 : ℝ) ^ k / c ≤ u := by
      dsimp [u]
      refine div_le_div_of_nonneg_right ?_ hc.le
      nlinarith
    have h2 : ((2 : ℝ) ^ k / c) ^ (d + 1) ≤ u ^ (d + 1) :=
      pow_le_pow_left₀ (by positivity) h1 (d + 1)
    have h3 : ((2 : ℝ) ^ k / c) ^ (d + 1) / ((d + 1).factorial : ℝ) ≤
        u ^ (d + 1) / ((d + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    exact le_trans h3 (Real.pow_div_factorial_le_exp u hu_nonneg (d + 1))
  have hexp_inv : Real.exp (-(((2 : ℝ) ^ k) ^ 2) / c) = (Real.exp u)⁻¹ := by
    dsimp [u]
    rw [← Real.exp_neg]
    congr 1
    ring
  have hpos_exp : 0 < Real.exp u := Real.exp_pos u
  have hpos_lhs : 0 < ((2 : ℝ) ^ k / c) ^ (d + 1) / ((d + 1).factorial : ℝ) := by positivity
  have hexp_le : (Real.exp u)⁻¹ ≤ (((2 : ℝ) ^ k / c) ^ (d + 1) / ((d + 1).factorial : ℝ))⁻¹ :=
    (inv_le_inv₀ hpos_exp hpos_lhs).mpr hpow_le
  have hinv_eq : (((2 : ℝ) ^ k / c) ^ (d + 1) / ((d + 1).factorial : ℝ))⁻¹ =
      (c ^ (d + 1) * ((d + 1).factorial : ℝ)) / ((2 : ℝ) ^ k) ^ (d + 1) := by
    rw [div_pow]
    field_simp
  have hpow_split : (2 : ℝ) ^ (d * (k + 1)) =
      (2 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d := by
    rw [mul_add, mul_one, pow_add, mul_comm d k, pow_mul, mul_comm ((2 : ℝ) ^ d)]
  calc (2 : ℝ) ^ (d * (k + 1)) * Real.exp (-(((2 : ℝ) ^ k) ^ 2) / c)
      = (2 : ℝ) ^ (d * (k + 1)) * (Real.exp u)⁻¹ := by rw [hexp_inv]
    _ ≤ (2 : ℝ) ^ (d * (k + 1)) *
          ((c ^ (d + 1) * ((d + 1).factorial : ℝ)) / ((2 : ℝ) ^ k) ^ (d + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hinv_eq]
        exact hexp_le
    _ = ((2 : ℝ) ^ d * c ^ (d + 1) * ((d + 1).factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
        rw [hpow_split, one_div, inv_pow]
        field_simp
        ring

private lemma sum_half_pow_le_two (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
  have h : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h N]
  have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ N := by positivity
  linarith

private lemma rpow_half_eq_sqrt_pow {t : ℝ} (ht : 0 ≤ t) (d : ℕ) :
    Real.rpow t ((d : ℝ) / 2) = (Real.sqrt t) ^ d := by
  have hs : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  have h2 : (Real.sqrt t) ^ (2 : ℕ) = Real.rpow (Real.sqrt t) (2 : ℝ) :=
    (Real.rpow_natCast (Real.sqrt t) 2).symm
  calc Real.rpow t ((d : ℝ) / 2)
      = Real.rpow (Real.sqrt t ^ (2 : ℕ)) ((d : ℝ) / 2) := by rw [Real.sq_sqrt ht]
    _ = Real.rpow (Real.rpow (Real.sqrt t) (2 : ℝ)) ((d : ℝ) / 2) := by rw [h2]
    _ = Real.rpow (Real.sqrt t) ((2 : ℝ) * ((d : ℝ) / 2)) :=
        (Real.rpow_mul hs (2 : ℝ) ((d : ℝ) / 2)).symm
    _ = Real.rpow (Real.sqrt t) (d : ℝ) := by
        congr 1; ring
    _ = (Real.sqrt t) ^ d := Real.rpow_natCast _ _

private lemma far_kernel_bound {d : ℕ} (hd : 0 < d) {c δ t : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (ht : 0 < t) (ht1 : t ≤ 1) :
    (1 / Real.rpow t ((d : ℝ) / 2)) * Real.exp (-(δ ^ 2) / (c * t)) ≤
      (d.factorial : ℝ) * (c / δ ^ 2) ^ d * Real.sqrt t := by
  let s : ℝ := Real.sqrt t
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
  have hs_le : s ≤ 1 := Real.sqrt_le_one.mpr ht1
  have hs_sq : s ^ 2 = t := Real.sq_sqrt ht.le
  have hrpow : Real.rpow t ((d : ℝ) / 2) = s ^ d := rpow_half_eq_sqrt_pow ht.le d
  let u : ℝ := δ ^ 2 / (c * t)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hpow_le : u ^ d / (d.factorial : ℝ) ≤ Real.exp u :=
    Real.pow_div_factorial_le_exp u hu_pos.le d
  have hexp_inv : Real.exp (-(δ ^ 2) / (c * t)) = (Real.exp u)⁻¹ := by
    dsimp [u]
    rw [← Real.exp_neg]
    congr 1
    ring
  have hpos_lhs : 0 < u ^ d / (d.factorial : ℝ) := by positivity
  have hexp_le : (Real.exp u)⁻¹ ≤ (u ^ d / (d.factorial : ℝ))⁻¹ :=
    (inv_le_inv₀ (Real.exp_pos u) hpos_lhs).mpr hpow_le
  have hinv_eq : (u ^ d / (d.factorial : ℝ))⁻¹ =
      (d.factorial : ℝ) * (c / δ ^ 2) ^ d * s ^ (2 * d) := by
    dsimp [u]
    rw [← hs_sq, div_pow, inv_div, mul_pow, div_pow, ← pow_mul, mul_comm 2 d]
    field_simp
    ring
  have hsd_le : s ^ d ≤ s := by
    calc s ^ d ≤ s ^ 1 := pow_le_pow_of_le_one hs_pos.le hs_le hd
      _ = s := pow_one s
  calc (1 / Real.rpow t ((d : ℝ) / 2)) * Real.exp (-(δ ^ 2) / (c * t))
      = (1 / s ^ d) * (Real.exp u)⁻¹ := by rw [hrpow, hexp_inv]
    _ ≤ (1 / s ^ d) * ((d.factorial : ℝ) * (c / δ ^ 2) ^ d * s ^ (2 * d)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hinv_eq]
        exact hexp_le
    _ = (d.factorial : ℝ) * (c / δ ^ 2) ^ d * s ^ d := by
        have : s ^ (2 * d) = s ^ d * s ^ d := by rw [two_mul, pow_add]
        rw [this]
        field_simp
    _ ≤ (d.factorial : ℝ) * (c / δ ^ 2) ^ d * s := by
        refine mul_le_mul_of_nonneg_left hsd_le (by positivity)

private lemma closedBall_subset_dyadic_union {X : Type*} [PseudoMetricSpace X] (x : X)
    {s δ : ℝ} (_hs : 0 < s) (N : ℕ) (hN : δ ≤ (2 : ℝ) ^ (N + 1) * s) :
    Metric.closedBall x δ ⊆
      Metric.closedBall x s ∪
        ⋃ k ∈ Finset.range (N + 1),
          ((Metric.closedBall x ((2 : ℝ) ^ (k + 1) * s) \ Metric.closedBall x ((2 : ℝ) ^ k * s)) ∩
            Metric.closedBall x δ) := by
  have hgen : ∀ M : ℕ, ∀ y : X, dist y x ≤ (2 : ℝ) ^ M * s → dist y x ≤ δ →
      y ∈ Metric.closedBall x s ∪
        ⋃ k ∈ Finset.range M,
          ((Metric.closedBall x ((2 : ℝ) ^ (k + 1) * s) \ Metric.closedBall x ((2 : ℝ) ^ k * s)) ∩
            Metric.closedBall x δ) := by
    intro M
    induction M with
    | zero =>
      intro y hy _
      left
      simpa [Metric.mem_closedBall] using hy
    | succ M ih =>
      intro y hy hyδ
      by_cases hle : dist y x ≤ (2 : ℝ) ^ M * s
      · rcases ih y hle hyδ with h1 | h2
        · exact Or.inl h1
        · right
          simp only [Set.mem_iUnion, exists_prop] at h2 ⊢
          rcases h2 with ⟨k, hk, hmem⟩
          exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)), hmem⟩
      · right
        simp only [Set.mem_iUnion, exists_prop]
        refine ⟨M, Finset.mem_range.mpr (Nat.lt_succ_self M), ?_⟩
        exact ⟨⟨by simpa [Metric.mem_closedBall] using hy,
          by simpa [Metric.mem_closedBall] using hle⟩,
          by simpa [Metric.mem_closedBall] using hyδ⟩
  intro y hy
  have hyδ : dist y x ≤ δ := Metric.mem_closedBall.mp hy
  exact hgen (N + 1) y (le_trans hyδ hN) hyδ

private lemma setIntegral_union_le_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh_int : Integrable h μ) (hh_nn : ∀ᵐ y ∂μ, 0 ≤ h y)
    {A B : Set α} (_hA : MeasurableSet A) (hB : MeasurableSet B) :
    ∫ y in A ∪ B, h y ∂μ ≤ (∫ y in A, h y ∂μ) + ∫ y in B, h y ∂μ := by
  have h1 : A ∪ B = A ∪ (B \ A) := by simp
  rw [h1, setIntegral_union (disjoint_sdiff_self_right) (hB.diff _hA)
    hh_int.integrableOn hh_int.integrableOn]
  exact add_le_add (le_refl _)
    (setIntegral_mono_set hh_int.integrableOn (ae_restrict_of_ae hh_nn)
      (Set.sdiff_subset.eventuallyLE))

private lemma setIntegral_biUnion_le_of_nonneg {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh_int : Integrable h μ) (hh_nn : ∀ᵐ y ∂μ, 0 ≤ h y)
    {ι : Type*} (s : Finset ι) (T : ι → Set α) (hT : ∀ k, MeasurableSet (T k)) :
    ∫ y in ⋃ k ∈ s, T k, h y ∂μ ≤ ∑ k ∈ s, ∫ y in T k, h y ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    have hU : MeasurableSet (⋃ k ∈ s, T k) := Finset.measurableSet_biUnion s fun k _ => hT k
    have hle := setIntegral_union_le_of_nonneg hh_int hh_nn (hT a) hU
    exact le_trans hle (add_le_add (le_refl _) ih)

private lemma exists_nat_pow_two_ge (x : ℝ) : ∃ N : ℕ, x ≤ (2 : ℝ) ^ (N + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  refine ⟨n, le_trans hn.le ?_⟩
  have hnat : n ≤ 2 ^ (n + 1) := by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
    omega
  exact_mod_cast hnat

private lemma lebesgue_point_ball_bound {d : ℕ} (_hd : 0 < d)
    {Ω : Set (OMA.S_mo_206067.Point d)} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {f : OMA.S_mo_206067.Point d → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    ∀ᵐ x ∂(volume.restrict Ω),
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ r : ℝ, 0 < r → r ≤ δ →
          ∫ y in Metric.closedBall x r, |f y - f x| ∂(volume.restrict Ω) ≤ ε * r ^ d := by
  let μ : Measure (OMA.S_mo_206067.Point d) := volume.restrict Ω
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    change volume.restrict Ω Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hΩ_bdd.measure_lt_top⟩
  have hf_int : Integrable f μ := hf.integrable one_le_two
  let g : OMA.S_mo_206067.Point d → ℝ := Ω.indicator f
  have hg_int : Integrable g volume := (integrable_indicator_iff hΩ_open.measurableSet).mpr hf_int
  have hleb := IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub volume hg_int.locallyIntegrable 1
  have hxΩ_ae : ∀ᵐ x ∂μ, x ∈ Ω := ae_restrict_mem hΩ_open.measurableSet
  filter_upwards [ae_restrict_of_ae hleb, hxΩ_ae] with x hx_leb hxΩ
  have hω_pos : 0 < (volume : Measure (OMA.S_mo_206067.Point d)).real (Metric.ball 0 1) := by
    have hne : (Metric.ball (0 : OMA.S_mo_206067.Point d) 1).Nonempty :=
      ⟨0, Metric.mem_ball_self zero_lt_one⟩
    have hpos : 0 < (volume : Measure (OMA.S_mo_206067.Point d)) (Metric.ball 0 1) :=
      Metric.isOpen_ball.measure_pos volume hne
    have hfin : (volume : Measure (OMA.S_mo_206067.Point d)) (Metric.ball 0 1) < ⊤ :=
      Metric.isBounded_ball.measure_lt_top
    rw [measureReal_def]
    exact ENNReal.toReal_pos hpos.ne' hfin.ne
  let ω : ℝ := (volume : Measure (OMA.S_mo_206067.Point d)).real (Metric.ball 0 1)
  have hfinrank : Module.finrank ℝ (OMA.S_mo_206067.Point d) = d := by
    simp
  have htend : Tendsto (fun r : ℝ => ⨍ y in Metric.closedBall x r, ‖g y - g x‖ ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine hx_leb (fun _ : ℝ => x) id tendsto_id ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [one_mul, Metric.mem_closedBall, dist_self]
    exact le_of_lt hr
  intro ε hε
  have hεω : 0 < ε / ω := div_pos hε hω_pos
  have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      ⨍ y in Metric.closedBall x r, ‖g y - g x‖ ∂volume < ε / ω :=
    (tendsto_order.mp htend).2 (ε / ω) hεω
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ', hδ'_pos, hδ'_lt⟩
  refine ⟨δ' / 2, by linarith, fun r hr_pos hr_le => ?_⟩
  have hr_dist : dist r 0 < δ' := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    linarith
  have havg_lt : ⨍ y in Metric.closedBall x r, ‖g y - g x‖ ∂volume < ε / ω :=
    hδ'_lt hr_dist hr_pos
  have hvol_eq : (volume : Measure (OMA.S_mo_206067.Point d)).real (Metric.closedBall x r) =
      r ^ d * ω := by
    rw [Measure.addHaar_real_closedBall volume x hr_pos.le, hfinrank]
  have hvol_pos : 0 < (volume : Measure (OMA.S_mo_206067.Point d)).real (Metric.closedBall x r) := by
    rw [hvol_eq]
    exact mul_pos (pow_pos hr_pos d) hω_pos
  have hg_int_sub : IntegrableOn (fun y => ‖g y - g x‖) (Metric.closedBall x r) volume := by
    have hconst : IntegrableOn (fun _ : OMA.S_mo_206067.Point d => g x)
        (Metric.closedBall x r) volume := by
      have : Fact ((volume : Measure (OMA.S_mo_206067.Point d)) (Metric.closedBall x r) < ⊤) :=
        ⟨Metric.isBounded_closedBall.measure_lt_top⟩
      exact (integrable_const (g x) :
        Integrable _ (volume.restrict (Metric.closedBall x r)))
    exact (hg_int.integrableOn.sub hconst).norm
  have hint_g_ball : ∫ y in Metric.closedBall x r, ‖g y - g x‖ ∂volume ≤ ε * r ^ d := by
    have hset_avg := setAverage_eq (μ := volume) (fun y => ‖g y - g x‖) (Metric.closedBall x r)
    have hint_eq : ∫ y in Metric.closedBall x r, ‖g y - g x‖ ∂volume =
        ((volume : Measure (OMA.S_mo_206067.Point d)).real (Metric.closedBall x r)) *
          ⨍ y in Metric.closedBall x r, ‖g y - g x‖ ∂volume := by
      rw [hset_avg, smul_eq_mul, mul_inv_cancel_left₀ hvol_pos.ne']
    rw [hint_eq, hvol_eq]
    calc (r ^ d * ω) * ⨍ y in Metric.closedBall x r, ‖g y - g x‖ ∂volume
        ≤ (r ^ d * ω) * (ε / ω) := by
          refine mul_le_mul_of_nonneg_left havg_lt.le (by positivity)
      _ = ε * r ^ d * (ω / ω) := by ring
      _ = ε * r ^ d := by rw [div_self hω_pos.ne', mul_one]
  have hint_f_le : ∫ y in Metric.closedBall x r, |f y - f x| ∂μ ≤
      ∫ y in Metric.closedBall x r, ‖g y - g x‖ ∂volume := by
    have hres : μ.restrict (Metric.closedBall x r) =
        volume.restrict (Metric.closedBall x r ∩ Ω) := by
      dsimp [μ]
      rw [Measure.restrict_restrict measurableSet_closedBall]
    have hcongr : ∫ y in Metric.closedBall x r, |f y - f x| ∂μ =
        ∫ y in Metric.closedBall x r ∩ Ω, ‖g y - g x‖ ∂volume := by
      rw [hres]
      refine setIntegral_congr_fun (measurableSet_closedBall.inter hΩ_open.measurableSet) ?_
      intro y hy
      simp only [g, Set.indicator_of_mem hy.2, Set.indicator_of_mem hxΩ, Real.norm_eq_abs]
    rw [hcongr]
    refine setIntegral_mono_set hg_int_sub ?_ (Set.inter_subset_left.eventuallyLE)
    exact Filter.Eventually.of_forall fun y => norm_nonneg _
  exact le_trans hint_f_le hint_g_ball

theorem solution : type_of% @OMA.S_mo_206067.main := by
  intro d Ω hd hΩ_open hΩ_bdd μ K C c hC hc hKm hK_bound hK_mass f hf
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    change volume.restrict Ω Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hΩ_bdd.measure_lt_top⟩
  have hf_int : Integrable f μ := hf.integrable one_le_two
  have hxΩ_ae : ∀ᵐ x ∂μ, x ∈ Ω := ae_restrict_mem hΩ_open.measurableSet
  have hleb := lebesgue_point_ball_bound hd hΩ_open hΩ_bdd hf
  filter_upwards [hleb, hK_mass, hxΩ_ae] with x hx_leb hx_mass hxΩ
  have h_sub_int : Integrable (fun y => f y - f x) μ := hf_int.sub (integrable_const (f x))
  have h_abs_int : Integrable (fun y => |f y - f x|) μ := h_sub_int.abs
  have hK_int : ∀ t : ℝ, 0 < t → t ≤ 1 → Integrable (K t x) μ := by
    intro t ht ht1
    refine Integrable.mono' (integrable_const (C / Real.rpow t ((d : ℝ) / 2)))
      (hKm t x ht hxΩ).aestronglyMeasurable ?_
    filter_upwards [hxΩ_ae] with y hyΩ
    have hb := hK_bound t x y ht ht1 hxΩ hyΩ
    rw [Real.norm_of_nonneg hb.1]
    have hexp1 : Real.exp (-‖x - y‖ ^ 2 / (c * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    calc K t x y ≤ C / Real.rpow t ((d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (c * t)) := hb.2
      _ ≤ C / Real.rpow t ((d : ℝ) / 2) * 1 := by
          refine mul_le_mul_of_nonneg_left hexp1 (div_nonneg hC.le (Real.rpow_nonneg ht.le _))
      _ = C / Real.rpow t ((d : ℝ) / 2) := mul_one _
  have hKf_int : ∀ t : ℝ, 0 < t → t ≤ 1 → Integrable (fun y => K t x y * f y) μ := by
    intro t ht ht1
    refine Integrable.mono' (hf_int.norm.const_mul (C / Real.rpow t ((d : ℝ) / 2)))
      ((hKm t x ht hxΩ).aestronglyMeasurable.mul hf_int.aestronglyMeasurable) ?_
    filter_upwards [hxΩ_ae] with y hyΩ
    have hb := hK_bound t x y ht ht1 hxΩ hyΩ
    have hexp1 : Real.exp (-‖x - y‖ ^ 2 / (c * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
    have hKle : K t x y ≤ C / Real.rpow t ((d : ℝ) / 2) := by
      have hmul := mul_le_mul_of_nonneg_left hexp1
        (div_nonneg hC.le (Real.rpow_nonneg ht.le ((d : ℝ) / 2)))
      rw [mul_one] at hmul
      exact le_trans hb.2 hmul
    calc ‖K t x y * f y‖ = K t x y * ‖f y‖ := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1, Real.norm_eq_abs]
      _ ≤ (C / Real.rpow t ((d : ℝ) / 2)) * ‖f y‖ :=
          mul_le_mul_of_nonneg_right hKle (norm_nonneg _)
  have hKdiff_int : ∀ t : ℝ, 0 < t → t ≤ 1 →
      Integrable (fun y => K t x y * (f y - f x)) μ := by
    intro t ht ht1
    have heq : (fun y => K t x y * (f y - f x)) = fun y => K t x y * f y - f x • K t x y := by
      funext y; simp [smul_eq_mul]; ring
    rw [heq]
    exact (hKf_int t ht ht1).sub ((hK_int t ht ht1).smul (f x))
  have hKabs_int : ∀ t : ℝ, 0 < t → t ≤ 1 →
      Integrable (fun y => K t x y * |f y - f x|) μ := by
    intro t ht ht1
    refine (hKdiff_int t ht ht1).abs.congr ?_
    filter_upwards [hxΩ_ae] with y hyΩ
    have hb := hK_bound t x y ht ht1 hxΩ hyΩ
    rw [abs_mul, abs_of_nonneg hb.1]
  have hK_diff_tendsto : Tendsto (fun t => ∫ y, K t x y * (f y - f x) ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    let M_dyad : ℝ := (2 : ℝ) ^ d * c ^ (d + 1) * ((d + 1).factorial : ℝ)
    let B_const : ℝ := 1 + 2 * M_dyad
    have hB_pos : 0 < B_const := by dsimp [B_const, M_dyad]; positivity
    let ε : ℝ := η / (4 * C * B_const)
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    rcases hx_leb ε hε_pos with ⟨δ, hδ_pos, hδ_bound⟩
    let I_tot : ℝ := ∫ y, |f y - f x| ∂μ
    have hI_nonneg : 0 ≤ I_tot := integral_nonneg fun _ => abs_nonneg _
    let M_far : ℝ := C * (d.factorial : ℝ) * (c / δ ^ 2) ^ d * I_tot
    have hM_nonneg : 0 ≤ M_far := by dsimp [M_far]; positivity
    let t₀ : ℝ := min 1 (min (δ ^ 2) ((η / (4 * (1 + M_far))) ^ 2))
    have ht₀_pos : 0 < t₀ := by dsimp [t₀]; positivity
    refine ⟨t₀, ht₀_pos, fun {t} ht_mem ht_dist => ?_⟩
    have ht_pos : 0 < t := ht_mem
    have ht_lt : t < t₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
      exact ht_dist
    have ht1 : t ≤ 1 := le_trans ht_lt.le (min_le_left _ _)
    have ht_δ : t ≤ δ ^ 2 := le_trans ht_lt.le (le_trans (min_le_right _ _) (min_le_left _ _))
    have ht_eta : t < (η / (4 * (1 + M_far))) ^ 2 :=
      lt_of_lt_of_le ht_lt (le_trans (min_le_right _ _) (min_le_right _ _))
    let s : ℝ := Real.sqrt t
    have hs_pos : 0 < s := Real.sqrt_pos.mpr ht_pos
    have hs_sq : s ^ 2 = t := Real.sq_sqrt ht_pos.le
    have hs_le_δ : s ≤ δ := by
      calc s ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt ht_δ
        _ = δ := Real.sqrt_sq hδ_pos.le
    have hs_lt_eta : s < η / (4 * (1 + M_far)) := by
      calc s < Real.sqrt ((η / (4 * (1 + M_far))) ^ 2) := Real.sqrt_lt_sqrt ht_pos.le ht_eta
        _ = η / (4 * (1 + M_far)) := Real.sqrt_sq (by positivity)
    have hnorm_le : ‖∫ y, K t x y * (f y - f x) ∂μ‖ ≤ ∫ y, K t x y * |f y - f x| ∂μ := by
      calc ‖∫ y, K t x y * (f y - f x) ∂μ‖
          ≤ ∫ y, ‖K t x y * (f y - f x)‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ y, K t x y * |f y - f x| ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hxΩ_ae] with y hyΩ
            have hb := hK_bound t x y ht_pos ht1 hxΩ hyΩ
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hb.1]
    have hint_split : ∫ y, K t x y * |f y - f x| ∂μ =
        (∫ y in Metric.closedBall x δ, K t x y * |f y - f x| ∂μ) +
          (∫ y in (Metric.closedBall x δ)ᶜ, K t x y * |f y - f x| ∂μ) :=
      (integral_add_compl measurableSet_closedBall (hKabs_int t ht_pos ht1)).symm
    obtain ⟨N, hN_raw⟩ := exists_nat_pow_two_ge (δ / s)
    have hN : δ ≤ (2 : ℝ) ^ (N + 1) * s := (div_le_iff₀ hs_pos).mp hN_raw
    let ann : ℕ → Set (OMA.S_mo_206067.Point d) := fun k =>
      (Metric.closedBall x ((2 : ℝ) ^ (k + 1) * s) \ Metric.closedBall x ((2 : ℝ) ^ k * s)) ∩
        Metric.closedBall x δ
    have hann_meas : ∀ k, MeasurableSet (ann k) := fun k =>
      (measurableSet_closedBall.diff measurableSet_closedBall).inter measurableSet_closedBall
    have hcov : Metric.closedBall x δ ⊆
        Metric.closedBall x s ∪ ⋃ k ∈ Finset.range (N + 1), ann k :=
      closedBall_subset_dyadic_union x hs_pos N hN
    have hKabs_nn : ∀ᵐ y ∂μ, 0 ≤ K t x y * |f y - f x| := by
      filter_upwards [hxΩ_ae] with y hyΩ
      exact mul_nonneg (hK_bound t x y ht_pos ht1 hxΩ hyΩ).1 (abs_nonneg _)
    have hnear_cov : ∫ y in Metric.closedBall x δ, K t x y * |f y - f x| ∂μ ≤
        (∫ y in Metric.closedBall x s, K t x y * |f y - f x| ∂μ) +
          ∑ k ∈ Finset.range (N + 1), ∫ y in ann k, K t x y * |f y - f x| ∂μ := by
      have hsub := setIntegral_mono_set (hKabs_int t ht_pos ht1).integrableOn
        (ae_restrict_of_ae hKabs_nn) hcov.eventuallyLE
      have hunion := setIntegral_union_le_of_nonneg (hKabs_int t ht_pos ht1) hKabs_nn
        (A := Metric.closedBall x s) (B := ⋃ k ∈ Finset.range (N + 1), ann k)
        measurableSet_closedBall (Finset.measurableSet_biUnion (Finset.range (N + 1)) fun k _ => hann_meas k)
      have hbiUnion := setIntegral_biUnion_le_of_nonneg (hKabs_int t ht_pos ht1) hKabs_nn
        (Finset.range (N + 1)) ann hann_meas
      linarith
    have hcore_le : ∫ y in Metric.closedBall x s, K t x y * |f y - f x| ∂μ ≤ C * ε := by
      have hrpow : Real.rpow t ((d : ℝ) / 2) = s ^ d := rpow_half_eq_sqrt_pow ht_pos.le d
      have hpt : ∫ y in Metric.closedBall x s, K t x y * |f y - f x| ∂μ ≤
          ∫ y in Metric.closedBall x s, (C / s ^ d) * |f y - f x| ∂μ := by
        refine integral_mono_ae (hKabs_int t ht_pos ht1).integrableOn
          ((h_abs_int.integrableOn).const_mul _) ?_
        filter_upwards [ae_restrict_of_ae hxΩ_ae] with y hyΩ
        have hb := hK_bound t x y ht_pos ht1 hxΩ hyΩ
        have hexp1 : Real.exp (-‖x - y‖ ^ 2 / (c * t)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
        have hKle : K t x y ≤ C / s ^ d := by
          calc K t x y ≤ C / Real.rpow t ((d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (c * t)) := hb.2
            _ ≤ C / s ^ d * 1 := by
                rw [hrpow]
                exact mul_le_mul_of_nonneg_left hexp1 (by positivity)
            _ = C / s ^ d := mul_one _
        exact mul_le_mul_of_nonneg_right hKle (abs_nonneg _)
      rw [integral_const_mul] at hpt
      have hball := hδ_bound s hs_pos hs_le_δ
      calc ∫ y in Metric.closedBall x s, K t x y * |f y - f x| ∂μ
          ≤ (C / s ^ d) * ∫ y in Metric.closedBall x s, |f y - f x| ∂μ := hpt
        _ ≤ (C / s ^ d) * (ε * s ^ d) :=
            mul_le_mul_of_nonneg_left hball (by positivity)
        _ = C * ε := by
            have hs_pow_pos : 0 < s ^ d := pow_pos hs_pos d
            field_simp [hs_pow_pos.ne']
    have hann_le : ∀ k : ℕ, ∫ y in ann k, K t x y * |f y - f x| ∂μ ≤
        C * ε * M_dyad * (1 / 2 : ℝ) ^ k := by
      intro k
      have hrpow : Real.rpow t ((d : ℝ) / 2) = s ^ d := rpow_half_eq_sqrt_pow ht_pos.le d
      let B_k : ℝ := (C / s ^ d) * Real.exp (-(((2 : ℝ) ^ k) ^ 2) / c)
      have hB_k_nn : 0 ≤ B_k := by dsimp [B_k]; positivity
      have hpt : ∫ y in ann k, K t x y * |f y - f x| ∂μ ≤
          ∫ y in ann k, B_k * |f y - f x| ∂μ := by
        refine integral_mono_ae (hKabs_int t ht_pos ht1).integrableOn
          ((h_abs_int.integrableOn).const_mul _) ?_
        have hae_ann : ∀ᵐ y ∂(μ.restrict (ann k)), y ∈ ann k :=
          ae_restrict_mem (hann_meas k)
        filter_upwards [ae_restrict_of_ae hxΩ_ae, hae_ann] with y hyΩ hyann
        have hgt : (2 : ℝ) ^ k * s < ‖x - y‖ := by
          have hnot : y ∉ Metric.closedBall x ((2 : ℝ) ^ k * s) := hyann.1.2
          rw [Metric.mem_closedBall, not_le, dist_comm, dist_eq_norm] at hnot
          exact hnot
        have hsq_le : ((2 : ℝ) ^ k * s) ^ 2 ≤ ‖x - y‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hgt.le 2
        have hexp_le : Real.exp (-‖x - y‖ ^ 2 / (c * t)) ≤
            Real.exp (-(((2 : ℝ) ^ k) ^ 2) / c) := by
          apply Real.exp_le_exp.mpr
          have h1 : -‖x - y‖ ^ 2 / (c * t) ≤ -(((2 : ℝ) ^ k * s) ^ 2) / (c * t) :=
            div_le_div_of_nonneg_right (neg_le_neg hsq_le) (by positivity)
          have h2 : -(((2 : ℝ) ^ k * s) ^ 2) / (c * t) = -(((2 : ℝ) ^ k) ^ 2) / c := by
            rw [mul_pow, hs_sq]
            field_simp [ht_pos.ne']
          linarith
        have hb := hK_bound t x y ht_pos ht1 hxΩ hyΩ
        have hKle : K t x y ≤ B_k := by
          calc K t x y ≤ C / Real.rpow t ((d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (c * t)) := hb.2
            _ ≤ (C / s ^ d) * Real.exp (-(((2 : ℝ) ^ k) ^ 2) / c) := by
                rw [hrpow]
                exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
        exact mul_le_mul_of_nonneg_right hKle (abs_nonneg _)
      rw [integral_const_mul] at hpt
      let r_k : ℝ := min δ ((2 : ℝ) ^ (k + 1) * s)
      have hrk_pos : 0 < r_k := lt_min hδ_pos (by positivity)
      have hrk_le_δ : r_k ≤ δ := min_le_left _ _
      have hrk_le_pow : r_k ≤ (2 : ℝ) ^ (k + 1) * s := min_le_right _ _
      have hann_sub : ann k ⊆ Metric.closedBall x r_k := by
        intro y hy
        rw [Metric.mem_closedBall]
        exact le_min (Metric.mem_closedBall.mp hy.2) (Metric.mem_closedBall.mp hy.1.1)
      have hint_ann_le : ∫ y in ann k, |f y - f x| ∂μ ≤
          ∫ y in Metric.closedBall x r_k, |f y - f x| ∂μ :=
        setIntegral_mono_set h_abs_int.integrableOn
          (ae_restrict_of_ae (Filter.Eventually.of_forall fun _ => abs_nonneg _))
          hann_sub.eventuallyLE
      have hball_k : ∫ y in Metric.closedBall x r_k, |f y - f x| ∂μ ≤
          ε * (2 : ℝ) ^ (d * (k + 1)) * s ^ d := by
        have hb := hδ_bound r_k hrk_pos hrk_le_δ
        have hpow_rk : r_k ^ d ≤ ((2 : ℝ) ^ (k + 1) * s) ^ d :=
          pow_le_pow_left₀ hrk_pos.le hrk_le_pow d
        have hpow_eq : ((2 : ℝ) ^ (k + 1) * s) ^ d = (2 : ℝ) ^ (d * (k + 1)) * s ^ d := by
          rw [mul_pow, ← pow_mul, mul_comm (k + 1) d]
        calc ∫ y in Metric.closedBall x r_k, |f y - f x| ∂μ
            ≤ ε * r_k ^ d := hb
          _ ≤ ε * ((2 : ℝ) ^ (k + 1) * s) ^ d :=
              mul_le_mul_of_nonneg_left hpow_rk hε_pos.le
          _ = ε * (2 : ℝ) ^ (d * (k + 1)) * s ^ d := by rw [hpow_eq]; ring
      have hdyad := dyadic_exp_bound d hc k
      calc ∫ y in ann k, K t x y * |f y - f x| ∂μ
          ≤ B_k * ∫ y in ann k, |f y - f x| ∂μ := hpt
        _ ≤ B_k * (ε * (2 : ℝ) ^ (d * (k + 1)) * s ^ d) :=
            mul_le_mul_of_nonneg_left (le_trans hint_ann_le hball_k) hB_k_nn
        _ = C * ε * ((2 : ℝ) ^ (d * (k + 1)) * Real.exp (-(((2 : ℝ) ^ k) ^ 2) / c)) := by
            dsimp [B_k]
            have hs_pow_pos : 0 < s ^ d := pow_pos hs_pos d
            field_simp [hs_pow_pos.ne']
        _ ≤ C * ε * (M_dyad * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hdyad (by positivity)
        _ = C * ε * M_dyad * (1 / 2 : ℝ) ^ k := by ring
    have hnear_le : ∫ y in Metric.closedBall x δ, K t x y * |f y - f x| ∂μ ≤ η / 4 := by
      have hsum_le : ∑ k ∈ Finset.range (N + 1), ∫ y in ann k, K t x y * |f y - f x| ∂μ ≤
          C * ε * M_dyad * 2 := by
        calc ∑ k ∈ Finset.range (N + 1), ∫ y in ann k, K t x y * |f y - f x| ∂μ
            ≤ ∑ k ∈ Finset.range (N + 1), (C * ε * M_dyad * (1 / 2 : ℝ) ^ k) :=
              Finset.sum_le_sum fun k _ => hann_le k
          _ = (C * ε * M_dyad) * ∑ k ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ k := by
              rw [Finset.mul_sum]
          _ ≤ (C * ε * M_dyad) * 2 :=
              mul_le_mul_of_nonneg_left (sum_half_pow_le_two (N + 1)) (by positivity)
          _ = C * ε * M_dyad * 2 := by ring
      have htot : ∫ y in Metric.closedBall x δ, K t x y * |f y - f x| ∂μ ≤
          C * ε * B_const := by
        calc ∫ y in Metric.closedBall x δ, K t x y * |f y - f x| ∂μ
            ≤ (∫ y in Metric.closedBall x s, K t x y * |f y - f x| ∂μ) +
                ∑ k ∈ Finset.range (N + 1), ∫ y in ann k, K t x y * |f y - f x| ∂μ := hnear_cov
          _ ≤ C * ε + C * ε * M_dyad * 2 := add_le_add hcore_le hsum_le
          _ = C * ε * B_const := by dsimp [B_const]; ring
      have hCεB : C * ε * B_const = η / 4 := by
        dsimp [ε]
        field_simp [hC.ne', hB_pos.ne']
      linarith
    have hfar_le : ∫ y in (Metric.closedBall x δ)ᶜ, K t x y * |f y - f x| ∂μ < η / 4 := by
      let B_far : ℝ := C * (d.factorial : ℝ) * (c / δ ^ 2) ^ d * s
      have hpt : ∫ y in (Metric.closedBall x δ)ᶜ, K t x y * |f y - f x| ∂μ ≤
          ∫ y in (Metric.closedBall x δ)ᶜ, B_far * |f y - f x| ∂μ := by
        refine integral_mono_ae (hKabs_int t ht_pos ht1).integrableOn
          ((h_abs_int.integrableOn).const_mul _) ?_
        have hae_compl : ∀ᵐ y ∂(μ.restrict (Metric.closedBall x δ)ᶜ),
            y ∈ (Metric.closedBall x δ)ᶜ :=
          ae_restrict_mem measurableSet_closedBall.compl
        filter_upwards [ae_restrict_of_ae hxΩ_ae, hae_compl] with y hyΩ hycompl
        have hgt : δ < ‖x - y‖ := by
          rw [Set.mem_compl_iff, Metric.mem_closedBall, not_le, dist_comm, dist_eq_norm] at hycompl
          exact hycompl
        have hsq_le : δ ^ 2 ≤ ‖x - y‖ ^ 2 := pow_le_pow_left₀ hδ_pos.le hgt.le 2
        have hexp_le : Real.exp (-‖x - y‖ ^ 2 / (c * t)) ≤ Real.exp (-(δ ^ 2) / (c * t)) := by
          apply Real.exp_le_exp.mpr
          exact div_le_div_of_nonneg_right (neg_le_neg hsq_le) (by positivity)
        have hb := hK_bound t x y ht_pos ht1 hxΩ hyΩ
        have hfar_pt := far_kernel_bound hd hc hδ_pos ht_pos ht1
        have hKle : K t x y ≤ B_far := by
          calc K t x y ≤ C / Real.rpow t ((d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (c * t)) := hb.2
            _ ≤ C * ((1 / Real.rpow t ((d : ℝ) / 2)) * Real.exp (-(δ ^ 2) / (c * t))) := by
                rw [div_eq_mul_inv, mul_assoc]
                refine mul_le_mul_of_nonneg_left ?_ hC.le
                rw [one_div]
                exact mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr (Real.rpow_nonneg ht_pos.le _))
            _ ≤ C * ((d.factorial : ℝ) * (c / δ ^ 2) ^ d * s) :=
                mul_le_mul_of_nonneg_left hfar_pt hC.le
            _ = B_far := by dsimp [B_far]; ring
        exact mul_le_mul_of_nonneg_right hKle (abs_nonneg _)
      rw [integral_const_mul] at hpt
      have hcompl_le : ∫ y in (Metric.closedBall x δ)ᶜ, |f y - f x| ∂μ ≤ I_tot :=
        setIntegral_le_integral h_abs_int (Filter.Eventually.of_forall fun _ => abs_nonneg _)
      have hfar_bound : ∫ y in (Metric.closedBall x δ)ᶜ, K t x y * |f y - f x| ∂μ ≤ M_far * s := by
        calc ∫ y in (Metric.closedBall x δ)ᶜ, K t x y * |f y - f x| ∂μ
            ≤ B_far * ∫ y in (Metric.closedBall x δ)ᶜ, |f y - f x| ∂μ := hpt
          _ ≤ B_far * I_tot := mul_le_mul_of_nonneg_left hcompl_le (by dsimp [B_far]; positivity)
          _ = M_far * s := by dsimp [B_far, M_far]; ring
      have hMs_lt : M_far * s < η / 4 := by
        calc M_far * s ≤ (1 + M_far) * s := by nlinarith
          _ < (1 + M_far) * (η / (4 * (1 + M_far))) :=
              mul_lt_mul_of_pos_left hs_lt_eta (by linarith)
          _ = η / 4 := by
              have hpos : 0 < 1 + M_far := by linarith
              field_simp [hpos.ne']
      exact lt_of_le_of_lt hfar_bound hMs_lt
    rw [Real.dist_eq, sub_zero]
    change ‖∫ y, K t x y * (f y - f x) ∂μ‖ < η
    linarith [hnorm_le, hint_split, hnear_le, hfar_le]
  have hmass_prod : Tendsto (fun t => f x * (∫ y, K t x y ∂μ - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun t => ∫ y, K t x y ∂μ - 1) (𝓝[>] (0 : ℝ)) (𝓝 (1 - 1)) :=
      hx_mass.sub tendsto_const_nhds
    rw [sub_self] at h0
    simpa only [mul_zero] using tendsto_const_nhds.mul h0
  have hsum_tendsto : Tendsto
      (fun t => (∫ y, K t x y * (f y - f x) ∂μ) + f x * (∫ y, K t x y ∂μ - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 + 0)) := hK_diff_tendsto.add hmass_prod
  rw [add_zero] at hsum_tendsto
  have hdiff_tendsto : Tendsto (fun t => (∫ y, K t x y * f y ∂μ) - f x)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine hsum_tendsto.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht_pos, ht_lt⟩
    have ht1 : t ≤ 1 := ht_lt.le
    have heq1 : (fun y => K t x y * (f y - f x)) = fun y => K t x y * f y - f x * K t x y := by
      funext y; ring
    have heq2 : ∫ y, K t x y * (f y - f x) ∂μ =
        (∫ y, K t x y * f y ∂μ) - f x * ∫ y, K t x y ∂μ := by
      rw [heq1, integral_sub (hKf_int t ht_pos ht1) ((hK_int t ht_pos ht1).const_mul (f x)),
        integral_const_mul]
    rw [heq2]
    ring
  simpa using hdiff_tendsto.add_const (f x)

end Mo206067Proof

theorem OMA.solution : type_of% @OMA.S_mo_206067.main :=
  Mo206067Proof.solution
