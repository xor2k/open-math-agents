import OMAStatements.S_mo_459901
import Mathlib

namespace OMA.P_mo_459901

open Filter Topology

theorem schur (b : ℕ → ℕ → ℝ) (hb : ∀ n, Summable (fun k => |b n k|))
    (h : ∀ y : ℕ → ℝ, (∀ k, |y k| ≤ 1) → Tendsto (fun n => ∑' k, b n k * y k) atTop (𝓝 0)) :
    Tendsto (fun n => ∑' k, |b n k|) atTop (𝓝 0) := by
  by_contra hne
  rw [Metric.tendsto_nhds] at hne
  push Not at hne
  obtain ⟨ε, εpos, hfreq⟩ := hne
  have hfreq' : ∃ᶠ n in atTop, ε ≤ ∑' k, |b n k| := hfreq.mono fun n hn => by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _)] at hn
  have hcoord : ∀ k, Tendsto (fun n => |b n k|) atTop (𝓝 0) := by
    intro k
    have := h (fun j => if j = k then 1 else 0) (fun j => by split_ifs <;> simp)
    have e : ∀ n, ∑' j, b n j * (if j = k then (1:ℝ) else 0) = b n k := fun n => by
      simp [mul_ite, tsum_ite_eq]
    simp only [e] at this
    simpa using this.abs
  have hfin : ∀ p, Tendsto (fun n => ∑ k ∈ Finset.range p, |b n k|) atTop (𝓝 0) := by
    intro p
    simpa using tendsto_finsetSum (Finset.range p) (fun k _ => hcoord k)
  have hstep : ∀ m p : ℕ, ∃ n q, m < n ∧ ε ≤ ∑' k, |b n k| ∧
      ∑ k ∈ Finset.range p, |b n k| < ε / 5 ∧ p < q ∧
      ∑' k, |b n k| - ∑ k ∈ Finset.range q, |b n k| < ε / 5 := by
    intro m p
    have e1 : ∀ᶠ n in atTop, ∑ k ∈ Finset.range p, |b n k| < ε / 5 :=
      (hfin p).eventually (gt_mem_nhds (by positivity))
    obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ :=
      ((hfreq'.and_eventually e1).and_eventually (eventually_gt_atTop m)).exists
    have ht := (hb n).hasSum.tendsto_sum_nat
    have e2 : ∀ᶠ q in atTop, ∑' k, |b n k| - ∑ k ∈ Finset.range q, |b n k| < ε / 5 := by
      have := ht.const_sub (∑' k, |b n k|)
      rw [sub_self] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    obtain ⟨q, hq1, hq2⟩ := (e2.and (eventually_gt_atTop p)).exists
    exact ⟨n, q, hn3, hn1, hn2, hq2, hq1⟩
  choose fn fq hm hA hS hpq hT using hstep
  obtain ⟨P, N, hPmono, hNmono, hAN, hSN, hTN⟩ : ∃ P N : ℕ → ℕ, StrictMono P ∧ StrictMono N ∧
      (∀ j, ε ≤ ∑' k, |b (N j) k|) ∧
      (∀ j, ∑ k ∈ Finset.range (P j), |b (N j) k| < ε / 5) ∧
      (∀ j, ∑' k, |b (N j) k| - ∑ k ∈ Finset.range (P (j + 1)), |b (N j) k| < ε / 5) := by
    let s : ℕ → ℕ × ℕ := fun j => Nat.rec (0, 0) (fun _ x => (fn x.1 x.2, fq x.1 x.2)) j
    have hs : ∀ j, s (j + 1) = (fn (s j).1 (s j).2, fq (s j).1 (s j).2) := fun j => rfl
    refine ⟨fun j => (s j).2, fun j => (s (j + 1)).1, ?_, ?_, ?_, ?_, ?_⟩
    · refine strictMono_nat_of_lt_succ fun j => ?_
      show (s j).2 < (s (j + 1)).2
      rw [hs]
      exact hpq _ _
    · refine strictMono_nat_of_lt_succ fun j => ?_
      show (s (j + 1)).1 < (s (j + 1 + 1)).1
      rw [hs (j + 1)]
      exact hm _ _
    · intro j
      show ε ≤ ∑' k, |b (s (j + 1)).1 k|
      rw [hs]
      exact hA _ _
    · intro j
      show ∑ k ∈ Finset.range (s j).2, |b (s (j + 1)).1 k| < ε / 5
      rw [hs]
      exact hS _ _
    · intro j
      show ∑' k, |b (s (j + 1)).1 k| -
        ∑ k ∈ Finset.range (s (j + 1)).2, |b (s (j + 1)).1 k| < ε / 5
      rw [hs]
      exact hT _ _
  have hex : ∀ k, ∃ j, k < P (j + 1) := fun k =>
    ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hPmono.id_le (k + 1))⟩
  obtain ⟨J, hJ⟩ : ∃ J : ℕ → ℕ, ∀ j k, P j ≤ k → k < P (j + 1) → J k = j := by
    refine ⟨fun k => Nat.find (hex k), fun j k h1 h2 => ?_⟩
    show Nat.find (hex k) = j
    rw [Nat.find_eq_iff]
    exact ⟨h2, fun i hi => not_lt.mpr ((hPmono.monotone (by omega : i + 1 ≤ j)).trans h1)⟩
  obtain ⟨y, hy, hyJ⟩ : ∃ y : ℕ → ℝ, (∀ k, |y k| ≤ 1) ∧
      ∀ j k, P j ≤ k → k < P (j + 1) → b (N j) k * y k = |b (N j) k| := by
    refine ⟨fun k => if 0 ≤ b (N (J k)) k then 1 else -1, fun k => ?_, fun j k h1 h2 => ?_⟩
    · dsimp only
      split_ifs <;> simp
    · dsimp only
      rw [hJ j k h1 h2]
      split_ifs with h3
      · simp [abs_of_nonneg h3]
      · simp [abs_of_neg (not_le.mp h3)]
  have hfinsum : ∀ n r : ℕ, HasSum (fun k => if k < r then |b n k| else 0)
      (∑ k ∈ Finset.range r, |b n k|) := by
    intro n r
    have : HasSum (fun k : ℕ => if k < r then |b n k| else 0)
        (∑ k ∈ Finset.range r, if k < r then |b n k| else 0) :=
      hasSum_sum_of_ne_finset_zero (fun k hk => if_neg (by simpa using hk))
    convert this using 1
    exact Finset.sum_congr rfl (fun k hk => (if_pos (Finset.mem_range.mp hk)).symm)
  have key : ∀ j, ε / 5 ≤ ∑' k, b (N j) k * y k := by
    intro j
    have hpq' : P j < P (j + 1) := hPmono (Nat.lt_succ_self j)
    have hlow : ∀ k, -|b (N j) k| ≤ b (N j) k * y k := by
      intro k
      have : |b (N j) k * y k| ≤ |b (N j) k| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hy k)
      linarith [neg_abs_le (b (N j) k * y k)]
    have hsum_by : Summable (fun k => b (N j) k * y k) :=
      Summable.of_norm_bounded (hb (N j)) (fun k => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hy k))
    have hH := (((hb (N j)).hasSum.neg.sub ((hfinsum (N j) (P j)).mul_left 2)).add
      ((hfinsum (N j) (P (j + 1))).mul_left 2))
    have hle := hasSum_le (fun k => ?_) hH hsum_by.hasSum
    · linarith [hAN j, hSN j, hTN j, hle]
    · by_cases h1 : k < P j
      · rw [if_pos h1, if_pos (h1.trans hpq')]
        linarith [hlow k]
      · by_cases h2 : k < P (j + 1)
        · rw [if_neg h1, if_pos h2, hyJ j k (not_lt.mp h1) h2]
          linarith
        · rw [if_neg h1, if_neg h2]
          linarith [hlow k]
  have ht := (h y hy).comp hNmono.tendsto_atTop
  obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ε / 5))).exists
  exact absurd (key j) (not_le.mpr hj)

/-- Bounded sequences with the sup norm. -/
abbrev E := lp (fun _ : ℕ => ℝ) ⊤

/-- Summable sequences with the l1 norm. -/
abbrev E1 := lp (fun _ : ℕ => ℝ) 1

/-- Sequences decaying like `2 ^ (-k)`, a dense subspace of uncountable dimension. -/
def Xs : Submodule ℝ E where
  carrier := {x | ∃ C : ℝ, ∀ k, |x k| ≤ C / 2 ^ k}
  add_mem' := by
    rintro x y ⟨C, hC⟩ ⟨D, hD⟩
    refine ⟨C + D, fun k => ?_⟩
    rw [lp.coeFn_add, Pi.add_apply, add_div]
    exact (abs_add_le _ _).trans (add_le_add (hC k) (hD k))
  zero_mem' := ⟨0, fun k => by simp⟩
  smul_mem' := by
    rintro c x ⟨C, hC⟩
    refine ⟨|c| * C, fun k => ?_⟩
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hC k) (abs_nonneg c)

abbrev X := ↥Xs

lemma bound (x : X) : ∃ C : ℝ, 0 ≤ C ∧ ∀ k, |(x : E) k| ≤ C / 2 ^ k := by
  obtain ⟨C, hC⟩ := x.2
  refine ⟨max C 0, le_max_right _ _, fun k => (hC k).trans ?_⟩
  gcongr
  exact le_max_left _ _

/-- The unit vectors. -/
noncomputable def e (k : ℕ) : X :=
  ⟨lp.single ⊤ k 1, ⟨2 ^ k, fun j => by
    rw [lp.single_apply]
    by_cases h : j = k
    · subst h; simp
    · rw [Pi.single_eq_of_ne h]; simp; positivity⟩⟩

lemma e_apply (k j : ℕ) : ((e k : X) : E) j = if j = k then 1 else 0 := by
  simp only [e, lp.single_apply, Pi.single_apply]

lemma norm_e (k : ℕ) : ‖e k‖ = 1 := by
  rw [Submodule.coe_norm]
  simp [e, lp.norm_single]

lemma coe_sum_apply (x : X) (N j : ℕ) :
    (((∑ k ∈ Finset.range N, (x : E) k • e k : X) : E) j) = if j < N then (x : E) j else 0 := by
  rw [Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply]
  simp only [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, e_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_range]

lemma trunc_tendsto (x : X) :
    Tendsto (fun N => ∑ k ∈ Finset.range N, (x : E) k • e k) atTop (𝓝 x) := by
  obtain ⟨C, hC0, hC⟩ := bound x
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hT : Tendsto (fun N : ℕ => C * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul C
    rwa [mul_zero] at this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hT
  rw [Submodule.coe_norm, Submodule.coe_sub]
  refine lp.norm_le_of_forall_le (by positivity) fun j => ?_
  rw [lp.coeFn_sub, Pi.sub_apply, coe_sum_apply, Real.norm_eq_abs]
  split_ifs with hj
  · simp; positivity
  · rw [zero_sub, abs_neg]
    refine (hC j).trans ?_
    rw [one_div_pow, mul_one_div]
    gcongr
    · norm_num
    · omega

lemma coord_bound (φ : OMA.S_mo_459901.Dual X) (k : ℕ) : |φ (e k)| ≤ ‖φ‖ := by
  have := φ.le_opNorm (e k)
  rwa [norm_e, mul_one, Real.norm_eq_abs] at this

lemma rep_summable (φ : OMA.S_mo_459901.Dual X) (x : X) :
    Summable (fun k => (x : E) k * φ (e k)) := by
  obtain ⟨C, hC0, hC⟩ := bound x
  refine Summable.of_norm_bounded (g := fun k => C * ‖φ‖ * (1 / 2) ^ k)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _) fun k => ?_
  rw [Real.norm_eq_abs, abs_mul]
  have h1 := hC k
  have h2 := coord_bound φ k
  have : C / 2 ^ k = C * (1 / 2) ^ k := by rw [one_div_pow, div_eq_mul_inv]; ring_nf
  rw [this] at h1
  calc |(x : E) k| * |φ (e k)| ≤ (C * (1 / 2) ^ k) * ‖φ‖ :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = C * ‖φ‖ * (1 / 2) ^ k := by ring

lemma rep (φ : OMA.S_mo_459901.Dual X) (x : X) : φ x = ∑' k, (x : E) k * φ (e k) := by
  have h1 : Tendsto (fun N => φ (∑ k ∈ Finset.range N, (x : E) k • e k)) atTop (𝓝 (φ x)) :=
    (φ.continuous.tendsto x).comp (trunc_tendsto x)
  have h2 := (rep_summable φ x).hasSum.tendsto_sum_nat
  simp only [map_sum, map_smul, smul_eq_mul] at h1
  exact tendsto_nhds_unique h1 h2

/-- The coordinates `φ (e k) / 2 ^ k` form a summable sequence. -/
noncomputable def F (φ : OMA.S_mo_459901.Dual X) : E1 :=
  ⟨fun k => φ (e k) / 2 ^ k, by
    apply memℓp_gen
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left ‖φ‖)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k), one_div_pow, mul_one_div]
    exact div_le_div_of_nonneg_right (coord_bound φ k) (by positivity)⟩

lemma F_apply (φ : OMA.S_mo_459901.Dual X) (k : ℕ) : (F φ : ℕ → ℝ) k = φ (e k) / 2 ^ k := rfl

lemma F_injective : Function.Injective F := by
  intro φ ψ h
  have hk : ∀ k, φ (e k) = ψ (e k) := by
    intro k
    have := congrArg (fun g : E1 => (g : ℕ → ℝ) k) h
    simp only [F_apply] at this
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    field_simp at this
    exact this
  ext x
  rw [rep φ x, rep ψ x]
  simp only [hk]

lemma norm_E1 (g : E1) : ‖g‖ = ∑' k, |(g : ℕ → ℝ) k| := by
  rw [lp.norm_eq_tsum_rpow (by simp)]
  simp [Real.norm_eq_abs]

lemma summable_E1 (g : E1) : Summable (fun k => |(g : ℕ → ℝ) k|) := by
  have := (lp.memℓp g).summable (by simp : 0 < (1 : ENNReal).toReal)
  simpa [Real.norm_eq_abs] using this

/-- The metric pulled back along `F`. -/
noncomputable def dmet : MetricSpace (OMA.S_mo_459901.Dual X) :=
  MetricSpace.induced F F_injective inferInstance

lemma dmet_dist (φ ψ : OMA.S_mo_459901.Dual X) :
    @dist _ dmet.toDist φ ψ = ∑' k, |(φ (e k) - ψ (e k)) / 2 ^ k| := by
  change dist (F φ) (F ψ) = _
  rw [dist_eq_norm, norm_E1]
  congr 1
  funext k
  rw [lp.coeFn_sub, Pi.sub_apply, F_apply, F_apply, sub_div]

/-- The sequence `y k / 2 ^ k` as an element of `X`. -/
noncomputable def ofBdd (y : ℕ → ℝ) (hy : ∀ k, |y k| ≤ 1) : X :=
  ⟨⟨fun k => y k / 2 ^ k, memℓp_infty ⟨1, by
      rintro _ ⟨k, rfl⟩
      simp only [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
      exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans (hy k)⟩⟩,
    ⟨1, fun k => by
      change |y k / 2 ^ k| ≤ 1 / 2 ^ k
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
      exact div_le_div_of_nonneg_right (hy k) (by positivity)⟩⟩

lemma dmatch : OMA.S_mo_459901.MatchesPointwiseConvergence X dmet := by
  intro φ ψ
  simp only [dmet_dist]
  constructor
  · intro hd x
    obtain ⟨C, hC0, hC⟩ := bound x
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hd.const_mul C)
    rw [rep (φ n) x, rep ψ x, ← (rep_summable _ x).tsum_sub (rep_summable _ x), Real.norm_eq_abs]
    have hs : Summable (fun k => |(φ n (e k) - ψ (e k)) / 2 ^ k|) := by
      have := summable_E1 (F (φ n) - F ψ)
      simpa [lp.coeFn_sub, F_apply, sub_div] using this
    have hpt : ∀ k, |(x : E) k * φ n (e k) - (x : E) k * ψ (e k)| ≤
        C * |(φ n (e k) - ψ (e k)) / 2 ^ k| := by
      intro k
      rw [← mul_sub, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]
      have := hC k
      rw [le_div_iff₀ (by positivity)] at this
      calc |(x : E) k| * |φ n (e k) - ψ (e k)|
          = (|(x : E) k| * 2 ^ k) * (|φ n (e k) - ψ (e k)| / 2 ^ k) := by
            field_simp
        _ ≤ C * (|φ n (e k) - ψ (e k)| / 2 ^ k) :=
            mul_le_mul_of_nonneg_right this (by positivity)
    have hs2 : Summable (fun k => |(x : E) k * φ n (e k) - (x : E) k * ψ (e k)|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt (hs.mul_left C)
    calc |∑' k, ((x : E) k * φ n (e k) - (x : E) k * ψ (e k))|
        ≤ ∑' k, |(x : E) k * φ n (e k) - (x : E) k * ψ (e k)| := by
          have := norm_tsum_le_tsum_norm (f := fun k => (x : E) k * φ n (e k) - (x : E) k * ψ (e k))
            (by simpa [Real.norm_eq_abs] using hs2)
          simpa [Real.norm_eq_abs] using this
      _ ≤ ∑' k, C * |(φ n (e k) - ψ (e k)) / 2 ^ k| :=
          Summable.tsum_le_tsum hpt hs2 (hs.mul_left C)
      _ = C * ∑' k, |(φ n (e k) - ψ (e k)) / 2 ^ k| := tsum_mul_left
  · intro hp
    have := schur (fun n k => (φ n (e k) - ψ (e k)) / 2 ^ k) (fun n => by
        have := summable_E1 (F (φ n) - F ψ)
        simpa [lp.coeFn_sub, F_apply, sub_div] using this) (fun y hy => by
        have h1 := hp (ofBdd y hy)
        rw [tendsto_iff_norm_sub_tendsto_zero] at h1
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine h1.congr fun n => ?_
        rw [rep (φ n), rep ψ, ← (rep_summable _ _).tsum_sub (rep_summable _ _)]
        congr 1
        refine tsum_congr fun k => ?_
        change y k / 2 ^ k * φ n (e k) - y k / 2 ^ k * ψ (e k) = _
        ring)
    exact this

/-- Geometric sequences `(t / 2) ^ k`, one for each `t` in the unit interval. -/
noncomputable def geo (t : Set.Ioo (0 : ℝ) 1) : X :=
  ⟨⟨fun k => ((t : ℝ) / 2) ^ k, memℓp_infty ⟨1, by
      rintro _ ⟨k, rfl⟩
      simp only [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (by
        rw [abs_of_pos (by linarith [t.2.1])]; linarith [t.2.2])⟩⟩,
    ⟨1, fun k => by
      change |((t : ℝ) / 2) ^ k| ≤ 1 / 2 ^ k
      rw [abs_pow, abs_of_pos (by linarith [t.2.1]), div_pow]
      exact div_le_div_of_nonneg_right (pow_le_one₀ (by linarith [t.2.1]) t.2.2.le)
        (by positivity)⟩⟩

/-- Coordinates as a linear map. -/
noncomputable def coordL : X →ₗ[ℝ] (ℕ → ℝ) where
  toFun x := fun k => (x : E) k
  map_add' x y := by funext k; simp
  map_smul' c x := by funext k; simp

lemma rank_gt : Cardinal.aleph0 < Module.rank ℝ X := by
  have hli : LinearIndependent ℝ geo := by
    apply LinearIndependent.of_comp coordL
    have hm := linearIndependent_monoidHom (Multiplicative ℕ) ℝ
    let g : Set.Ioo (0 : ℝ) 1 → (Multiplicative ℕ →* ℝ) := fun t => powersHom ℝ ((t : ℝ) / 2)
    have hg : Function.Injective g := by
      intro s t hst
      have := congrArg (fun f : Multiplicative ℕ →* ℝ => f (Multiplicative.ofAdd 1)) hst
      simp [g] at this
      exact Subtype.ext this
    have h2 := (hm.comp g hg).map' (LinearMap.funLeft ℝ ℝ Multiplicative.ofAdd)
      (LinearMap.ker_eq_bot.mpr (LinearMap.funLeft_injective_of_surjective _ _ _
        Multiplicative.ofAdd.surjective))
    convert h2 using 1 <;> rfl
  have := hli.cardinal_le_rank
  rw [Cardinal.mk_Ioo_real (by norm_num)] at this
  exact Cardinal.aleph0_lt_continuum.trans_le this

end OMA.P_mo_459901

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459901.main) := by
  intro h
  exact h OMA.P_mo_459901.X OMA.P_mo_459901.rank_gt ⟨OMA.P_mo_459901.dmet, OMA.P_mo_459901.dmatch⟩
