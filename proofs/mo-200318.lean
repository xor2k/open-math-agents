import OMAStatements.S_mo_200318
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff

namespace OMA.P_mo_200318

open OMA.S_mo_200318

private def interval (n : ℕ) : Set ℝ :=
  Ioo ((1 / 2 : ℝ) ^ (n + 1)) ((1 / 2 : ℝ) ^ n)

private def domain : Set ℝ := ⋃ n : ℕ, interval n

private noncomputable def width (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ n - (1 / 2 : ℝ) ^ (n + 1)

private lemma width_pos (n : ℕ) : 0 < width n := by
  have hp : 0 < (1 / 2 : ℝ) ^ n := by positivity
  unfold width
  rw [pow_succ]
  linarith

private lemma isOpen_domain : IsOpen domain :=
  isOpen_iUnion fun _ => isOpen_Ioo

private lemma interval_subset (n : ℕ) : interval n ⊆ domain :=
  subset_iUnion interval n

private lemma isBounded_domain : Bornology.IsBounded domain := by
  refine (Metric.isBounded_Ioo (0 : ℝ) 1).subset ?_
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  exact ⟨lt_trans (by positivity) hn.1,
    lt_of_lt_of_le hn.2 (pow_le_one₀ (by norm_num) (by norm_num))⟩

private lemma interval_index {x : ℝ} {i j : ℕ}
    (hi : x ∈ interval i) (hj : x ∈ interval j) : i = j := by
  have impossible : ∀ {a b : ℕ}, x ∈ interval a → x ∈ interval b → a < b → False := by
    intro a b ha hb hab
    have hp : (1 / 2 : ℝ) ^ b ≤ (1 / 2 : ℝ) ^ (a + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hab)
    exact (not_lt_of_ge (hb.2.le.trans hp)) ha.1
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (impossible hi hj hij).elim
  · exact hij
  · exact (impossible hj hi hij).elim

private noncomputable def patch (n : ℕ) (a : ℝ) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ interval n then a else 1

private lemma patch_eventually_const (n : ℕ) (a : ℝ) {x : ℝ} (hx : x ∈ domain) :
    patch n a =ᶠ[𝓝 x] fun _ => patch n a x := by
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  filter_upwards [isOpen_Ioo.mem_nhds hj] with y (hy : y ∈ interval j)
  by_cases h : j = n
  · subst j
    simp [patch, hy, hj]
  · have hnot {z : ℝ} (hz : z ∈ interval j) : z ∉ interval n :=
      fun hzn => h (interval_index hz hzn)
    simp [patch, hnot hj, hnot hy]

set_option maxHeartbeats 600000 in
private lemma patch_sobolev (n : ℕ) (a : ℝ) :
    Sobolev (volume : Measure ℝ) domain 1 2 (patch n a) 0 := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict domain) :=
    isFiniteMeasure_restrict.mpr isBounded_domain.measure_lt_top.ne
  have hmeas : Measurable (patch n a) := by
    classical
    exact measurable_const.piecewise (isOpen_Ioo : IsOpen (interval n)).measurableSet
      measurable_const
  refine ⟨MemLp.of_bound hmeas.aestronglyMeasurable (|a| + 1) ?_, fun k _ => ?_, ?_⟩
  · apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ interval n
    · simp [patch, hx, Real.norm_eq_abs]
    · simp [patch, hx, abs_nonneg]
  · change MemLp (0 : ℝ → ℝ [×(k + 1)]→L[ℝ] ℝ) 1 (volume.restrict domain)
    exact MemLp.zero (ε := ℝ [×(k + 1)]→L[ℝ] ℝ)
  · intro K hK hcompact
    refine ⟨fun _ => patch n a, fun _ x hx => ?_, ?_, ?_⟩
    · exact (contDiffAt_const.congr_of_eventuallyEq
        (patch_eventually_const n a hx)).contDiffWithinAt
    · simpa only [sub_self, eLpNorm_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
    · intro k hk
      have hzero : (iteratedFDeriv ℝ (k + 1) (patch n a) - (0 : Jet ℝ ℝ) k)
          =ᵐ[(volume : Measure ℝ).restrict K] 0 := by
        filter_upwards [ae_restrict_mem hcompact.measurableSet] with x hx
        have hderiv := ((patch_eventually_const n a (hK hx)).iteratedFDeriv ℝ (k+1)).eq_of_nhds
        simpa [iteratedFDeriv_succ_const] using hderiv
      have hnorm : eLpNorm (iteratedFDeriv ℝ (k + 1) (patch n a) - (0 : Jet ℝ ℝ) k)
          1 (volume.restrict K) = 0 :=
        (eLpNorm_congr_ae hzero).trans (eLpNorm_zero (ε := ℝ [×(k + 1)]→L[ℝ] ℝ))
      simpa only [hnorm] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))

private lemma patch_norm (n : ℕ) (a b : ℝ) :
    (eLpNorm (patch n a - patch n b) 1 ((volume : Measure ℝ).restrict domain)).toReal
      = |a - b| * width n := by
  classical
  have heq : patch n a - patch n b = (interval n).indicator (fun _ => a - b) := by
    ext x
    by_cases hx : x ∈ interval n <;> simp [patch, hx]
  have hs : MeasurableSet (interval n) := measurableSet_Ioo
  rw [heq, eLpNorm_indicator_const (s := interval n) hs one_ne_zero ENNReal.one_ne_top]
  rw [Measure.restrict_apply hs, inter_eq_left.mpr (interval_subset n)]
  have hvolume : volume (interval n) = ENNReal.ofReal (width n) := Real.volume_Ioo
  rw [hvolume, ENNReal.toReal_one, div_one, ENNReal.rpow_one, ENNReal.toReal_mul, toReal_enorm,
    Real.norm_eq_abs, ENNReal.toReal_ofReal (width_pos n).le]

private def target : Set ℝ := {1, -1}

private def region : Set ℝ := Iio 0 ∪ Ioi 0

private noncomputable def projection (y : ℝ) : ℝ :=
  if 0 < y then 1 else -1

private lemma embedded_target : Embedded target := by
  refine ⟨⊥, ?_⟩
  intro a ha
  have ha' : a = 1 ∨ a = -1 := by simpa [target] using ha
  have hna : a ≠ -a := by rcases ha' with rfl | rfl <;> norm_num
  have heq : target = {a, -a} := by
    rcases ha' with rfl | rfl
    · rfl
    · ext y
      simp [target, or_comm]
  refine ⟨{ -a }ᶜ, isClosed_singleton.isOpen_compl, by simpa, fun y => y - a,
    (contDiff_id.sub contDiff_const).contDiffOn, ?_, ?_⟩
  · rw [(hasFDerivAt_sub_const (𝕜 := ℝ) (x := a) a).fderiv]
    exact Function.bijective_id
  · intro y hy
    have hny : y ≠ -a := by simpa using hy
    simp [heq, hny, sub_eq_zero]

private lemma isOpen_region : IsOpen region :=
  isOpen_Iio.union isOpen_Ioi

private lemma target_subset : target ⊆ region := by
  intro y hy
  have hy' : y = 1 ∨ y = -1 := by simpa [target] using hy
  rcases hy' with rfl | rfl <;> norm_num [region]

private lemma smooth_projection : ContDiffOn ℝ ∞ projection region := by
  intro y hy
  rcases hy with (hy : y < 0) | (hy : 0 < y)
  · have h : projection =ᶠ[𝓝 y] fun _ => (-1 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hy] with z (hz : z < 0)
      simp [projection, not_lt_of_ge hz.le]
    exact (contDiffAt_const.congr_of_eventuallyEq h).contDiffWithinAt
  · have h : projection =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds hy] with z (hz : 0 < z)
      simp [projection, hz]
    exact (contDiffAt_const.congr_of_eventuallyEq h).contDiffWithinAt

private lemma nearest_projection (y : ℝ) (hy : y ∈ region) :
    projection y ∈ target ∧ ∀ z ∈ target, dist y (projection y) ≤ dist y z ∧
      (dist y (projection y) = dist y z → z = projection y) := by
  have hdpos (h : 0 < y) : dist y (1 : ℝ) < dist y (-1) := by
    rw [Real.dist_eq, Real.dist_eq, abs_of_pos (by linarith : 0 < y - (-1)), abs_lt]
    constructor <;> linarith
  have hdneg (h : y < 0) : dist y (-1 : ℝ) < dist y 1 := by
    rw [Real.dist_eq, Real.dist_eq, abs_of_neg (by linarith : y - 1 < 0), abs_lt]
    constructor <;> linarith
  rcases hy with (hy : y < 0) | (hy : 0 < y)
  · rw [projection, if_neg (not_lt_of_ge hy.le)]
    refine ⟨by simp [target], fun z hz => ?_⟩
    have hz' : z = 1 ∨ z = -1 := by simpa [target] using hz
    rcases hz' with rfl | rfl
    · exact ⟨(hdneg hy).le, fun h => ((hdneg hy).ne h).elim⟩
    · simp
  · rw [projection, if_pos hy]
    refine ⟨by simp [target], fun z hz => ?_⟩
    have hz' : z = 1 ∨ z = -1 := by simpa [target] using hz
    rcases hz' with rfl | rfl
    · simp
    · exact ⟨(hdpos hy).le, fun h => ((hdpos hy).ne h).elim⟩

private lemma projection_patch (n : ℕ) (a : ℝ) :
    projection ∘ patch n a = patch n (projection a) := by
  funext x
  by_cases hx : x ∈ interval n <;> simp [patch, hx, projection]

private lemma patch_mem_region (n : ℕ) {a : ℝ} (ha : a ≠ 0) (x : ℝ) :
    patch n a x ∈ region := by
  by_cases hx : x ∈ interval n
  · have h : a ∈ region := lt_or_gt_of_ne ha
    simpa [patch, hx] using h
  · simpa [patch, hx] using target_subset (show (1 : ℝ) ∈ target by simp [target])

end OMA.P_mo_200318

open OMA.S_mo_200318 OMA.P_mo_200318 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_200318.main) := by
  intro hmain
  obtain ⟨C, h, hC, hh, estimate⟩ :=
    hmain ℝ ℝ volume domain isOpen_domain isBounded_domain
      target region projection (by
        exact isCompact_singleton.insert 1) embedded_target isOpen_region target_subset
      smooth_projection nearest_projection 1 2 le_rfl (by norm_num)
      (patch 0 1) 0 (patch_sobolev 0 1)
      (Eventually.of_forall fun x => by simp [patch, target])
  let ε : ℝ := 1 / (C + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε_one : ε ≤ 1 := by
    change 1 / (C + 1) ≤ 1
    rw [div_le_one (by linarith : 0 < C + 1)]
    linarith
  have hCε : C * ε < 1 := by
    change C * (1 / (C + 1)) < 1
    rw [← mul_div_assoc, mul_one, div_lt_one (by linarith : 0 < C + 1)]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hh) (by norm_num : (1 / 2 : ℝ) < 1)
  have hnwidth : width n < h / 2 := by
    have hp : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    unfold width
    linarith
  have hclose (a : ℝ) (ha : |a - 1| ≤ 2) :
      (∑ k ∈ Finset.range (2 + 1), orderDist (volume.restrict domain) 1
        (patch n a) (patch 0 1) 0 0 k) ≤ h := by
    have hbase : patch 0 1 = patch n 1 := by
      funext x
      simp [patch]
    rw [hbase]
    have hzero (k : ℕ) :
        orderDist (volume.restrict domain) 1 (patch n a) (patch n 1) 0 0 (k + 1) = 0 := by
      change (eLpNorm ((0 : Jet ℝ ℝ) k - (0 : Jet ℝ ℝ) k) 1
        (volume.restrict domain)).toReal = 0
      rw [sub_self]
      exact congrArg ENNReal.toReal (eLpNorm_zero (ε := ℝ [×(k + 1)]→L[ℝ] ℝ))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, hzero,
      add_zero, zero_add]
    change (eLpNorm (patch n a - patch n 1) 1 (volume.restrict domain)).toReal ≤ h
    rw [patch_norm]
    calc
      |a - 1| * width n ≤ 2 * width n :=
        mul_le_mul_of_nonneg_right ha (width_pos n).le
      _ ≤ h := by linarith
  have hU : ∀ᵐ x ∂(volume : Measure ℝ).restrict domain,
      patch n ε x ∈ region ∧ patch n (-ε) x ∈ region :=
    Eventually.of_forall fun x =>
      ⟨patch_mem_region n hε.ne' x, patch_mem_region n (neg_ne_zero.mpr hε.ne') x⟩
  obtain ⟨D, _, hbound⟩ :=
    estimate (patch n ε) (patch n (-ε)) 0 0 (patch_sobolev n ε) (patch_sobolev n (-ε))
      hU (hclose ε (by rw [abs_of_nonpos (by linarith : ε - 1 ≤ 0)]; linarith))
      (hclose (-ε) (by rw [abs_of_nonpos (by linarith : -ε - 1 ≤ 0)]; linarith)) 0 (Nat.zero_le _)
  simp only [orderDist, sub_zero, projection_patch, patch_norm,
    projection, if_pos hε, if_neg (not_lt_of_ge (neg_nonpos.mpr hε.le))] at hbound
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - (-1)),
      abs_of_nonneg (by linarith : 0 ≤ ε - (-ε))] at hbound
  have hstrict : C * (ε - (-ε)) < 1 - (-1) := by
    rw [sub_neg_eq_add, mul_add]
    linarith only [hCε]
  exact (not_lt_of_ge hbound) (by
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right hstrict (width_pos n))
