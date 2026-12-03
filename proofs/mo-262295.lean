import OMAStatements.S_mo_262295
import Mathlib

open OMA.S_mo_262295
open AddCircle MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

section

private noncomputable abbrev moPeriod : ℝ := 2 * Real.pi
private abbrev MoCircle := AddCircle moPeriod

private lemma moPeriod_pos : 0 < moPeriod := by
  dsimp [moPeriod]
  positivity

local instance : Fact (0 < moPeriod) := ⟨moPeriod_pos⟩

private noncomputable abbrev moHaar : Measure MoCircle := haarAddCircle

private noncomputable def stairApprox : ℕ → ℝ → ℝ
  | 0, x => max 0 (min 1 x)
  | j + 1, x => (stairApprox j (3 * x) + stairApprox j (3 * x - 2)) / 2

private lemma stairApprox_zero (j : ℕ) {x : ℝ} (hx : x ≤ 0) :
    stairApprox j x = 0 := by
  induction j generalizing x with
  | zero =>
      change max 0 (min 1 x) = 0
      rw [min_eq_right (by linarith), max_eq_left hx]
  | succ j ih =>
      change (stairApprox j (3 * x) + stairApprox j (3 * x - 2)) / 2 = 0
      rw [ih (show 3 * x ≤ 0 by linarith), ih (show 3 * x - 2 ≤ 0 by linarith)]
      norm_num

private lemma stairApprox_one (j : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    stairApprox j x = 1 := by
  induction j generalizing x with
  | zero =>
      change max 0 (min 1 x) = 1
      rw [min_eq_left hx]
      norm_num
  | succ j ih =>
      change (stairApprox j (3 * x) + stairApprox j (3 * x - 2)) / 2 = 1
      rw [ih (show 1 ≤ 3 * x by linarith), ih (show 1 ≤ 3 * x - 2 by linarith)]
      norm_num

private lemma stairApprox_range (j : ℕ) (x : ℝ) :
    0 ≤ stairApprox j x ∧ stairApprox j x ≤ 1 := by
  induction j generalizing x with
  | zero =>
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  | succ j ih =>
      change 0 ≤ (stairApprox j (3 * x) + stairApprox j (3 * x - 2)) / 2 ∧
        (stairApprox j (3 * x) + stairApprox j (3 * x - 2)) / 2 ≤ 1
      have ha := ih (3 * x)
      have hb := ih (3 * x - 2)
      exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩

set_option maxHeartbeats 1000000 in
private lemma stairApprox_increment (j : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ stairApprox j y - stairApprox j x ∧
      stairApprox j y - stairApprox j x ≤ (3 / 2 : ℝ) ^ j * (y - x) := by
  induction j generalizing x y with
  | zero =>
      simp only [stairApprox, pow_zero, one_mul, min_def, max_def]
      split_ifs <;> constructor <;> linarith
  | succ j ih =>
      have hleft (t : ℝ) :
          stairApprox j (3 * t) = stairApprox j (3 * min t (1 / 3)) := by
        by_cases ht : t ≤ 1 / 3
        · rw [min_eq_left ht]
        · rw [min_eq_right (by linarith : 1 / 3 ≤ t),
            stairApprox_one j (show 1 ≤ 3 * t by linarith),
            stairApprox_one j (show 1 ≤ 3 * (1 / 3 : ℝ) by norm_num)]
      have hright (t : ℝ) :
          stairApprox j (3 * t - 2) = stairApprox j (3 * max t (2 / 3) - 2) := by
        by_cases ht : 2 / 3 ≤ t
        · rw [max_eq_left ht]
        · rw [max_eq_right (by linarith : t ≤ 2 / 3),
            stairApprox_zero j (show 3 * t - 2 ≤ 0 by linarith),
            stairApprox_zero j (show 3 * (2 / 3 : ℝ) - 2 ≤ 0 by norm_num)]
      have ha := ih (show 3 * min x (1 / 3) ≤ 3 * min y (1 / 3) from
        mul_le_mul_of_nonneg_left (min_le_min hxy le_rfl) (by norm_num))
      have hb := ih (show 3 * max x (2 / 3) - 2 ≤ 3 * max y (2 / 3) - 2 from
        sub_le_sub_right (mul_le_mul_of_nonneg_left (max_le_max hxy le_rfl) (by norm_num)) _)
      have hgap : min y (1 / 3) - min x (1 / 3) +
          (max y (2 / 3) - max x (2 / 3)) ≤ y - x := by
        simp only [min_def, max_def]
        split_ifs <;> linarith
      have hscaled := mul_le_mul_of_nonneg_left hgap
        (show 0 ≤ (3 / 2 : ℝ) ^ j by positivity)
      change
        0 ≤ (stairApprox j (3 * y) + stairApprox j (3 * y - 2)) / 2 -
          (stairApprox j (3 * x) + stairApprox j (3 * x - 2)) / 2 ∧
        (stairApprox j (3 * y) + stairApprox j (3 * y - 2)) / 2 -
          (stairApprox j (3 * x) + stairApprox j (3 * x - 2)) / 2 ≤
          (3 / 2 : ℝ) ^ (j + 1) * (y - x)
      rw [hleft y, hleft x, hright y, hright x, pow_succ]
      exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2, hscaled]⟩

private lemma stairApprox_step (x : ℝ) (j : ℕ) :
    dist (stairApprox j x) (stairApprox (j + 1) x) ≤ (1 / 2 : ℝ) ^ j := by
  induction j generalizing x with
  | zero =>
      rw [Real.dist_eq, pow_zero]
      have h₀ := stairApprox_range 0 x
      have h₁ := stairApprox_range 1 x
      exact abs_le.mpr ⟨by linarith [h₀.1, h₁.2], by linarith [h₀.2, h₁.1]⟩
  | succ j ih =>
      change
        dist ((stairApprox j (3 * x) + stairApprox j (3 * x - 2)) / 2)
          ((stairApprox (j + 1) (3 * x) + stairApprox (j + 1) (3 * x - 2)) / 2) ≤
          (1 / 2 : ℝ) ^ (j + 1)
      by_cases hx : x ≤ 2 / 3
      · have hz : 3 * x - 2 ≤ 0 := by linarith
        rw [stairApprox_zero j hz, stairApprox_zero (j + 1) hz]
        have he := ih (3 * x)
        simp only [Real.dist_eq, add_zero, ← sub_div, abs_div,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), pow_succ] at he ⊢
        linarith
      · have ho : 1 ≤ 3 * x := by linarith
        rw [stairApprox_one j ho, stairApprox_one (j + 1) ho]
        have he := ih (3 * x - 2)
        rw [Real.dist_eq] at he ⊢
        rw [← sub_div, show ∀ a b : ℝ, (1 + a) - (1 + b) = a - b by
          intros; ring, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), pow_succ]
        linarith

private lemma stairApprox_cauchy (x : ℝ) : CauchySeq (fun j => stairApprox j x) := by
  apply cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num)
  intro j
  simpa only [one_mul] using stairApprox_step x j

private noncomputable def singularStair (x : ℝ) : ℝ :=
  Classical.choose (cauchySeq_tendsto_of_complete (stairApprox_cauchy x))

private lemma stair_tendsto (x : ℝ) :
    Tendsto (fun j => stairApprox j x) atTop (𝓝 (singularStair x)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (stairApprox_cauchy x))

private lemma stair_error (j : ℕ) (x : ℝ) :
    dist (stairApprox j x) (singularStair x) ≤ 2 * (1 / 2 : ℝ) ^ j := by
  calc
    _ ≤ 1 * (1 / 2 : ℝ) ^ j / (1 - 1 / 2) :=
      dist_le_of_le_geometric_of_tendsto (r := (1 / 2 : ℝ)) (C := 1) (by norm_num)
        (fun k => by simpa only [one_mul] using stairApprox_step x k) (stair_tendsto x) j
    _ = _ := by ring

private lemma stair_range (x : ℝ) : 0 ≤ singularStair x ∧ singularStair x ≤ 1 :=
  ⟨le_of_tendsto_of_tendsto' tendsto_const_nhds (stair_tendsto x)
      (fun j => (stairApprox_range j x).1),
    le_of_tendsto_of_tendsto' (stair_tendsto x) tendsto_const_nhds
      (fun j => (stairApprox_range j x).2)⟩

private lemma stair_zero {x : ℝ} (hx : x ≤ 0) : singularStair x = 0 := by
  have ht := stair_tendsto x
  rw [show (fun j => stairApprox j x) = fun _ => 0 from
    funext (fun j => stairApprox_zero j hx)] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private lemma stair_one {x : ℝ} (hx : 1 ≤ x) : singularStair x = 1 := by
  have ht := stair_tendsto x
  rw [show (fun j => stairApprox j x) = fun _ => 1 from
    funext (fun j => stairApprox_one j hx)] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

private lemma stair_rec (x : ℝ) :
    singularStair x = (singularStair (3 * x) + singularStair (3 * x - 2)) / 2 := by
  have ha : Tendsto (fun j => stairApprox (j + 1) x) atTop (𝓝 (singularStair x)) :=
    (stair_tendsto x).comp (tendsto_add_atTop_nat 1)
  have hb : Tendsto (fun j => stairApprox (j + 1) x) atTop
      (𝓝 ((singularStair (3 * x) + singularStair (3 * x - 2)) / 2)) :=
    ((stair_tendsto (3 * x)).add (stair_tendsto (3 * x - 2))).div_const 2
  exact tendsto_nhds_unique ha hb

private lemma stair_locally_constant_aux (j : ℕ) {x : ℝ} (hx : x ∉ preCantorSet j) :
    ∀ᶠ y in 𝓝 x, singularStair y = singularStair x := by
  induction j generalizing x with
  | zero =>
      rw [preCantorSet_zero] at hx
      rcases lt_or_ge x 0 with hx₀ | hx₀
      · filter_upwards [Iio_mem_nhds hx₀] with y hy
        exact (stair_zero (show y < 0 from hy).le).trans (stair_zero hx₀.le).symm
      · have hx₁ : 1 < x := lt_of_not_ge (fun h => hx ⟨hx₀, h⟩)
        filter_upwards [Ioi_mem_nhds hx₁] with y hy
        exact (stair_one (show 1 < y from hy).le).trans (stair_one hx₁.le).symm
  | succ j ih =>
      rw [preCantorSet_succ] at hx
      have ha : 3 * x ∉ preCantorSet j := fun h =>
        hx (Or.inl ⟨3 * x, h, by ring⟩)
      have hb : 3 * x - 2 ∉ preCantorSet j := fun h =>
        hx (Or.inr ⟨3 * x - 2, h, by ring⟩)
      have hca : Tendsto (fun y : ℝ => 3 * y) (𝓝 x) (𝓝 (3 * x)) :=
        (show Continuous (fun y : ℝ => 3 * y) by fun_prop).continuousAt
      have hcb : Tendsto (fun y : ℝ => 3 * y - 2) (𝓝 x) (𝓝 (3 * x - 2)) :=
        (show Continuous (fun y : ℝ => 3 * y - 2) by fun_prop).continuousAt
      filter_upwards [hca.eventually (ih ha), hcb.eventually (ih hb)] with y hy₁ hy₂
      change singularStair (3 * y) = singularStair (3 * x) at hy₁
      change singularStair (3 * y - 2) = singularStair (3 * x - 2) at hy₂
      rw [stair_rec y, stair_rec x, hy₁, hy₂]

private lemma stair_locally_constant {x : ℝ} (hx : x ∉ cantorSet) :
    ∀ᶠ y in 𝓝 x, singularStair y = singularStair x := by
  classical
  have h : ∃ j, x ∉ preCantorSet j := by
    by_contra hn
    apply hx
    exact mem_iInter.mpr (fun j => by
      by_contra hj
      exact hn ⟨j, hj⟩)
  obtain ⟨j, hj⟩ := h
  exact stair_locally_constant_aux j hj

private lemma volume_affine_preimage (a b : ℝ) (ha : a ≠ 0) (s : Set ℝ) :
    volume ((fun x : ℝ => a * x + b) ⁻¹' s) =
      ENNReal.ofReal |a⁻¹| * volume s := by
  change volume ((fun x : ℝ => a * x) ⁻¹' ((fun x : ℝ => x + b) ⁻¹' s)) = _
  rw [Real.volume_preimage_mul_left ha, measure_preimage_add_right]

private lemma mo_cantor_null : volume cantorSet = 0 := by
  have hbound (j : ℕ) : volume (preCantorSet j) ≤ ENNReal.ofReal ((2 / 3 : ℝ) ^ j) := by
    induction j with
    | zero => simp [preCantorSet_zero, Real.volume_Icc]
    | succ j ih =>
        have ha : (fun x : ℝ => x / 3) '' preCantorSet j =
            (fun x : ℝ => 3 * x + 0) ⁻¹' preCantorSet j := by
          ext x
          constructor
          · rintro ⟨y, hy, rfl⟩
            change 3 * (y / 3) + 0 ∈ preCantorSet j
            rwa [show 3 * (y / 3) + 0 = y by ring]
          · intro hx
            exact ⟨3 * x + 0, hx, by ring⟩
        have hb : (fun x : ℝ => (2 + x) / 3) '' preCantorSet j =
            (fun x : ℝ => 3 * x + (-2)) ⁻¹' preCantorSet j := by
          ext x
          constructor
          · rintro ⟨y, hy, rfl⟩
            change 3 * ((2 + y) / 3) + (-2) ∈ preCantorSet j
            rwa [show 3 * ((2 + y) / 3) + (-2) = y by ring]
          · intro hx
            exact ⟨3 * x + (-2), hx, by ring⟩
        rw [preCantorSet_succ, ha, hb]
        calc
          _ ≤ volume ((fun x : ℝ => 3 * x + 0) ⁻¹' preCantorSet j) +
              volume ((fun x : ℝ => 3 * x + (-2)) ⁻¹' preCantorSet j) :=
            measure_union_le _ _
          _ = ENNReal.ofReal (1 / 3) * volume (preCantorSet j) +
              ENNReal.ofReal (1 / 3) * volume (preCantorSet j) := by
            rw [volume_affine_preimage 3 0 (by norm_num),
              volume_affine_preimage 3 (-2) (by norm_num)]
            norm_num [one_div]
          _ ≤ ENNReal.ofReal (1 / 3) * ENNReal.ofReal ((2 / 3 : ℝ) ^ j) +
              ENNReal.ofReal (1 / 3) * ENNReal.ofReal ((2 / 3 : ℝ) ^ j) := by
            gcongr
          _ = _ := by
            simp only [← ENNReal.ofReal_mul (show 0 ≤ (1 / 3 : ℝ) by norm_num)]
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), pow_succ]
            congr 1
            ring
  have hlim : Tendsto (fun j : ℕ => ENNReal.ofReal ((2 / 3 : ℝ) ^ j)) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 / 3 : ℝ)) (by norm_num))
  apply le_antisymm _ zero_le
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun j =>
    (measure_mono (iInter_subset preCantorSet j)).trans (hbound j)

private noncomputable def stairExtend (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  (⌊x⌋ : ℝ) + F (Int.fract x)

private lemma stair_slope_ge (j : ℕ) : 1 ≤ (3 / 2 : ℝ) ^ j := by
  simpa only [pow_zero] using
    (pow_le_pow_right₀ (show 1 ≤ (3 / 2 : ℝ) by norm_num) (Nat.zero_le j))

private lemma stairExtend_increment (j : ℕ) {x y : ℝ} (hxy : x ≤ y) :
    0 ≤ stairExtend (stairApprox j) y - stairExtend (stairApprox j) x ∧
    stairExtend (stairApprox j) y - stairExtend (stairApprox j) x ≤
      (3 / 2 : ℝ) ^ j * (y - x) := by
  by_cases he : ⌊x⌋ = ⌊y⌋
  · have hfr : Int.fract x ≤ Int.fract y := by
      simpa only [Int.fract, he] using (sub_le_sub_right hxy (⌊y⌋ : ℝ))
    have hdiff : Int.fract y - Int.fract x = y - x := by
      simp only [Int.fract, he]
      ring
    have hext : stairExtend (stairApprox j) y - stairExtend (stairApprox j) x =
        stairApprox j (Int.fract y) - stairApprox j (Int.fract x) := by
      simp only [stairExtend, he]
      ring
    rw [hext, ← hdiff]
    exact stairApprox_increment j hfr
  · have hfloor := Int.floor_le_floor hxy
    have hz : (⌊x⌋ : ℝ) + 1 ≤ (⌊y⌋ : ℝ) := by
      exact_mod_cast (show ⌊x⌋ + 1 ≤ ⌊y⌋ by omega)
    have hleft := stairApprox_increment j (Int.fract_lt_one x).le
    have hright := stairApprox_increment j (Int.fract_nonneg y)
    rw [stairApprox_one j (x := 1) le_rfl] at hleft
    rw [stairApprox_zero j (x := 0) le_rfl] at hright
    have hmid : 0 ≤ (⌊y⌋ : ℝ) - (⌊x⌋ : ℝ) - 1 := by linarith
    have hmid' := mul_nonneg (sub_nonneg.mpr (stair_slope_ge j)) hmid
    simp only [stairExtend, Int.fract] at hleft hright ⊢
    exact ⟨by linarith [hleft.1, hright.1], by linarith [hleft.2, hright.2, hmid']⟩

private lemma stairExtend_dist (j : ℕ) (x y : ℝ) :
    dist (stairExtend (stairApprox j) x) (stairExtend (stairApprox j) y) ≤
      (3 / 2 : ℝ) ^ j * dist x y := by
  simp only [Real.dist_eq]
  rcases le_total y x with h | h
  · have hh := stairExtend_increment j h
    simpa only [abs_of_nonneg hh.1, abs_of_nonneg (sub_nonneg.mpr h)] using hh.2
  · have hh := stairExtend_increment j h
    rw [abs_sub_comm (stairExtend (stairApprox j) x) _, abs_sub_comm x y,
      abs_of_nonneg hh.1, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hh.2

private lemma stairExtend_error (j : ℕ) (x : ℝ) :
    dist (stairExtend (stairApprox j) x) (stairExtend singularStair x) ≤
      2 * (1 / 2 : ℝ) ^ j := by
  have h := stair_error j (Int.fract x)
  simp only [Real.dist_eq, stairExtend] at h ⊢
  convert h using 2 <;> ring

private lemma stairExtend_continuous : Continuous (stairExtend singularStair) := by
  have ht : Tendsto (fun j : ℕ => 2 * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num))
  have hu : TendstoUniformly (fun j => stairExtend (stairApprox j))
      (stairExtend singularStair) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [ht.eventually (Iio_mem_nhds hε)] with j hj
    intro x
    rw [dist_comm]
    exact (stairExtend_error j x).trans_lt hj
  have hc (j : ℕ) : Continuous (stairExtend (stairApprox j)) :=
    (LipschitzWith.of_dist_le' (stairExtend_dist j)).continuous
  exact hu.continuous (Eventually.of_forall hc).frequently

private noncomputable def scaledStair (q : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  stairExtend F (q * x) / q

private lemma scaledStair_period (N : ℕ) (hq : 0 < (N : ℝ) / moPeriod) (x : ℝ) :
    scaledStair ((N : ℝ) / moPeriod) singularStair (x + moPeriod) =
      scaledStair ((N : ℝ) / moPeriod) singularStair x + moPeriod := by
  let q : ℝ := (N : ℝ) / moPeriod
  have hqT : q * moPeriod = (N : ℝ) := by
    dsimp [q]
    exact div_mul_cancel₀ _ moPeriod_pos.ne'
  have harg : q * (x + moPeriod) = q * x + (N : ℝ) := by rw [mul_add, hqT]
  have hdiv : (N : ℝ) / q = moPeriod :=
    (div_eq_iff (show q ≠ 0 from hq.ne')).mpr (by rw [mul_comm, hqT])
  have hext (u : ℝ) :
      stairExtend singularStair (u + (N : ℝ)) = stairExtend singularStair u + (N : ℝ) := by
    simp only [stairExtend, Int.floor_add_natCast, Int.fract_add_natCast, Int.cast_add,
      Int.cast_natCast]
    ring
  change stairExtend singularStair (q * (x + moPeriod)) / q =
    stairExtend singularStair (q * x) / q + moPeriod
  rw [harg, hext, add_div, hdiv]

private lemma scaledStair_locally_constant_ae {q : ℝ} (hq : 0 < q) :
    ∀ᵐ x : ℝ ∂volume,
      ∀ᶠ y in 𝓝 x, scaledStair q singularStair y = scaledStair q singularStair x := by
  have hae : ∀ᵐ x : ℝ ∂volume, ∀ z : ℤ, q * x - (z : ℝ) ∉ cantorSet := by
    apply ae_all_iff.mpr
    intro z
    have hz : volume ((fun x : ℝ => q * x - (z : ℝ)) ⁻¹' cantorSet) = 0 := by
      rw [show (fun x : ℝ => q * x - (z : ℝ)) = fun x => q * x + -(z : ℝ) by
        funext x; ring, volume_affine_preimage q (-(z : ℝ)) hq.ne', mo_cantor_null, mul_zero]
    exact measure_eq_zero_iff_ae_notMem.mp hz
  filter_upwards [hae] with x hx
  let z : ℤ := ⌊q * x⌋
  have hlow : (z : ℝ) < q * x := by
    refine lt_of_le_of_ne (Int.floor_le _) ?_
    intro h
    apply hx z
    rw [← h, sub_self]
    exact zero_mem_cantorSet
  have hupp : q * x < (z : ℝ) + 1 := Int.lt_floor_add_one _
  have ht : Tendsto (fun y : ℝ => q * y) (𝓝 x) (𝓝 (q * x)) :=
    (show Continuous (fun y : ℝ => q * y) by fun_prop).continuousAt
  have hf : ∀ᶠ y in 𝓝 x, ⌊q * y⌋ = z := by
    filter_upwards [ht.eventually (Ioo_mem_nhds hlow hupp)] with y hy
    change q * y ∈ Ioo (z : ℝ) ((z : ℝ) + 1) at hy
    exact Int.floor_eq_iff.mpr ⟨hy.1.le, hy.2⟩
  have ht' : Tendsto (fun y : ℝ => q * y - (z : ℝ)) (𝓝 x) (𝓝 (q * x - (z : ℝ))) :=
    (show Continuous (fun y : ℝ => q * y - (z : ℝ)) by fun_prop).continuousAt
  filter_upwards [hf, ht'.eventually (stair_locally_constant (hx z))] with y hy hh
  change singularStair (q * y - (z : ℝ)) = singularStair (q * x - (z : ℝ)) at hh
  simp only [scaledStair, stairExtend, Int.fract, hy]
  exact congrArg (fun r : ℝ => ((z : ℝ) + r) / q) hh

private lemma scaledStair_close {q : ℝ} (hq : 0 < q) (x : ℝ) :
    |scaledStair q singularStair x - x| ≤ 1 / q := by
  have ha := stair_range (Int.fract (q * x))
  have hb := Int.fract_nonneg (q * x)
  have hc := Int.fract_lt_one (q * x)
  have hid : stairExtend singularStair (q * x) - q * x =
      singularStair (Int.fract (q * x)) - Int.fract (q * x) := by
    simp only [stairExtend, Int.fract]
    ring
  have hx : q * x / q = x := (div_eq_iff hq.ne').mpr (mul_comm q x)
  have hd : scaledStair q singularStair x - x =
      (stairExtend singularStair (q * x) - q * x) / q := by
    unfold scaledStair
    rw [sub_div, hx]
  rw [hd, hid, abs_div, abs_of_pos hq]
  exact div_le_div_of_nonneg_right
    (abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩) hq.le

private lemma scaledStair_error {q : ℝ} (hq : 0 < q) (j : ℕ) (x : ℝ) :
    dist (scaledStair q (stairApprox j) x) (scaledStair q singularStair x) ≤
      (2 * (1 / 2 : ℝ) ^ j) / q := by
  simp only [Real.dist_eq, scaledStair, ← sub_div, abs_div, abs_of_pos hq]
  exact div_le_div_of_nonneg_right (by
    simpa only [Real.dist_eq] using stairExtend_error j (q * x)) hq.le

private lemma scaledStair_dist {q : ℝ} (hq : 0 < q) (j : ℕ) (x y : ℝ) :
    dist (scaledStair q (stairApprox j) x) (scaledStair q (stairApprox j) y) ≤
      (3 / 2 : ℝ) ^ j * dist x y := by
  have hh := stairExtend_dist j (q * x) (q * y)
  simp only [Real.dist_eq] at hh
  rw [show q * x - q * y = q * (x - y) by ring, abs_mul, abs_of_pos hq] at hh
  simp only [Real.dist_eq, scaledStair, ← sub_div, abs_div, abs_of_pos hq]
  apply (div_le_iff₀ hq).mpr
  calc
    _ ≤ (3 / 2 : ℝ) ^ j * (q * |x - y|) := hh
    _ = _ := by ring

private noncomputable def moShift (j : ℕ) : ℝ := Real.pi / (2 * (3 : ℝ) ^ j)

private lemma moShift_pos (j : ℕ) : 0 < moShift j := by
  unfold moShift
  positivity

private lemma moShift_scale (j : ℕ) :
    (3 / 2 : ℝ) ^ j * moShift j = (Real.pi / 2) * (1 / 2 : ℝ) ^ j := by
  have he : (3 / 2 : ℝ) ^ j = (3 : ℝ) ^ j * (1 / 2 : ℝ) ^ j := by
    rw [← mul_pow]
    norm_num
  rw [he, moShift]
  have hp : (3 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [hp]

private lemma scaledStair_shift {q : ℝ} (hq : 1 ≤ q) (j : ℕ) (x : ℝ) :
    |scaledStair q singularStair (x + moShift j) - scaledStair q singularStair x| ≤
      (4 + Real.pi / 2) * (1 / 2 : ℝ) ^ j := by
  have hq' : 0 < q := by linarith
  let a := scaledStair q singularStair (x + moShift j)
  let b := scaledStair q (stairApprox j) (x + moShift j)
  let c := scaledStair q (stairApprox j) x
  let d := scaledStair q singularStair x
  have hab : dist a b ≤ (2 * (1 / 2 : ℝ) ^ j) / q := by
    rw [dist_comm]
    exact scaledStair_error hq' j _
  have hbc : dist b c ≤ (Real.pi / 2) * (1 / 2 : ℝ) ^ j := by
    have he : dist (x + moShift j) x = moShift j := by
      rw [Real.dist_eq, show x + moShift j - x = moShift j by ring,
        abs_of_pos (moShift_pos j)]
    have hh := scaledStair_dist hq' j (x + moShift j) x
    rw [he, moShift_scale] at hh
    exact hh
  have hcd : dist c d ≤ (2 * (1 / 2 : ℝ) ^ j) / q := scaledStair_error hq' j _
  rw [← Real.dist_eq]
  change dist a d ≤ _
  calc
    _ ≤ dist a b + (dist b c + dist c d) :=
      (dist_triangle a b d).trans (add_le_add le_rfl (dist_triangle b c d))
    _ ≤ (2 * (1 / 2 : ℝ) ^ j) / q +
          ((Real.pi / 2) * (1 / 2 : ℝ) ^ j + (2 * (1 / 2 : ℝ) ^ j) / q) :=
      add_le_add hab (add_le_add hbc hcd)
    _ ≤ _ := by
      have hh := div_le_self (show 0 ≤ 2 * (1 / 2 : ℝ) ^ j by positivity) hq
      linarith

private lemma reparam_periodic (p : MoCircle → ℂ) (N : ℕ)
    (hq : 0 < (N : ℝ) / moPeriod) :
    Function.Periodic (fun x : ℝ =>
      p (scaledStair ((N : ℝ) / moPeriod) singularStair x : MoCircle)) moPeriod := by
  intro x
  change p (scaledStair ((N : ℝ) / moPeriod) singularStair (x + moPeriod) : MoCircle) =
    p (scaledStair ((N : ℝ) / moPeriod) singularStair x : MoCircle)
  rw [scaledStair_period N hq, AddCircle.coe_add_period]

private noncomputable def moReparam (p : MoCircle → ℂ) (N : ℕ)
    (hq : 0 < (N : ℝ) / moPeriod) : MoCircle → ℂ :=
  (reparam_periodic p N hq).lift

private lemma moReparam_coe (p : MoCircle → ℂ) (N : ℕ)
    (hq : 0 < (N : ℝ) / moPeriod) (x : ℝ) :
    moReparam p N hq (x : MoCircle) =
      p (scaledStair ((N : ℝ) / moPeriod) singularStair x : MoCircle) :=
  Function.Periodic.lift_coe (reparam_periodic p N hq) x

private lemma moReparam_continuous {p : MoCircle → ℂ} (hp : Continuous p)
    (N : ℕ) (hq : 0 < (N : ℝ) / moPeriod) : Continuous (moReparam p N hq) := by
  apply (QuotientAddGroup.isQuotientMap_mk (AddSubgroup.zmultiples moPeriod)).continuous_iff.mpr
  have hc : Continuous (fun x : ℝ => scaledStair ((N : ℝ) / moPeriod) singularStair x) := by
    unfold scaledStair
    exact (stairExtend_continuous.comp (continuous_const.mul continuous_id)).div_const _
  have hmk : Continuous (fun x : ℝ => (x : MoCircle)) :=
    QuotientAddGroup.continuous_mk (N := AddSubgroup.zmultiples moPeriod)
  simpa only [Function.comp_def, moReparam_coe] using hp.comp (hmk.comp hc)

private lemma moReparam_deriv (p : MoCircle → ℂ) (N : ℕ)
    (hq : 0 < (N : ℝ) / moPeriod) :
    ∀ᵐ t : ℝ ∂volume, HasDerivAt (fun x : ℝ => moReparam p N hq (x : MoCircle)) 0 t := by
  filter_upwards [scaledStair_locally_constant_ae hq] with t ht
  refine (hasDerivAt_const t (moReparam p N hq (t : MoCircle))).congr_of_eventuallyEq ?_
  filter_upwards [ht] with y hy
  simp only [moReparam_coe, hy]

private lemma moFourier_norm (n : ℤ) (x : MoCircle) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

private lemma moContinuous_integrable {f : MoCircle → ℂ} (hf : Continuous f) :
    Integrable f moHaar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma moCoeff_sub {f g : MoCircle → ℂ} (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    fourierCoeff (fun x => f x - g x) n = fourierCoeff f n - fourierCoeff g n := by
  simp only [fourierCoeff, smul_eq_mul, mul_sub]
  exact integral_sub ((moContinuous_integrable hf).fourier_smul (-n))
    ((moContinuous_integrable hg).fourier_smul (-n))

private lemma moCoeff_sup (f : MoCircle → ℂ) {B : ℝ} (hB : ∀ x, ‖f x‖ ≤ B) (n : ℤ) :
    ‖fourierCoeff f n‖ ≤ B := by
  have h := norm_integral_le_of_norm_le_const
    (μ := moHaar) (f := fun x => fourier (-n) x • f x)
    (ae_of_all _ (fun x => by simpa only [norm_smul, moFourier_norm, one_mul] using hB x))
  simpa [fourierCoeff, Measure.real] using h

private lemma moParseval_bound {f : MoCircle → ℂ} (hf : Continuous f) {B : ℝ}
    (h : ∀ x, ‖f x‖ ≤ B) (s : Finset ℤ) :
    ∑ n ∈ s, ‖fourierCoeff f n‖ ^ 2 ≤ B ^ 2 := by
  have hm : MemLp f 2 moHaar := MemLp.of_bound hf.aestronglyMeasurable B (ae_of_all _ h)
  have hc : fourierCoeff (hm.toLp f : MoCircle → ℂ) = fourierCoeff f :=
    fourierCoeff_congr_ae hm.coeFn_toLp
  have hp := hasSum_sq_fourierCoeff (hm.toLp f)
  rw [hc] at hp
  have he : (∫ x, ‖(hm.toLp f) x‖ ^ 2 ∂moHaar) = (∫ x, ‖f x‖ ^ 2 ∂moHaar) := by
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
  rw [he] at hp
  have hi := norm_integral_le_of_norm_le_const
    (μ := moHaar) (f := fun x => ‖f x‖ ^ 2)
    (C := B ^ 2) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (h x) 2)
  calc
    _ ≤ (∫ x, ‖f x‖ ^ 2 ∂moHaar) := sum_le_hasSum s (fun _ _ => sq_nonneg _) hp
    _ ≤ ‖∫ x, ‖f x‖ ^ 2 ∂moHaar‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ B ^ 2 := by simpa [Measure.real] using hi

private lemma moFourier_translate (n : ℤ) (x a : MoCircle) :
    fourier n (x + a) = fourier n x * fourier n a := by
  simp only [fourier_apply, zsmul_add, toCircle_add, Circle.coe_mul]

private lemma moCoeff_translate (f : MoCircle → ℂ) (a : MoCircle) (n : ℤ) :
    fourierCoeff (fun x => f (x + a)) n = fourier n a * fourierCoeff f n := by
  have hk : fourier n a * fourier (-n) a = 1 := by
    rw [← fourier_add, add_neg_cancel, fourier_zero]
  calc
    _ = ∫ x, fourier n a * (fourier (-n) (x + a) * f (x + a)) ∂moHaar := by
      unfold fourierCoeff
      simp only [smul_eq_mul]
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change fourier (-n) x * f (x + a) =
        fourier n a * (fourier (-n) (x + a) * f (x + a))
      rw [moFourier_translate, show ∀ u v w z : ℂ, u * (v * w * z) =
        (u * w) * (v * z) by intros; ring, hk, one_mul]
    _ = _ := by
      rw [integral_const_mul,
        integral_add_right_eq_self (μ := moHaar) (fun x => fourier (-n) x * f x) a] <;> rfl

private noncomputable def moCutoff (j : ℕ) : Finset ℤ :=
  Finset.Icc (-(3 : ℤ) ^ j) ((3 : ℤ) ^ j)

private noncomputable def moShell (j : ℕ) : Finset ℤ :=
  moCutoff (j + 1) \ moCutoff j

private lemma moCutoff_mono {i j : ℕ} (hij : i ≤ j) : moCutoff i ⊆ moCutoff j := by
  have hp : (3 : ℤ) ^ i ≤ 3 ^ j := pow_le_pow_right₀ (by norm_num) hij
  intro n hn
  have hn' := Finset.mem_Icc.mp hn
  exact Finset.mem_Icc.mpr ⟨(neg_le_neg hp).trans hn'.1, hn'.2.trans hp⟩

private lemma moCutoff_exhausts (s : Finset ℤ) : ∃ j, s ⊆ moCutoff j := by
  classical
  have hp (k : ℕ) : (k : ℤ) + 1 ≤ (3 : ℤ) ^ k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
        rw [Nat.cast_succ, pow_succ]
        have hk : (0 : ℤ) ≤ k := by positivity
        linarith
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | insert a s ha ih =>
      obtain ⟨j, hj⟩ := ih
      have ha' : a ∈ moCutoff a.natAbs := by
        apply Finset.mem_Icc.mpr
        apply abs_le.mp
        rw [← Int.natCast_natAbs]
        exact (le_add_of_nonneg_right (by norm_num : (0 : ℤ) ≤ 1)).trans (hp a.natAbs)
      refine ⟨max a.natAbs j, ?_⟩
      intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · exact moCutoff_mono (le_max_left _ _) ha'
      · exact moCutoff_mono (le_max_right _ _) (hj hn)

private lemma moShell_card (j : ℕ) : ((moShell j).card : ℝ) ≤ 9 * ((7 / 4 : ℝ) ^ j) ^ 2 := by
  have hcard : (moShell j).card ≤ (moCutoff (j + 1)).card :=
    Finset.card_le_card Finset.sdiff_subset
  have hi : ((moCutoff (j + 1)).card : ℤ) =
      (3 : ℤ) ^ (j + 1) + 1 - (-(3 : ℤ) ^ (j + 1)) := by
    apply Int.card_Icc_of_le
    have hp : (0 : ℤ) ≤ 3 ^ (j + 1) := by positivity
    linarith
  have hr : ((moCutoff (j + 1)).card : ℝ) =
      (3 : ℝ) ^ (j + 1) + 1 - (-(3 : ℝ) ^ (j + 1)) := by exact_mod_cast hi
  have h₁ : (1 : ℝ) ≤ 3 ^ j := by
    simpa only [pow_zero] using (pow_le_pow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) (Nat.zero_le j))
  have h₂ : (3 : ℝ) ^ j ≤ ((7 / 4 : ℝ) ^ 2) ^ j :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  rw [← pow_mul, Nat.mul_comm, pow_mul] at h₂
  calc
    _ ≤ ((moCutoff (j + 1)).card : ℝ) := by exact_mod_cast hcard
    _ ≤ 7 * (3 : ℝ) ^ j := by rw [hr, pow_succ]; linarith
    _ ≤ _ := by linarith [sq_nonneg ((7 / 4 : ℝ) ^ j)]

private lemma moFourier_exp (n : ℤ) (x : ℝ) :
    fourier n (x : MoCircle) = Complex.exp (↑((n : ℝ) * x) * Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  simp only [moPeriod, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp] <;> ring

private lemma moShell_multiplier {j : ℕ} {n : ℤ} (hn : n ∈ moShell j) :
    1 ≤ ‖fourier n (moShift j : MoCircle) - 1‖ := by
  have hm := Finset.mem_sdiff.mp hn
  have hlo : (3 : ℤ) ^ j ≤ |n| := by
    by_contra! h
    exact hm.2 (Finset.mem_Icc.mpr (abs_le.mp h.le))
  have hhi : |n| ≤ (3 : ℤ) ^ (j + 1) := abs_le.mpr (Finset.mem_Icc.mp hm.1)
  have hlo' : (3 : ℝ) ^ j ≤ |(n : ℝ)| := by exact_mod_cast hlo
  have hhi' : |(n : ℝ)| ≤ (3 : ℝ) ^ (j + 1) := by exact_mod_cast hhi
  have he₁ : (3 : ℝ) ^ j * moShift j = Real.pi / 2 := by
    unfold moShift
    have hp : (3 : ℝ) ^ j ≠ 0 := by positivity
    field_simp [hp]
  have he₂ : (3 : ℝ) ^ (j + 1) * moShift j = Real.pi + Real.pi / 2 := by
    rw [pow_succ, mul_right_comm, he₁]
    ring
  let θ := (n : ℝ) * moShift j
  have habs : |θ| = |(n : ℝ)| * moShift j := by
    dsimp [θ]
    rw [abs_mul, abs_of_pos (moShift_pos j)]
  have heven : Real.cos |θ| = Real.cos θ := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cos_neg]
  have hcos : Real.cos θ ≤ 0 := by
    rw [← heven, habs]
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · rw [← he₁]
      exact mul_le_mul_of_nonneg_right hlo' (moShift_pos j).le
    · rw [← he₂]
      exact mul_le_mul_of_nonneg_right hhi' (moShift_pos j).le
  have hre : (fourier n (moShift j : MoCircle)).re = Real.cos θ := by
    rw [moFourier_exp, Complex.exp_re]
    simp [θ, Complex.mul_re, Complex.mul_im]
  calc
    1 ≤ (1 - fourier n (moShift j : MoCircle)).re := by
      simp only [Complex.sub_re, Complex.one_re, hre]
      linarith
    _ ≤ ‖1 - fourier n (moShift j : MoCircle)‖ := Complex.re_le_norm _
    _ = _ := norm_sub_rev _ _

private lemma moShell_estimate {f : MoCircle → ℂ} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (j : ℕ) (h : ∀ x, ‖f (x + (moShift j : MoCircle)) - f x‖ ≤ C * (1 / 2 : ℝ) ^ j) :
    ∑ n ∈ moShell j, ‖fourierCoeff f n‖ ≤ 3 * C * (7 / 8 : ℝ) ^ j := by
  let a : MoCircle := (moShift j : MoCircle)
  let d : MoCircle → ℂ := fun x => f (x + a) - f x
  have ht : Continuous (fun x : MoCircle => f (x + a)) :=
    hf.comp (continuous_id.add continuous_const)
  have hd : Continuous d := ht.sub hf
  have hcoef (n : ℤ) : fourierCoeff d n = (fourier n a - 1) * fourierCoeff f n := by
    dsimp only [d]
    rw [moCoeff_sub ht hf, moCoeff_translate, sub_mul, one_mul]
  have hsq : ∑ n ∈ moShell j, ‖fourierCoeff f n‖ ^ 2 ≤ (C * (1 / 2 : ℝ) ^ j) ^ 2 := by
    calc
      _ ≤ ∑ n ∈ moShell j, ‖fourierCoeff d n‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        rw [hcoef, norm_mul]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (moShell_multiplier hn) (norm_nonneg (fourierCoeff f n))
      _ ≤ _ := moParseval_bound hd h _
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ ((moShell j).card : ℝ) * ∑ n ∈ moShell j, ‖fourierCoeff f n‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (9 * ((7 / 4 : ℝ) ^ j) ^ 2) * (C * (1 / 2 : ℝ) ^ j) ^ 2 :=
      mul_le_mul (moShell_card j) hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by
      have hh : (7 / 4 : ℝ) ^ j * (1 / 2 : ℝ) ^ j = (7 / 8 : ℝ) ^ j := by
        rw [← mul_pow]
        norm_num
      rw [← hh]
      ring

private lemma moShell_sum_bound (w : ℤ → ℝ) (hw : ∀ n, 0 ≤ w n) {A : ℝ} (hA : 0 ≤ A)
    (hs : ∀ j, ∑ n ∈ moShell j, w n ≤ A * (7 / 8 : ℝ) ^ j)
    (K : ℕ) (s : Finset ℤ) :
    ∑ n ∈ s, w n ≤ (∑ n ∈ moCutoff K, w n) + 8 * A * (7 / 8 : ℝ) ^ K := by
  have hp (j : ℕ) :
      ∑ n ∈ moCutoff (K + j), w n ≤
        (∑ n ∈ moCutoff K, w n) + 8 * A * (7 / 8 : ℝ) ^ K -
          8 * A * (7 / 8 : ℝ) ^ (K + j) := by
    induction j with
    | zero => simp
    | succ j ih =>
        change ∑ n ∈ moCutoff (K + j + 1), w n ≤ _
        have hh := Finset.sum_sdiff (f := w)
          (moCutoff_mono (Nat.le_succ (K + j)))
        change (∑ n ∈ moShell (K + j), w n) + (∑ n ∈ moCutoff (K + j), w n) =
          ∑ n ∈ moCutoff (K + j + 1), w n at hh
        rw [← hh]
        have hb := hs (K + j)
        change _ ≤ (∑ n ∈ moCutoff K, w n) + 8 * A * (7 / 8 : ℝ) ^ K -
          8 * A * (7 / 8 : ℝ) ^ (K + j + 1)
        rw [pow_succ]
        linarith
  obtain ⟨j, hj⟩ := moCutoff_exhausts s
  have hj' : s ⊆ moCutoff (K + j) := hj.trans (moCutoff_mono (by omega))
  calc
    _ ≤ ∑ n ∈ moCutoff (K + j), w n :=
      Finset.sum_le_sum_of_subset_of_nonneg hj' (fun n _ _ => hw n)
    _ ≤ _ := (hp j).trans (sub_le_self _ (by positivity))

private lemma moApprox_lipschitz {p : MoCircle → ℂ} (hp : Continuous p)
    {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : ℝ, ‖p (x : MoCircle) - p (y : MoCircle)‖ ≤ L * |x - y|)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : MoCircle → ℂ, Continuous g ∧
      (∀ᵐ t : ℝ ∂volume, HasDerivAt (fun x : ℝ => g (x : MoCircle)) 0 t) ∧
      ∀ s : Finset ℤ, ∑ n ∈ s, ‖fourierCoeff (fun x => p x - g x) n‖ ≤ δ := by
  let C := L * (4 + Real.pi)
  have hC : 0 ≤ C := mul_nonneg hL (by positivity)
  have ht : Tendsto (fun j : ℕ => (8 * (3 * C)) * (7 / 8 : ℝ) ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (8 * (3 * C)))).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (7 / 8 : ℝ)) (by norm_num))
  obtain ⟨K, hK⟩ := (ht.eventually (Iio_mem_nhds (show 0 < δ / 2 by positivity))).exists
  change 8 * (3 * C) * (7 / 8 : ℝ) ^ K < δ / 2 at hK
  let B : ℝ := (moCutoff K).card * L
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (moPeriod * (1 + B / (δ / 2)))
  let q : ℝ := (N : ℝ) / moPeriod
  have hq : 1 + B / (δ / 2) < q := (lt_div_iff₀ moPeriod_pos).mpr (by
    simpa only [mul_comm moPeriod] using hN)
  have hq₁ : 1 ≤ q := by linarith [div_nonneg hB (show 0 ≤ δ / 2 by positivity)]
  have hq₀ : 0 < q := by linarith
  have hBq : B / q < δ / 2 := by
    apply (div_lt_iff₀ hq₀).mpr
    have h := (div_lt_iff₀ (show 0 < δ / 2 by positivity)).mp
      (show B / (δ / 2) < q by linarith)
    simpa only [mul_comm q] using h
  let g := moReparam p N hq₀
  let d : MoCircle → ℂ := fun x => p x - g x
  have hg : Continuous g := moReparam_continuous hp N hq₀
  have hd : Continuous d := hp.sub hg
  have hgc (x : ℝ) : g (x : MoCircle) = p (scaledStair q singularStair x : MoCircle) :=
    moReparam_coe p N hq₀ x
  have hsmall (z : MoCircle) : ‖d z‖ ≤ L / q := by
    obtain ⟨x, _, rfl⟩ := AddCircle.eq_coe_Ico z
    change ‖p (x : MoCircle) - g (x : MoCircle)‖ ≤ _
    rw [hgc]
    have h := hlip x (scaledStair q singularStair x)
    rw [abs_sub_comm] at h
    exact h.trans (by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (scaledStair_close hq₀ x) hL)
  have hshift (j : ℕ) (z : MoCircle) :
      ‖d (z + (moShift j : MoCircle)) - d z‖ ≤ C * (1 / 2 : ℝ) ^ j := by
    obtain ⟨x, _, rfl⟩ := AddCircle.eq_coe_Ico z
    rw [← AddCircle.coe_add]
    let y := x + moShift j
    change ‖(p (y : MoCircle) - g (y : MoCircle)) -
      (p (x : MoCircle) - g (x : MoCircle))‖ ≤ _
    have hdiff : y - x = moShift j := by dsimp [y]; ring
    have hp' := hlip y x
    rw [hdiff, abs_of_pos (moShift_pos j)] at hp'
    have hshift' : moShift j ≤ (Real.pi / 2) * (1 / 2 : ℝ) ^ j := by
      rw [← moShift_scale]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (stair_slope_ge j) (moShift_pos j).le
    have hg' : ‖g (y : MoCircle) - g (x : MoCircle)‖ ≤
        L * ((4 + Real.pi / 2) * (1 / 2 : ℝ) ^ j) := by
      rw [hgc y, hgc x]
      exact (hlip (scaledStair q singularStair y) (scaledStair q singularStair x)).trans
        (mul_le_mul_of_nonneg_left (scaledStair_shift hq₁ j x) hL)
    rw [show ∀ a b c e : ℂ, (a - b) - (c - e) = (a - c) - (b - e) by intros; abel]
    calc
      _ ≤ ‖p (y : MoCircle) - p (x : MoCircle)‖ +
            ‖g (y : MoCircle) - g (x : MoCircle)‖ := norm_sub_le _ _
      _ ≤ L * ((Real.pi / 2) * (1 / 2 : ℝ) ^ j) +
            L * ((4 + Real.pi / 2) * (1 / 2 : ℝ) ^ j) :=
        add_le_add (hp'.trans (mul_le_mul_of_nonneg_left hshift' hL)) hg'
      _ = _ := by dsimp [C]; ring
  have hhead : ∑ n ∈ moCutoff K, ‖fourierCoeff d n‖ ≤ B / q := by
    calc
      _ ≤ ∑ _n ∈ moCutoff K, L / q :=
        Finset.sum_le_sum fun n _ => moCoeff_sup d hsmall n
      _ = _ := by simp [B, div_eq_mul_inv, mul_assoc]
  refine ⟨g, hg, moReparam_deriv p N hq₀, fun s => ?_⟩
  have hb := moShell_sum_bound (fun n => ‖fourierCoeff d n‖) (fun _ => norm_nonneg _)
    (show 0 ≤ 3 * C by positivity) (fun j => moShell_estimate hd hC j (hshift j)) K s
  change ∑ n ∈ s, ‖fourierCoeff d n‖ ≤ δ
  linarith

private noncomputable def moPoly (S : Finset ℤ) (c : ℤ → ℂ) (x : MoCircle) : ℂ :=
  ∑ n ∈ S, c n * fourier n x

private lemma moPoly_continuous (S : Finset ℤ) (c : ℤ → ℂ) : Continuous (moPoly S c) := by
  unfold moPoly
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul (fourier n).continuous)

private lemma moPoly_coeff (S : Finset ℤ) (c : ℤ → ℂ) (n : ℤ) :
    fourierCoeff (moPoly S c) n = if n ∈ S then c n else 0 := by
  classical
  let a : ℤ → MoCircle → ℂ := fun i x => c i * fourier i x
  have h₁ : moPoly S c = ∑ i ∈ S, a i := by
    funext x
    simp [moPoly, a, Finset.sum_apply]
  have h₂ (i : ℤ) (_ : i ∈ S) : Integrable (a i) moHaar :=
    moContinuous_integrable (continuous_const.mul (fourier i).continuous)
  have h₃ : fourierCoeff (∑ i ∈ S, a i) = ∑ i ∈ S, fourierCoeff (a i) := by
    first
    | exact AddCircle.fourierCoeff_sum S a h₂
    | exact fourierCoeff.sum S a h₂
  have h₄ (i : ℤ) : fourierCoeff (a i) n = if i = n then c n else 0 := by
    have he : fourierCoeff (a i) n = c i * fourierCoeff (fourier i : MoCircle → ℂ) n := by
      first
      | exact AddCircle.fourierCoeff_const_mul (fourier i) (c i) n
      | exact fourierCoeff.const_mul (fourier i) (c i) n
    rw [he, fourierCoeff_fourier]
    by_cases h : i = n
    · subst i
      simp
    · simp [h, Ne.symm h]
  rw [h₁, h₃, Finset.sum_apply]
  simp_rw [h₄]
  by_cases hn : n ∈ S
  · rw [if_pos hn, Finset.sum_eq_single n]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hh
      exact (hh hn).elim
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : i ≠ n := by
      intro he
      subst i
      exact hn hi
    exact if_neg hne

private lemma moPoly_lipschitz (S : Finset ℤ) (c : ℤ → ℂ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ,
      ‖moPoly S c (x : MoCircle) - moPoly S c (y : MoCircle)‖ ≤ L * |x - y| := by
  let a : ℤ → ℂ := fun n => 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (moPeriod : ℂ)
  have hm (n : ℤ) (x y : ℝ) :
      ‖fourier n (x : MoCircle) - fourier n (y : MoCircle)‖ ≤ ‖a n‖ * |x - y| := by
    have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Set.univ) (C := ‖a n‖)
      (f := fun z : ℝ => fourier n (z : MoCircle))
      (f' := fun z : ℝ => a n * fourier n (z : MoCircle))
      (fun z _ => (hasDerivAt_fourier moPeriod n z).hasDerivWithinAt)
      (fun z _ => by rw [norm_mul, moFourier_norm, mul_one])
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa only [Real.norm_eq_abs] using hh
  refine ⟨∑ n ∈ S, ‖c n‖ * ‖a n‖, Finset.sum_nonneg (fun _ _ => by positivity), ?_⟩
  intro x y
  simp only [moPoly, ← Finset.sum_sub_distrib, ← mul_sub]
  calc
    _ ≤ ∑ n ∈ S, ‖c n * (fourier n (x : MoCircle) - fourier n (y : MoCircle))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ n ∈ S, (‖c n‖ * ‖a n‖) * |x - y| := by
      apply Finset.sum_le_sum
      intro n _
      rw [norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hm n x y) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_262295.main := by
  classical
  intro f hf hs ε hε
  let δ : ℝ := ε / 3
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨S, hS⟩ := hs.vanishing (Iio_mem_nhds hδ)
  let p : MoCircle → ℂ := moPoly S (fourierCoeff f)
  have hp : Continuous p := moPoly_continuous _ _
  have hpc (n : ℤ) : fourierCoeff p n = if n ∈ S then fourierCoeff f n else 0 :=
    moPoly_coeff _ _ _
  have hfp (s : Finset ℤ) : ∑ n ∈ s, ‖fourierCoeff (fun x => f x - p x) n‖ ≤ δ := by
    have hdis : Disjoint (s \ S) S := by
      apply Finset.disjoint_left.mpr
      intro n hn hn'
      exact (Finset.mem_sdiff.mp hn).2 hn'
    have ht : (∑ n ∈ s \ S, ‖fourierCoeff f n‖) < δ := hS (s \ S) hdis
    calc
      _ = ∑ n ∈ s \ S, ‖fourierCoeff (fun x => f x - p x) n‖ := by
        symm
        apply Finset.sum_subset Finset.sdiff_subset
        intro n hn hn'
        have hnS : n ∈ S := by
          by_contra h
          exact hn' (Finset.mem_sdiff.mpr ⟨hn, h⟩)
        rw [moCoeff_sub hf hp, hpc, if_pos hnS, sub_self, norm_zero]
      _ = ∑ n ∈ s \ S, ‖fourierCoeff f n‖ := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [moCoeff_sub hf hp, hpc, if_neg (Finset.mem_sdiff.mp hn).2, sub_zero]
      _ ≤ δ := ht.le
  obtain ⟨L, hL, hlip⟩ := moPoly_lipschitz S (fourierCoeff f)
  obtain ⟨g, hg, hgderiv, hpg⟩ := moApprox_lipschitz hp hL hlip hδ
  have htriangle (n : ℤ) : ‖fourierCoeff (fun x => f x - g x) n‖ ≤
      ‖fourierCoeff (fun x => f x - p x) n‖ + ‖fourierCoeff (fun x => p x - g x) n‖ := by
    rw [moCoeff_sub hf hg, moCoeff_sub hf hp, moCoeff_sub hp hg,
      show ∀ a b c : ℂ, a - c = (a - b) + (b - c) by intros; abel]
    exact norm_add_le _ _
  have ht (s : Finset ℤ) : ∑ n ∈ s, ‖fourierCoeff (fun x => f x - g x) n‖ ≤ 2 * δ := by
    calc
      _ ≤ ∑ n ∈ s, (‖fourierCoeff (fun x => f x - p x) n‖ +
          ‖fourierCoeff (fun x => p x - g x) n‖) := Finset.sum_le_sum fun n _ => htriangle n
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith [hfp s, hpg s]
  have hd := summable_of_sum_le (fun n => norm_nonneg (fourierCoeff (fun x => f x - g x) n)) ht
  have hgdom (n : ℤ) : ‖fourierCoeff g n‖ ≤
      ‖fourierCoeff f n‖ + ‖fourierCoeff (fun x => f x - g x) n‖ := by
    rw [moCoeff_sub hf hg]
    calc
      ‖fourierCoeff g n‖ =
          ‖fourierCoeff f n - (fourierCoeff f n - fourierCoeff g n)‖ := by
        rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  refine ⟨g, hg, Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hgdom (hs.add hd), ?_, ?_⟩
  · exact hgderiv.filter_mono ae_restrict_le
  · exact (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) ht).trans_lt (by dsimp [δ]; linarith)

end
