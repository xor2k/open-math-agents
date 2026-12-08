import OMAStatements.S_mo_112010
import Mathlib

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Interval unitInterval
open OMA.S_mo_112010

noncomputable section

namespace OMA_Helpers

private theorem eval_path :
    Continuous (fun p : Paths × ℝ => p.1 p.2.toNNReal) :=
  continuous_fst.eval (continuous_real_toNNReal.comp continuous_snd)

private theorem time_tent : Continuous tent := by
  unfold tent
  fun_prop

private theorem time_bridge (w : Paths) : Continuous (brownBridge w) := by
  have hw : Continuous (fun t : ℝ => w t.toNNReal) :=
    w.continuous.comp continuous_real_toNNReal
  unfold brownBridge
  fun_prop

private theorem time_residual (w : Paths) : Continuous (OMA.S_mo_112010.residual w) := by
  exact (time_bridge w).sub (time_tent.mul continuous_const)

private theorem time_point (x y : ℝ) (D : Data) (z : ℝ) :
    Continuous (point x y D z) := by
  have h : Continuous (fun t => horizontal x y D t + tent t * z) := by
    have hr := time_residual (D.2.1 0)
    have ht := time_tent
    unfold horizontal
    fun_prop
  have k : Continuous (transverse x y D) := by
    have hb := time_bridge (D.2.1 1)
    have hr := time_residual (D.2.1 2)
    have ht := time_tent
    unfold transverse
    dsimp only
    fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp (h.prodMk k)

private theorem meas_area (x y : ℝ) :
    Measurable (fun p : Data × ℝ => area x y p.1 p.2) := by
  let α := (Data × ℝ) × ℝ
  let d : α → Data := fun p => p.1.1
  let t : α → ℝ := Prod.snd
  let z : α → ℝ := fun p => p.1.2
  have hd : Measurable d := measurable_fst.comp measurable_fst
  have ht : Measurable t := measurable_snd
  have hz : Measurable z := measurable_snd.comp measurable_fst
  have hc : Measurable (fun p => cosine x y (d p).1) := by
    have hu : Measurable (fun p => ((d p).1 : ℝ)) :=
      measurable_subtype_coe.comp (measurable_fst.comp hd)
    by_cases hxy : x * y = 0
    · simp only [cosine, if_pos hxy]
      fun_prop
    · simp only [cosine, if_neg hxy]
      fun_prop
  have hn : Measurable (fun p => nonzeroMid (d p).2.2) := by
    have hv : Measurable (fun p => (d p).2.2) :=
      measurable_snd.comp (measurable_snd.comp hd)
    exact Measurable.ite (measurableSet_eq_fun hv measurable_const) measurable_const hv
  have hb (i : Fin 3) (s : α → ℝ) (hs : Measurable s) :
      Measurable (fun p => brownBridge ((d p).2.1 i) (s p)) := by
    have hw : Measurable (fun p => (d p).2.1 i) :=
      (measurable_pi_apply i).comp (measurable_fst.comp (measurable_snd.comp hd))
    have ev : Measurable (fun p => (d p).2.1 i (s p).toNNReal) :=
      eval_path.measurable.comp (hw.prodMk hs)
    have ev0 : Measurable (fun p => (d p).2.1 i 0) :=
      (continuous_eval_const 0).measurable.comp hw
    have ev1 : Measurable (fun p => (d p).2.1 i 1) :=
      (continuous_eval_const 1).measurable.comp hw
    unfold brownBridge
    fun_prop
  have htent : Measurable (fun p => tent (t p)) := time_tent.measurable.comp ht
  have hr (i : Fin 3) : Measurable (fun p => OMA.S_mo_112010.residual ((d p).2.1 i) (t p)) := by
    unfold OMA.S_mo_112010.residual
    exact (hb i t ht).sub (htent.mul (hb i _ measurable_const))
  have h : Measurable (fun p => horizontal x y (d p) (t p) + tent (t p) * z p) := by
    have h0 := hr 0
    unfold horizontal
    fun_prop
  have k : Measurable (fun p => transverse x y (d p) (t p)) := by
    have h1 := hb 1 t ht
    have h2 := hr 2
    unfold transverse
    dsimp only
    fun_prop
  have hm : Measurable (fun p : α => ‖point x y (d p) (z p) (t p)‖) :=
    (Complex.equivRealProdCLM.symm.continuous.measurable.comp (h.prodMk k)).norm
  simp only [area, intervalIntegral.integral_of_le zero_le_one]
  exact hm.stronglyMeasurable.integral_prod_right.measurable

private theorem tent_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ tent t := by
  obtain ⟨hl, hh⟩ := ht
  unfold tent
  have : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

private theorem tent_mid : tent (1/2) = 1 := by norm_num [tent]

private theorem transverse_mid (x y : ℝ) (D : Data) :
    0 < transverse x y D (1/2) := by
  have hv : nonzeroMid D.2.2 ≠ 0 := by
    unfold nonzeroMid
    split <;> simp_all
  unfold transverse OMA.S_mo_112010.residual
  rw [tent_mid]
  simp only [one_mul, sub_self, zero_add]
  exact Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv))

private theorem point_affine (x y : ℝ) (D : Data) (u v a b t : ℝ)
    (hab : a + b = 1) :
    point x y D (a * u + b * v) t = a • point x y D u t + b • point x y D v t := by
  apply Complex.ext
  · simp [point, Complex.real_smul]
    calc
      _ = (a + b) * horizontal x y D t + tent t * (a * u + b * v) := by rw [hab, one_mul]
      _ = _ := by ring
  · simp [point, Complex.real_smul, ← add_mul, hab]

private theorem area_weighted_integral (x y : ℝ) (D : Data) (u v a b : ℝ) :
    (∫ t in (0:ℝ)..1, a * ‖point x y D u t‖ + b * ‖point x y D v t‖) =
      a * area x y D u + b * area x y D v := by
  rw [intervalIntegral.integral_add
    (f := fun t => a * ‖point x y D u t‖) (g := fun t => b * ‖point x y D v t‖)
    ((continuous_const.mul (time_point x y D u).norm).intervalIntegrable _ _)
    ((continuous_const.mul (time_point x y D v).norm).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, area]

private theorem area_convex (x y : ℝ) (D : Data) : ConvexOn ℝ univ (area x y D) := by
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  simp only [smul_eq_mul]
  let f := fun t => ‖point x y D u t‖
  let g := fun t => ‖point x y D v t‖
  have hf : Continuous f := (time_point x y D u).norm
  have hg : Continuous g := (time_point x y D v).norm
  rw [← area_weighted_integral]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((time_point x y D _).norm.intervalIntegrable _ _)
    (((continuous_const.mul hf).add (continuous_const.mul hg)).intervalIntegrable _ _)
  intro t _
  rw [point_affine x y D u v a b t hab]
  change _ ≤ a * ‖point x y D u t‖ + b * ‖point x y D v t‖
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb] using
    norm_add_le (a • point x y D u t) (b • point x y D v t)

private theorem area_mid_lt (x y : ℝ) (D : Data) {u v : ℝ} (huv : u ≠ v) :
    area x y D ((1/2) * u + (1/2) * v) <
      (1/2) * area x y D u + (1/2) * area x y D v := by
  let f := fun t => ‖point x y D u t‖
  let g := fun t => ‖point x y D v t‖
  have hf : Continuous f := (time_point x y D u).norm
  have hg : Continuous g := (time_point x y D v).norm
  rw [← area_weighted_integral]
  unfold area
  have hnorm (t : ℝ) :
      ‖point x y D ((1/2) * u + (1/2) * v) t‖ =
        (1/2) * ‖point x y D u t + point x y D v t‖ := by
    rw [point_affine x y D u v (1/2) (1/2) t (by norm_num), ← smul_add, norm_smul]
    norm_num
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1)
    (time_point x y D _).norm.continuousOn
    ((continuous_const.mul hf).add (continuous_const.mul hg)).continuousOn
  · intro t _
    rw [hnorm]
    dsimp [f, g]
    linarith [norm_add_le (point x y D u t) (point x y D v t)]
  · refine ⟨1/2, by norm_num, ?_⟩
    rw [hnorm]
    dsimp [f, g]
    have hn : ¬ SameRay ℝ (point x y D u (1/2)) (point x y D v (1/2)) := by
      intro h
      have hh := sameRay_iff_norm_smul_eq.mp h
      have him := congrArg Complex.im hh
      simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, point] at him
      have heq : ‖point x y D u (1/2)‖ = ‖point x y D v (1/2)‖ :=
        mul_right_cancel₀ (transverse_mid x y D).ne' him
      rw [← heq] at hh
      have hp : point x y D u (1/2) ≠ 0 := by
        intro hz
        have := congrArg Complex.im hz
        exact (transverse_mid x y D).ne' this
      have hr := congrArg Complex.re hh
      simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hr
      have hr' := mul_left_cancel₀ (norm_ne_zero_iff.mpr hp) hr
      simp only [point, tent_mid, one_mul] at hr'
      exact huv (by linarith)
    linarith [norm_add_lt_of_not_sameRay hn]

private theorem area_bound (x y : ℝ) (D : Data) (z : ℝ) :
    (∫ t in (0:ℝ)..1, tent t) * |z| ≤ area x y D z + area x y D 0 := by
  have h1 := (time_point x y D z).norm
  have h0 := (time_point x y D 0).norm
  rw [area, area, ← intervalIntegral.integral_add
    (h1.intervalIntegrable 0 1) (h0.intervalIntegrable 0 1),
    ← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((time_tent.mul continuous_const).intervalIntegrable _ _)
    ((h1.add h0).intervalIntegrable _ _)
  intro t ht
  have hp : point x y D z t - point x y D 0 t = (↑(tent t * z) : ℂ) := by
    apply Complex.ext <;> simp [point]
  have h := norm_sub_le (point x y D z t) (point x y D 0 t)
  rwa [hp, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (tent_nonneg ht)] at h

private theorem tent_integral_pos : 0 < ∫ t in (0:ℝ)..1, tent t := by
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num : (0 : ℝ) < 1) (continuous_const (y := (0 : ℝ))).continuousOn
    time_tent.continuousOn (fun _ ht => tent_nonneg (Ioc_subset_Icc_self ht))
    ⟨1/2, by norm_num, by rw [tent_mid]; norm_num⟩
  simpa using h

private theorem area_continuous (x y : ℝ) (D : Data) : Continuous (area x y D) := by
  rw [← continuousOn_univ]
  exact ((area_convex x y D).locallyLipschitzOn isOpen_univ).continuousOn

private theorem area_sublevel (x y : ℝ) (D : Data) (a : ℝ) :
    IsCompact {z | area x y D z ≤ a} := by
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  refine ⟨isClosed_le (area_continuous x y D) continuous_const, ?_⟩
  let R := (a + area x y D 0) / (∫ t in (0:ℝ)..1, tent t)
  apply (isCompact_Icc (a := -R) (b := R)).isBounded.subset
  intro z hz
  have hb : |z| ≤ R := by
    apply (le_div_iff₀ tent_integral_pos).2
    rw [mul_comm]
    exact (area_bound x y D z).trans (add_le_add_left hz _)
  exact abs_le.mp hb

private theorem section_eq (x y : ℝ) (D : Data) (a : ℝ) :
    sectionCDF (area x y D) a = normal ((area x y D) ⁻¹' Iic a) := by
  classical
  let C := (area x y D) ⁻¹' Iic a
  change (if C.Nonempty then normal (Icc (sInf C) (sSup C)) else 0) = normal C
  by_cases hC : C.Nonempty
  · have hc : Convex ℝ C := by
      change Convex ℝ {z | area x y D z ≤ a}
      simpa using (area_convex x y D).convex_le a
    have hk : IsCompact C := area_sublevel x y D a
    have he := eq_Icc_csInf_csSup_of_connected_bdd_closed
      ⟨hC, hc.isPreconnected⟩ hk.bddBelow hk.bddAbove hk.isClosed
    rw [if_pos hC, ← he]
  · rw [if_neg hC, not_nonempty_iff_eq_empty.mp hC, measure_empty]

private theorem null_on_of_lower_bound {f : ℝ → ℝ} {T s : Set ℝ} {c : ℝ}
    (hc : 0 < c) (hs : volume s = 0)
    (h : ∀ u ∈ T, ∀ v ∈ T, c * dist u v ≤ dist (f u) (f v)) :
    volume (T ∩ f ⁻¹' s) = 0 := by
  classical
  let g := Function.invFunOn f T
  have hg (b : ℝ) (hb : b ∈ f '' T) : g b ∈ T ∧ f (g b) = b :=
    Function.invFunOn_pos hb
  let K : ℝ≥0 := ⟨1 / c, by positivity⟩
  have hL : LipschitzOnWith K g (s ∩ f '' T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro b hb d hd
    have hh := h (g b) (hg b hb.2).1 (g d) (hg d hd.2).1
    rw [(hg b hb.2).2, (hg d hd.2).2] at hh
    change dist (g b) (g d) ≤ (1 / c) * dist b d
    rwa [one_div, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  have hNull : volume (s ∩ f '' T) = 0 :=
    measure_mono_null inter_subset_left hs
  have hi := hL.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real, hNull, mul_zero] at hi
  apply measure_mono_null _ (le_antisymm hi bot_le)
  intro u hu
  have hfu : f u ∈ f '' T := ⟨u, hu.1, rfl⟩
  refine ⟨f u, ⟨hu.2, hfu⟩, ?_⟩
  have hh := h (g (f u)) (hg (f u) hfu).1 u hu.1
  rw [(hg (f u) hfu).2, dist_self] at hh
  exact dist_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right hh hc) dist_nonneg)

private theorem lower_right {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) {m r : ℝ}
    (hmr : m < r) (hfr : f m < f r) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ Ici r, ∀ v ∈ Ici r,
      c * dist u v ≤ dist (f u) (f v) := by
  let c := (f r - f m) / (r - m)
  have hc : 0 < c := div_pos (sub_pos.mpr hfr) (sub_pos.mpr hmr)
  refine ⟨c, hc, ?_⟩
  suffices hh : ∀ u ∈ Ici r, ∀ v ∈ Ici r, u < v →
      c * dist u v ≤ dist (f u) (f v) by
    intro u hu v hv
    rcases lt_trichotomy u v with h | rfl | h
    · exact hh u hu v hv h
    · simp
    · simpa only [dist_comm u v, dist_comm (f u) (f v)] using hh v hv u hu h
  intro u hu v _ huv
  have hru : r ≤ u := hu
  have hs : c ≤ (f v - f u) / (v - u) := by
    rcases hru.eq_or_lt with h | h
    · subst u
      exact hf.slope_mono_adjacent (mem_univ _) (mem_univ _) hmr huv
    · exact (hf.slope_mono_adjacent (mem_univ _) (mem_univ _) hmr h).trans
        (hf.slope_mono_adjacent (mem_univ _) (mem_univ _) h huv)
  have h := (le_div_iff₀ (sub_pos.mpr huv)).mp hs
  rw [dist_comm u v, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv.le),
    dist_comm (f u) (f v), Real.dist_eq]
  exact h.trans (le_abs_self _)

private theorem lower_left {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) {m l : ℝ}
    (hlm : l < m) (hfl : f m < f l) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ Iic l, ∀ v ∈ Iic l,
      c * dist u v ≤ dist (f u) (f v) := by
  let g := fun t => f (-t)
  have hg : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, ?_⟩
    intro u _ v _ a b ha hb hab
    change f (-(a * u + b * v)) ≤ a * f (-u) + b * f (-v)
    have h := hf.2 (mem_univ (-u)) (mem_univ (-v)) ha hb hab
    have he : -(a * u + b * v) = a * (-u) + b * (-v) := by ring
    rw [he]
    simpa only [smul_eq_mul] using h
  obtain ⟨c, hc, hh⟩ := lower_right hg (neg_lt_neg hlm) (by simpa [g] using hfl)
  refine ⟨c, hc, ?_⟩
  intro u hu v hv
  have hu' : -u ∈ Ici (-l) := by simpa only [mem_Ici, mem_Iic, neg_le_neg_iff] using hu
  have hv' : -v ∈ Ici (-l) := by simpa only [mem_Ici, mem_Iic, neg_le_neg_iff] using hv
  have h := hh (-u) hu' (-v) hv'
  simpa [g] using h

private theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

private theorem radius_limit : Tendsto radius atTop (𝓝 (0 : ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem area_section_null (x y : ℝ) (D : Data) {s : Set ℝ}
    (hs : volume s = 0) : normal (area x y D ⁻¹' s) = 0 := by
  let f := area x y D
  have hk : IsCompact {z | f z ≤ f 0} := area_sublevel x y D (f 0)
  obtain ⟨m, hm, hmin⟩ := hk.exists_isMinOn ⟨0, show f 0 ≤ f 0 from le_rfl⟩
    (area_continuous x y D).continuousOn
  have hle (u : ℝ) : f m ≤ f u := by
    by_cases h : f u ≤ f 0
    · exact hmin h
    · exact (show f m ≤ f 0 from hm).trans (le_of_not_ge h)
  have hlt (u : ℝ) (hu : m ≠ u) : f m < f u := by
    refine lt_of_le_of_ne (hle u) ?_
    intro h
    have hh := area_mid_lt x y D hu
    change f ((1/2) * m + (1/2) * u) < (1/2) * f m + (1/2) * f u at hh
    linarith [hle ((1/2) * m + (1/2) * u)]
  have hr (n : ℕ) : volume (Ici (m + radius n) ∩ f ⁻¹' s) = 0 := by
    have hmr : m < m + radius n := by linarith [radius_pos n]
    obtain ⟨c, hc, hh⟩ := lower_right (area_convex x y D) hmr (hlt _ hmr.ne)
    exact null_on_of_lower_bound hc hs hh
  have hl (n : ℕ) : volume (Iic (m - radius n) ∩ f ⁻¹' s) = 0 := by
    have hlm : m - radius n < m := by linarith [radius_pos n]
    obtain ⟨c, hc, hh⟩ := lower_left (area_convex x y D) hlm (hlt _ hlm.ne')
    exact null_on_of_lower_bound hc hs hh
  have hC : f ⁻¹' s ⊆ {m} ∪
      (⋃ n : ℕ, Ici (m + radius n) ∩ f ⁻¹' s) ∪
      (⋃ n : ℕ, Iic (m - radius n) ∩ f ⁻¹' s) := by
    intro u hu
    rcases lt_trichotomy u m with h | rfl | h
    · right
      have hh : ∀ᶠ n in atTop, radius n < m - u :=
        radius_limit.eventually (gt_mem_nhds (sub_pos.mpr h))
      obtain ⟨n, hn⟩ := hh.exists
      exact mem_iUnion.mpr ⟨n, ⟨by change u ≤ m - radius n; linarith, hu⟩⟩
    · exact Or.inl (Or.inl rfl)
    · left
      right
      have hh : ∀ᶠ n in atTop, radius n < u - m :=
        radius_limit.eventually (gt_mem_nhds (sub_pos.mpr h))
      obtain ⟨n, hn⟩ := hh.exists
      exact mem_iUnion.mpr ⟨n, ⟨by change m + radius n ≤ u; linarith, hu⟩⟩
  apply gaussianReal_absolutelyContinuous 0 (by norm_num : (1 / 4 : ℝ≥0) ≠ 0)
  exact measure_mono_null hC (measure_union_null
    (measure_union_null (measure_singleton m) (measure_iUnion_null_iff.mpr hr))
    (measure_iUnion_null_iff.mpr hl))

private instance normalProb : IsProbabilityMeasure normal := by
  unfold normal
  infer_instance

private theorem law_ac (x y : ℝ) (W : Measure Paths) :
    areaLaw x y W ≪ (volume : Measure ℝ) := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs hnull
  rw [areaLaw, Measure.map_apply (meas_area x y) hs,
    Measure.prod_apply ((meas_area x y) hs)]
  have he (D : Data) :
      normal (Prod.mk D ⁻¹' ((fun p : Data × ℝ => area x y p.1 p.2) ⁻¹' s)) = 0 :=
    area_section_null x y D hnull
  simp only [he, lintegral_zero]

private theorem law_prob (x y : ℝ) (W : Measure Paths) (hW : wiener W) :
    IsProbabilityMeasure (areaLaw x y W) := by
  let : IsProbabilityMeasure W :=
    (hW.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let : IsProbabilityMeasure (environment W) := by
    unfold environment
    infer_instance
  exact Measure.isProbabilityMeasure_map (meas_area x y).aemeasurable

private theorem law_interval (x y : ℝ) (W : Measure Paths) {l r : ℝ} (h : l ≤ r) :
    (∫⁻ D, sectionCDF (area x y D) r - sectionCDF (area x y D) l ∂environment W) =
      areaLaw x y W (Icc l r) := by
  let : NullSingletonClass (areaLaw x y W) :=
    ⟨fun z => law_ac x y W (measure_singleton z)⟩
  have he : areaLaw x y W (Ioc l r) = areaLaw x y W (Icc l r) :=
    measure_congr Ioc_ae_eq_Icc
  rw [← he, areaLaw, Measure.map_apply (meas_area x y) measurableSet_Ioc,
    Measure.prod_apply ((meas_area x y) measurableSet_Ioc)]
  apply lintegral_congr
  intro D
  rw [section_eq, section_eq, ← measure_sdiff
    (preimage_mono (Iic_subset_Iic.mpr h))
    (((area_continuous x y D).measurable measurableSet_Iic).nullMeasurableSet)
    (measure_ne_top normal _)]
  congr 1
  ext z
  simp [and_comm]

private theorem density_eq (x y : ℝ) (W : Measure Paths) (hW : wiener W) :
    (volume : Measure ℝ).withDensity (density x y W) = areaLaw x y W := by
  let := law_prob x y W hW
  have hrad : Tendsto radius atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨radius_limit, Eventually.of_forall radius_pos⟩
  have he : density x y W =ᵐ[(volume : Measure ℝ)]
      (areaLaw x y W).rnDeriv volume := by
    filter_upwards [Besicovitch.ae_tendsto_rnDeriv (areaLaw x y W) (volume : Measure ℝ)]
      with a ha
    unfold density
    apply Tendsto.limsup_eq
    refine (ha.comp hrad).congr (fun n => ?_)
    change areaLaw x y W (Metric.closedBall a (radius n)) /
      volume (Metric.closedBall a (radius n)) = _
    rw [Real.volume_closedBall, Real.closedBall_eq_Icc,
      law_interval x y W (by linarith [radius_pos n])]
  exact (withDensity_congr_ae he).trans (Measure.withDensity_rnDeriv_eq _ _ (law_ac x y W))

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_112010.main := by
  intro x y W _ _ hW
  exact ⟨density_eq x y W hW, law_prob x y W hW⟩
