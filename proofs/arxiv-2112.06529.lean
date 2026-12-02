import OMAStatements.S_arxiv_2112_06529
import Mathlib

namespace OMA.S_arxiv_2112_06529

noncomputable def gg (r t : ℝ) : ℝ := (1 - t ^ r) / (1 - t)

lemma gg_eq_slope (r t : ℝ) : gg r t = slope (fun x : ℝ => x ^ r) 1 t := by
  unfold gg
  rw [slope_def_field]
  simp only [Real.one_rpow]
  rw [← neg_sub t 1, ← neg_sub (t ^ r) 1]
  by_cases h : t - 1 = 0
  · simp [h]
  · rw [neg_div_neg_eq]

lemma gg_mono (r : ℝ) (hr : 1 < r) : StrictMonoOn (gg r) (Set.Ioo 0 1) := by
  intro x hx y hy hxy
  rw [gg_eq_slope, gg_eq_slope, slope_def_field, slope_def_field]
  have hc : StrictConvexOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ r) := strictConvexOn_rpow hr
  have := hc.secant_strict_mono (a := 1) (x := x) (y := y) (by simp) (by simpa using hx.1.le)
    (by simpa using hy.1.le) hx.2.ne hy.2.ne hxy
  simpa using this

lemma gg_bounds (r : ℝ) (hr : 1 < r) {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    1 < gg r t ∧ gg r t < r := by
  obtain ⟨h0, h1⟩ := ht
  have hp : 0 < 1 - t := by linarith
  unfold gg
  constructor
  · rw [lt_div_iff₀ hp]
    have : t ^ r < t ^ (1:ℝ) := Real.rpow_lt_rpow_of_exponent_gt h0 h1 hr
    simp at this; linarith
  · rw [div_lt_iff₀ hp]
    have := one_add_mul_self_lt_rpow_one_add (s := t - 1) (p := r) (by linarith) (by linarith) hr
    simp at this; nlinarith

noncomputable def GG (r : ℝ) : ℝ → ℝ := Function.update (gg r) 1 r

lemma gg_cont (r : ℝ) (hr : 1 < r) {t : ℝ} (ht : t ≠ 1) : ContinuousAt (gg r) t := by
  unfold gg
  refine ContinuousAt.div ?_ ?_ (sub_ne_zero.mpr (Ne.symm ht))
  · exact continuousAt_const.sub (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith)))
  · exact continuousAt_const.sub continuousAt_id

lemma GG_cont (r : ℝ) (hr : 1 < r) : ContinuousOn (GG r) (Set.Icc 0 1) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  by_cases h1 : t = 1
  · subst h1
    unfold GG
    rw [continuousAt_update_same]
    have hd : HasDerivAt (fun x : ℝ => x ^ r) (r * (1:ℝ) ^ (r - 1)) 1 :=
      Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
    have := hasDerivAt_iff_tendsto_slope.mp hd
    simp only [Real.one_rpow, mul_one] at this
    refine this.congr (fun x => ?_)
    rw [gg_eq_slope]
  · have : GG r =ᶠ[nhds t] gg r := by
      filter_upwards [isOpen_ne.mem_nhds h1] with x hx
      simp [GG, Function.update_of_ne hx]
    exact (gg_cont r hr h1).congr this.symm

lemma gg_surj (r : ℝ) (hr : 1 < r) {y : ℝ} (hy : y ∈ Set.Ioo 1 r) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, gg r t = y := by
  have h := intermediate_value_Icc (zero_le_one' ℝ) (GG_cont r hr)
  have h0 : GG r 0 = 1 := by simp [GG, gg, Function.update_of_ne, Real.zero_rpow (by linarith : r ≠ 0)]
  have h1 : GG r 1 = r := by simp [GG]
  rw [h0, h1] at h
  obtain ⟨t, ht, hty⟩ := h ⟨hy.1.le, hy.2.le⟩
  have t0 : t ≠ 0 := by rintro rfl; rw [h0] at hty; linarith [hy.1]
  have t1 : t ≠ 1 := by rintro rfl; rw [h1] at hty; linarith [hy.2]
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 (Ne.symm t0), lt_of_le_of_ne ht.2 t1⟩, ?_⟩
  simpa [GG, Function.update_of_ne t1] using hty

lemma h_eq (p q s : ℝ) (hp : 1 < p) (hpq : p < q) (hs : 0 < s) :
    h p q s = gg ((q - 1) / (p - 1)) (s ^ (p - 1)) := by
  unfold h gg
  have : (p - 1) ≠ 0 := by linarith
  rw [← Real.rpow_mul hs.le]
  congr 3
  field_simp

lemma rpow_mem (a : ℝ) (ha : 0 < a) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    s ^ a ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨Real.rpow_pos_of_pos hs.1 _, Real.rpow_lt_one hs.1.le hs.2 ha⟩

theorem main_aux : ∀ p q : ℝ, 1 < p → p < q →
    StrictMonoOn (h p q) (Set.Ioo 0 1) ∧
      Set.BijOn (h p q) (Set.Ioo 0 1) (Set.Ioo 1 ((q - 1) / (p - 1))) := by
  intro p q hp hpq
  have ha : 0 < p - 1 := by linarith
  have hr : 1 < (q - 1) / (p - 1) := by rw [lt_div_iff₀ ha]; linarith
  set r := (q - 1) / (p - 1)
  have hmono : StrictMonoOn (h p q) (Set.Ioo 0 1) := by
    intro x hx y hy hxy
    rw [h_eq p q x hp hpq hx.1, h_eq p q y hp hpq hy.1]
    exact gg_mono r hr (rpow_mem _ ha hx) (rpow_mem _ ha hy)
      (Real.rpow_lt_rpow hx.1.le hxy ha)
  refine ⟨hmono, ?_, hmono.injOn, ?_⟩
  · intro s hs
    rw [h_eq p q s hp hpq hs.1]
    exact gg_bounds r hr (rpow_mem _ ha hs)
  · intro y hy
    obtain ⟨t, ht, hty⟩ := gg_surj r hr hy
    refine ⟨t ^ (1 / (p - 1)), rpow_mem _ (by positivity) ht, ?_⟩
    rw [h_eq p q _ hp hpq (Real.rpow_pos_of_pos ht.1 _), ← Real.rpow_mul ht.1.le,
      one_div, inv_mul_cancel₀ ha.ne', Real.rpow_one, hty]

end OMA.S_arxiv_2112_06529

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_06529.main := OMA.S_arxiv_2112_06529.main_aux
