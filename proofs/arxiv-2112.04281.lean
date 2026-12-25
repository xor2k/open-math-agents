import OMAStatements.S_arxiv_2112_04281
import Mathlib

namespace OMA_Helpers
open Filter Topology Set OMA.S_arxiv_2112_04281

lemma mono_orbit {f g : ℝ → ℝ → ℝ} {r : ℝ} {th z : ℝ → ℝ} {S S' : Set ℝ}
    (h : IsOrbit f g r th z S) (hS : S' ⊆ S) : IsOrbit f g r th z S' := fun t ht =>
  ⟨(h t (hS ht)).1.mono hS, (h t (hS ht)).2.1.mono hS, (h t (hS ht)).2.2⟩

lemma grow {h h' : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt h (h' t) (Icc a b) t)
    (hm : ∀ t ∈ Icc a b, m ≤ h' t) : m * (b - a) ≤ h b - h a := by
  have key : ∀ t ∈ interior (Icc a b), HasDerivAt h (h' t) t := fun t ht =>
    (hd t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.1 ht)
  refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc a b)
    (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (key t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => ?_) a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
  rw [(key t ht).deriv]
  exact hm t (interior_subset ht)

lemma cont_sec {f : ℝ → ℝ → ℝ} (h : ContDiff ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2)) (r : ℝ) :
    ContDiff ℝ 1 (f r) :=
  h.comp (contDiff_const.prodMk contDiff_id)

lemma posmin {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hp : ∀ z ∈ Icc a b, 0 < g z) :
    ∃ m > 0, ∀ z ∈ Icc a b, m ≤ g z := by
  rcases (Icc a b).eq_empty_or_nonempty with h | h
  · exact ⟨1, one_pos, by simp [h]⟩
  · obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn h hg.continuousOn
    exact ⟨g x, hp x hx, fun z hz => hmin hz⟩

lemma rest {g z : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {a b c s : ℝ} (hc : c ∈ Icc (-2 : ℝ) 2)
    (hgc : g c = 0) (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z (g (z t)) (Icc a b) t)
    (hzm : ∀ t ∈ Icc a b, z t ∈ Icc (-2 : ℝ) 2) (hs : s ∈ Icc a b) (hzs : z s = c) :
    ∀ t ∈ Icc a b, z t = c := by
  obtain ⟨K, hK⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (-2 : ℝ) 2) isCompact_Icc
  have hcont : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  intro t ht
  rcases le_total s t with h | h
  · refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => g) (s := fun _ => Icc (-2 : ℝ) 2)
      (K := K) (f := z) (g := fun _ => c) (a := s) (b := b) (fun _ _ => hK)
      (hcont.mono (Icc_subset_Icc_left hs.1)) (fun u hu => ?_)
      (fun u hu => hzm u ⟨hs.1.trans hu.1, hu.2.le⟩) continuousOn_const (fun u hu => ?_)
      (fun _ _ => hc) hzs ⟨h, ht.2⟩
    · exact (hz u ⟨hs.1.trans hu.1, hu.2.le⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsGE hu.2) (Icc_subset_Icc_left (hs.1.trans hu.1)))
    · simp only [hgc]; exact hasDerivWithinAt_const _ _ _
  · refine ODE_solution_unique_of_mem_Icc_left (v := fun _ => g) (s := fun _ => Icc (-2 : ℝ) 2)
      (K := K) (f := z) (g := fun _ => c) (a := a) (b := s) (fun _ _ => hK)
      (hcont.mono (Icc_subset_Icc_right hs.2)) (fun u hu => ?_)
      (fun u hu => hzm u ⟨hu.1.le, hu.2.trans hs.2⟩) continuousOn_const (fun u hu => ?_)
      (fun _ _ => hc) hzs ⟨ht.1, h⟩
    · exact (hz u ⟨hu.1.le, hu.2.trans hs.2⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (Icc_mem_nhdsLE hu.1) (Icc_subset_Icc_right (hu.2.trans hs.2)))
    · simp only [hgc]; exact hasDerivWithinAt_const _ _ _

lemma toTop {h h' : ℝ → ℝ} {m N : ℝ} (hm : 0 < m)
    (hd : ∀ t ∈ Ici N, HasDerivWithinAt h (h' t) (Ici N) t)
    (hb : ∀ t ∈ Ici N, m ≤ h' t) : Tendsto h atTop atTop := by
  have h1 : Tendsto (fun t => m * (t - N) + h N) atTop atTop :=
    tendsto_atTop_add_const_right _ _
      ((tendsto_atTop_add_const_right _ (-N) tendsto_id).const_mul_atTop hm)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop N] with t ht
  have := grow (h := h) (h' := h') (m := m) ht
    (fun u hu => (hd u hu.1).mono Icc_subset_Ici_self) (fun u hu => hb u hu.1)
  linarith

lemma mirror {f g : ℝ → ℝ → ℝ} (H : IsWilson f g) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 3) (hr2 : r ≠ 2)
    {th z : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (ho : IsOrbit f g r th z (Icc 0 T)) (h0 : z 0 = -2)
    (h1 : z T = 2) : th T = th 0 := by
  have hf := (cont_sec H.smooth_f r).continuous
  have hg := (cont_sec H.smooth_g r).continuous
  have hne : ∀ x ∈ Icc (-2 : ℝ) 2, g r x ≠ 0 := fun x hx h => hr2 ((H.zero_g r hr x hx).1 h).1
  have hzc : ContinuousOn z (Icc 0 T) := fun t ht => (ho t ht).2.1.continuousWithinAt
  have hthc : ContinuousOn th (Icc 0 T) := fun t ht => (ho t ht).1.continuousWithinAt
  have e1 : ∫ t in (0:ℝ)..T, f r (z t) = th T - th 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hthc
      (fun t ht => (ho t (Ioo_subset_Icc_self ht)).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)) ?_
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hT]
    exact hf.comp_continuousOn hzc
  have e2 : ∫ t in (0:ℝ)..T, ((fun x => f r x / g r x) ∘ z) t * g r (z t)
      = ∫ x in (z 0)..(z T), f r x / g r x := by
    refine intervalIntegral.integral_comp_mul_deriv'' ?_ ?_ ?_ ?_
    · rwa [uIcc_of_le hT]
    · intro t ht
      rw [min_eq_left hT, max_eq_right hT] at ht
      exact ((ho t (Ioo_subset_Icc_self ht)).2.1.hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
    · rw [uIcc_of_le hT]
      exact hg.comp_continuousOn hzc
    · rw [uIcc_of_le hT]
      refine hf.continuousOn.div hg.continuousOn ?_
      rintro _ ⟨t, ht, rfl⟩
      exact hne _ (ho t ht).2.2
  have e3 : ∫ t in (0:ℝ)..T, ((fun x => f r x / g r x) ∘ z) t * g r (z t)
      = ∫ t in (0:ℝ)..T, f r (z t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hT] at ht
    exact div_mul_cancel₀ _ (hne _ (ho t ht).2.2)
  have e4 : ∫ x in (-2:ℝ)..2, f r (-x) / g r (-x) = ∫ x in (-2:ℝ)..2, f r x / g r x := by
    have := intervalIntegral.integral_comp_neg (a := (-2:ℝ)) (b := 2) (fun x => f r x / g r x)
    simpa using this
  have e5 : ∫ x in (-2:ℝ)..2, f r (-x) / g r (-x) = - ∫ x in (-2:ℝ)..2, f r x / g r x := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    simp only [H.odd_f r hr x hx, H.even_g r hr x hx, neg_div]
  rw [h0, h1] at e2
  linarith

lemma trapped {f g : ℝ → ℝ → ℝ} (H : IsWilson f g) {th z : ℝ → ℝ}
    (ho : IsOrbit f g 2 th z (Ici 0)) (h0 : z 0 < -1) :
    (∀ t, 0 ≤ t → z t < -1) ∧ Tendsto z atTop (𝓝 (-1)) ∧
      Tendsto (fun t => |th t|) atTop atTop := by
  have hr : (2:ℝ) ∈ Icc (1 : ℝ) 3 := by norm_num
  have hm1 : (-1:ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num
  have hg := cont_sec H.smooth_g 2
  have hf := (cont_sec H.smooth_f 2).continuous
  have hlt : ∀ t, 0 ≤ t → z t < -1 := by
    intro t ht
    by_contra hcon
    push Not at hcon
    have ho' := mono_orbit ho (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)
    obtain ⟨s, hs, hzs⟩ := intermediate_value_Icc ht
      (fun u hu => (ho' u hu).2.1.continuousWithinAt) ⟨h0.le, hcon⟩
    have := rest hg hm1 ((H.zero_g 2 hr _ hm1).2 ⟨rfl, Or.inr rfl⟩) (fun u hu => (ho' u hu).2.1)
      (fun u hu => (ho' u hu).2.2) hs hzs 0 ⟨le_rfl, ht⟩
    linarith
  have hmono : ∀ s t, 0 ≤ s → s ≤ t → z s ≤ z t := by
    intro s t hs hst
    have ho' := mono_orbit ho (fun u hu => hs.trans hu.1 : Icc s t ⊆ Ici 0)
    have := grow (m := 0) hst (fun u hu => (ho' u hu).2.1)
      (fun u hu => H.nonneg_g 2 hr _ (ho' u hu).2.2)
    linarith
  have hlim : Tendsto z atTop (𝓝 (-1)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have : ∃ t, 0 ≤ t ∧ -1 - ε < z t := by
      by_contra hcon
      push Not at hcon
      obtain ⟨m, hm, hmin⟩ := posmin (g := g 2) (a := -2) (b := -1 - ε) hg.continuous (by
        intro x hx
        have hx' : x ∈ Icc (-2:ℝ) 2 := ⟨hx.1, by linarith [hx.2]⟩
        refine lt_of_le_of_ne (H.nonneg_g 2 hr x hx') fun h => ?_
        rcases ((H.zero_g 2 hr x hx').1 h.symm).2 with h | h <;> linarith [hx.2])
      have := toTop hm (fun u hu => (ho u hu).2.1)
        (fun u hu => hmin _ ⟨(ho u hu).2.2.1, hcon u hu⟩)
      obtain ⟨t, ht, ht0⟩ := ((this.eventually_ge_atTop 0).and (eventually_ge_atTop 0)).exists
      linarith [hlt t ht0]
    obtain ⟨N, hN, hzN⟩ := this
    refine ⟨N, fun t ht => ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hmono N t hN ht, hlt t (hN.trans ht)]
  refine ⟨hlt, hlim, ?_⟩
  have hf1 : f 2 (-1) ≠ 0 := by
    rw [H.odd_f 2 hr 1 (by norm_num)]
    exact neg_ne_zero.2 H.circle_f
  have hfl : Tendsto (fun t => f 2 (z t)) atTop (𝓝 (f 2 (-1))) := (hf.tendsto _).comp hlim
  rcases lt_or_gt_of_ne hf1 with h | h
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (hfl.eventually_lt_const (by linarith : f 2 (-1) < f 2 (-1) / 2))
    have ho' := mono_orbit ho (fun u hu => (le_max_right N 0).trans hu : Ici (max N 0) ⊆ Ici 0)
    have := toTop (h := fun t => - th t) (h' := fun t => - f 2 (z t)) (m := - (f 2 (-1) / 2))
      (N := max N 0) (by linarith) (fun u hu => (ho' u hu).1.neg)
      (fun u hu => by linarith [hN u ((le_max_left N 0).trans hu)])
    exact tendsto_atTop_mono (fun t => neg_le_abs _) this
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (hfl.eventually_const_lt (by linarith : f 2 (-1) / 2 < f 2 (-1)))
    have ho' := mono_orbit ho (fun u hu => (le_max_right N 0).trans hu : Ici (max N 0) ⊆ Ici 0)
    have := toTop (h := th) (h' := fun t => f 2 (z t)) (m := f 2 (-1) / 2)
      (N := max N 0) (by linarith) (fun u hu => (ho' u hu).1)
      (fun u hu => by linarith [hN u ((le_max_left N 0).trans hu)])
    exact tendsto_atTop_mono (fun t => le_abs_self _) this

lemma closed {f g : ℝ → ℝ → ℝ} (H : IsWilson f g) {r : ℝ} (hr : r ∈ Icc (1 : ℝ) 3)
    {th z : ℝ → ℝ} (ho : IsOrbit f g r th z (Ici 0)) {T : ℝ} (hT : 0 < T) (hz : z T = z 0) :
    r = 2 ∧ (z 0 = 1 ∨ z 0 = -1) := by
  have h0 := ho 0 (mem_Ici.2 le_rfl)
  refine (H.zero_g r hr _ h0.2.2).1 ?_
  have hmono : ∀ s t, 0 ≤ s → s ≤ t → z s ≤ z t := by
    intro s t hs hst
    have ho' := mono_orbit ho (fun u hu => hs.trans hu.1 : Icc s t ⊆ Ici 0)
    have := grow (m := 0) hst (fun u hu => (ho' u hu).2.1)
      (fun u hu => H.nonneg_g r hr _ (ho' u hu).2.2)
    linarith
  have hc : ∀ t ∈ Icc 0 T, z t = z 0 := fun t ht =>
    le_antisymm (hz ▸ hmono t T ht.1 ht.2) (hmono 0 t le_rfl ht.1)
  have d1 := h0.2.1.mono (Icc_subset_Ici_self : Icc 0 T ⊆ Ici 0)
  have d2 : HasDerivWithinAt z 0 (Icc 0 T) 0 :=
    (hasDerivWithinAt_const (0:ℝ) (Icc 0 T) (z 0)).congr hc rfl
  exact (uniqueDiffOn_Icc hT 0 ⟨le_rfl, hT.le⟩).eq_deriv _ d1 d2

lemma circles {f g : ℝ → ℝ → ℝ} (H : IsWilson f g) {th z : ℝ → ℝ}
    (ho : IsOrbit f g 2 th z (Ici 0)) (h0 : z 0 = 1 ∨ z 0 = -1) :
    ∃ T > 0, z T = z 0 ∧ ∃ n : ℤ, th T = th 0 + 2 * Real.pi * n := by
  have hr : (2:ℝ) ∈ Icc (1 : ℝ) 3 := by norm_num
  have hz0 := (ho 0 (mem_Ici.2 le_rfl)).2.2
  have ha : f 2 (z 0) ≠ 0 := by
    rcases h0 with h | h <;> rw [h]
    · exact H.circle_f
    · rw [H.odd_f 2 hr 1 (by norm_num)]
      exact neg_ne_zero.2 H.circle_f
  have hc : ∀ t, 0 ≤ t → z t = z 0 := by
    intro t ht
    have ho' := mono_orbit ho (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)
    exact rest (cont_sec H.smooth_g 2) hz0 ((H.zero_g 2 hr _ hz0).2 ⟨rfl, h0⟩)
      (fun u hu => (ho' u hu).2.1) (fun u hu => (ho' u hu).2.2) ⟨le_rfl, ht⟩ rfl t ⟨ht, le_rfl⟩
  have hth : ∀ t, 0 ≤ t → th t = th 0 + f 2 (z 0) * t := by
    intro t ht
    have ho' := mono_orbit ho (Icc_subset_Ici_self : Icc 0 t ⊆ Ici 0)
    have h1 := grow (m := f 2 (z 0)) ht (fun u hu => (ho' u hu).1)
      (fun u hu => by rw [hc u hu.1])
    have h2 := grow (h := fun t => - th t) (h' := fun t => - f 2 (z t)) (m := - f 2 (z 0)) ht
      (fun u hu => (ho' u hu).1.neg) (fun u hu => by rw [hc u hu.1])
    linarith
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne ha with h | h
  · have hT : 0 < 2 * Real.pi / (- f 2 (z 0)) := div_pos (by linarith) (by linarith)
    refine ⟨_, hT, hc _ hT.le, -1, ?_⟩
    rw [hth _ hT.le]
    push_cast
    field_simp
  · have hT : 0 < 2 * Real.pi / (f 2 (z 0)) := div_pos (by linarith) h
    refine ⟨_, hT, hc _ hT.le, 1, ?_⟩
    rw [hth _ hT.le]
    push_cast
    field_simp

lemma exists_wilson : ∃ f g, IsWilson f g := by
  refine ⟨fun _ z => z, fun r z => (r - 2) ^ 2 + (z ^ 2 - 1) ^ 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop
  · intros; rfl
  · intros; ring
  · intros; positivity
  · intro r _ z _
    constructor
    · intro h
      have h1 : (r - 2) ^ 2 = 0 := by nlinarith [sq_nonneg (r - 2), sq_nonneg (z ^ 2 - 1)]
      have h2 : (z ^ 2 - 1) ^ 2 = 0 := by nlinarith [sq_nonneg (r - 2), sq_nonneg (z ^ 2 - 1)]
      have h3 := pow_eq_zero_iff (two_ne_zero) |>.1 h1
      have h4 := pow_eq_zero_iff (two_ne_zero) |>.1 h2
      have h5 : (z - 1) * (z + 1) = 0 := by linarith
      refine ⟨by linarith, ?_⟩
      rcases mul_eq_zero.1 h5 with h | h
      · left; linarith
      · right; linarith
    · rintro ⟨rfl, rfl | rfl⟩ <;> norm_num
  · norm_num

end OMA_Helpers

open Filter Topology Set OMA.S_arxiv_2112_04281 OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2112_04281.main := by
  refine ⟨exists_wilson, fun f g H r hr => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro th z T hT ho h0 h1
    have hr2 : r ≠ 2 := by
      rintro rfl
      have hm1 : (-1:ℝ) ∈ Icc (-2 : ℝ) 2 := by norm_num
      obtain ⟨s, hs, hzs⟩ := intermediate_value_Icc hT
        (fun u hu => (ho u hu).2.1.continuousWithinAt)
        (show (-1:ℝ) ∈ Icc (z 0) (z T) by rw [h0, h1]; exact hm1)
      have := rest (cont_sec H.smooth_g 2) hm1 ((H.zero_g 2 hr _ hm1).2 ⟨rfl, Or.inr rfl⟩)
        (fun u hu => (ho u hu).2.1) (fun u hu => (ho u hu).2.2) hs hzs T ⟨hT, le_rfl⟩
      linarith
    exact ⟨hr2, mirror H hr hr2 hT ho h0 h1⟩
  · intro hr2
    obtain ⟨m, hm, hmin⟩ := posmin (g := g r) (a := -2) (b := 2)
      (cont_sec H.smooth_g r).continuous (fun x hx =>
        lt_of_le_of_ne (H.nonneg_g r hr x hx) fun h => hr2 ((H.zero_g r hr x hx).1 h.symm).1)
    refine ⟨4 / m, fun th z T hT ho => ?_⟩
    have := grow hT (fun u hu => (ho u hu).2.1) (fun u hu => hmin _ (ho u hu).2.2)
    rw [le_div_iff₀ hm]
    linarith [(ho 0 ⟨le_rfl, hT⟩).2.2.1, (ho T ⟨hT, le_rfl⟩).2.2.2]
  · rintro rfl th z ho h0
    exact trapped H ho h0
  · intro th z ho
    constructor
    · rintro ⟨T, hT, hz, -⟩
      exact closed H hr ho hT hz
    · rintro ⟨rfl, h0⟩
      exact circles H ho h0
