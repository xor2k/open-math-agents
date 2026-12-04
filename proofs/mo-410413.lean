import OMAStatements.S_mo_410413

open OMA.S_mo_410413
open Set Filter
open scoped Topology

namespace OMA.Mo410413Proof

lemma quadratic_limit {g : ℝ → ℝ} {c A : ℝ} (hc : 0 < c)
    (hg : ∀ s ∈ ray, HasDerivAt g (deriv g s) s)
    (hzero : deriv g c = 0) (hA : HasDerivAt (deriv g) A c) :
    Tendsto (fun s => (g s - g c) / (s - c)^2) (𝓝[≠] c) (𝓝 (A / 2)) := by
  have hs := (Metric.tendsto_nhdsWithin_nhds.mp hA.tendsto_slope)
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hs (2 * ε) (by linarith)
  refine ⟨min δ c, lt_min hδ hc, ?_⟩
  intro x hx hd
  have hxne : x ≠ c := hx
  have hdx : |x - c| < min δ c := by simpa [Real.dist_eq] using hd
  have hδx := lt_of_lt_of_le hdx (min_le_left δ c)
  have hcx := lt_of_lt_of_le hdx (min_le_right δ c)
  have hxpos : 0 < x := by have := (abs_lt.mp hcx).1; linarith
  have hp (s : ℝ) : HasDerivAt (fun y : ℝ => (y - c)^2) (2 * (s - c)) s := by
    convert ((hasDerivAt_id s).sub_const c).pow 2 using 1 <;> first | rfl | simp [id]
  have mvt {a b : ℝ} (ha : 0 < a) (hab : a < b) :=
    exists_ratio_hasDerivAt_eq_ratio_slope g (deriv g) hab
      (fun z hz => (hg z (ha.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz => hg z (ha.trans hz.1))
      (fun y : ℝ => (y - c)^2) (fun y => 2 * (y - c))
      (fun z _ => (hp z).continuousAt.continuousWithinAt) (fun z _ => hp z)
  have close {z : ℝ} (hzc : z ≠ c) (hz : |z - c| < δ)
      (heq : (x - c)^2 * deriv g z = (g x - g c) * (2 * (z - c))) :
      dist ((g x - g c) / (x - c)^2) (A / 2) < ε := by
    have hzδ : dist z c < δ := by simpa [Real.dist_eq] using hz
    have hh := hbound (x := z) (show z ∈ ({c}ᶜ : Set ℝ) from hzc) hzδ
    rw [slope_def_field, hzero, sub_zero, Real.dist_eq] at hh
    have hquot : (g x - g c) / (x - c)^2 = (deriv g z / (z - c)) / 2 := by
      field_simp [sub_ne_zero.mpr hxne, sub_ne_zero.mpr hzc]
      linarith only [heq]
    rw [hquot, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    linarith
  rcases lt_or_gt_of_ne hxne with hxlt | hxgt
  · obtain ⟨z, hz, heq⟩ := mvt hxpos hxlt
    simp at heq
    refine close (z := z) (ne_of_lt hz.2) ?_ ?_
    · rw [abs_of_neg (sub_neg.mpr hz.2)]
      rw [abs_of_neg (sub_neg.mpr hxlt)] at hδx
      linarith [hz.1]
    · linear_combination -heq
  · obtain ⟨z, hz, heq⟩ := mvt hc hxgt
    simp at heq
    refine close (z := z) (ne_of_gt hz.1) ?_ heq
    · rw [abs_of_pos (sub_pos.mpr hz.1)]
      rw [abs_of_pos (sub_pos.mpr hxgt)] at hδx
      linarith [hz.2]

lemma inverse_chart {q d : ℝ → ℝ} (hq : ∀ s ∈ ray, HasDerivAt q (d s) s)
    (hd : ∀ s ∈ ray, 0 < d s) :
    ∃ r : OpenPartialHomeomorph ℝ ℝ, r.source = ray ∧ r.target = q '' ray ∧
      (⇑r : ℝ → ℝ) = q := by
  classical
  have hcont : ContinuousOn q ray := fun s hs => (hq s hs).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn q ray :=
    strictMonoOn_of_deriv_pos (convex_Ioi _) hcont (fun s hs => by
      rw [(hq s (interior_subset hs)).deriv]
      exact hd s (interior_subset hs))
  let J := q '' ray
  have hb : ∀ {s a b : ℝ}, 0 < a → a < s → s < b → Ioo (q a) (q b) ⊆ J := by
    intro s a b ha has hsb y hy
    have hab := has.trans hsb
    have hsub : Icc a b ⊆ ray := fun z hz => ha.trans_le hz.1
    obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc hab.le (hcont.mono hsub)
      ⟨hy.1.le, hy.2.le⟩
    exact ⟨z, hsub hz, rfl⟩
  have hJ : IsOpen J := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨s, hs, rfl⟩
    have hs' : 0 < s := hs
    have ha : 0 < s / 2 := by linarith
    have has : s / 2 < s := by linarith
    have hsb : s < s + 1 := by linarith
    exact mem_of_superset (Ioo_mem_nhds (hmono ha hs has)
      (hmono hs (show 0 < s + 1 by linarith) hsb)) (hb ha has hsb)
  have hbij : BijOn q ray J := ⟨mapsTo_image _ _, hmono.injOn, fun _ h => h⟩
  let i := Function.invFunOn q ray
  have hi := hbij.invOn_invFunOn
  have himap : MapsTo i J ray := by
    rintro _ ⟨s, hs, rfl⟩
    change Function.invFunOn q ray (q s) ∈ ray
    rwa [hi.1 hs]
  have hicont : ContinuousOn i J := by
    intro y hy
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    let s := i y
    have hs : 0 < s := himap hy
    have hsy : q s = y := hi.2 hy
    let a := s - min (s / 2) (ε / 2)
    let b := s + ε / 2
    have ha : 0 < a := by dsimp [a]; linarith [min_le_left (s / 2) (ε / 2)]
    have hb' : 0 < b := by dsimp [b]; linarith
    have has : a < s := by
      dsimp [a]
      have : 0 < min (s / 2) (ε / 2) := lt_min (by linarith) (by linarith)
      linarith
    have hsb : s < b := by dsimp [b]; linarith
    have hal : q a < y := hsy ▸ hmono ha hs has
    have hbr : y < q b := hsy ▸ hmono hs hb' hsb
    refine ⟨min (y - q a) (q b - y), lt_min (sub_pos.mpr hal) (sub_pos.mpr hbr), ?_⟩
    intro z hz hzy
    rw [Real.dist_eq, abs_lt] at hzy ⊢
    have haz : q a < z := by linarith [min_le_left (y - q a) (q b - y), hzy.1]
    have hzb : z < q b := by linarith [min_le_right (y - q a) (q b - y), hzy.2]
    have hiz : q (i z) = z := hi.2 hz
    have hiaz : a < i z := by
      by_contra! h
      have hh := hmono.monotoneOn (himap hz) ha h
      linarith
    have hizb : i z < b := by
      by_contra! h
      have hh := hmono.monotoneOn hb' (himap hz) h
      linarith
    change -ε < i z - s ∧ i z - s < ε
    constructor
    · dsimp [a] at hiaz
      linarith [min_le_right (s / 2) (ε / 2)]
    · dsimp [b] at hizb
      linarith
  exact ⟨⟨⟨⟨q, i, ray, J, hbij.mapsTo, himap, hi.1, hi.2⟩, hcont, hicont⟩,
    isOpen_Ioi, hJ⟩, rfl, rfl, rfl⟩

lemma minimum_chart {g : ℝ → ℝ} {c A : ℝ} (hc : 0 < c)
    (hg : ∀ s ∈ ray, HasDerivAt g (deriv g s) s)
    (hg' : ContinuousOn (deriv g) ray) (hm : StrictMonoOn (deriv g) ray)
    (hz : deriv g c = 0) (hA : HasDerivAt (deriv g) A c) (hAp : 0 < A) :
    ∃ q d : ℝ → ℝ, ContinuousOn d ray ∧
      (∀ s ∈ ray, HasDerivAt q (d s) s ∧ 0 < d s) ∧
      q c = 0 ∧ ∀ s ∈ ray, g s = g c + (q s)^2 := by
  let q := fun s : ℝ => if s < c then -√(g s - g c) else √(g s - g c)
  let L := √(A / 2)
  let d := fun s : ℝ => if s = c then L else deriv g s / (2 * q s)
  have hL : 0 < L := Real.sqrt_pos.2 (by linarith)
  have hLs : L^2 = A / 2 := Real.sq_sqrt (by linarith)
  have qc : q c = 0 := by simp [q]
  have hneg {s : ℝ} (hs : 0 < s) (hsc : s < c) : deriv g s < 0 :=
    hz ▸ hm hs hc hsc
  have hpos {s : ℝ} (hcs : c < s) : 0 < deriv g s :=
    hz ▸ hm hc (hc.trans hcs) hcs
  have hmin {s : ℝ} (hs : 0 < s) (hne : s ≠ c) : g c < g s := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hanti : StrictAntiOn g (Ioc 0 c) :=
        strictAntiOn_of_deriv_neg (convex_Ioc _ _)
          (fun x hx => (hg x hx.1).continuousAt.continuousWithinAt)
          (fun x hx => by
            rw [interior_Ioc] at hx
            exact hneg hx.1 hx.2)
      exact hanti ⟨hs, h.le⟩ ⟨hc, le_rfl⟩ h
    · have hmono : StrictMonoOn g (Ici c) :=
        strictMonoOn_of_deriv_pos (convex_Ici _)
          (fun x hx => (hg x (hc.trans_le hx)).continuousAt.continuousWithinAt)
          (fun x hx => by
            rw [interior_Ici] at hx
            exact hpos hx)
      exact hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h
  have hqn {s : ℝ} (hs : 0 < s) (h : s < c) : q s < 0 := by
    simpa [q, h] using Real.sqrt_pos.2 (sub_pos.mpr (hmin hs h.ne))
  have hqp {s : ℝ} (h : c < s) : 0 < q s := by
    simpa [q, h.not_gt] using Real.sqrt_pos.2 (sub_pos.mpr (hmin (hc.trans h) h.ne'))
  have qne {s : ℝ} (hs : 0 < s) (hne : s ≠ c) : q s ≠ 0 :=
    (lt_or_gt_of_ne hne).elim (fun h => (hqn hs h).ne) (fun h => (hqp h).ne')
  let R := fun s : ℝ => √((g s - g c) / (s - c)^2)
  have hR : Tendsto R (𝓝[≠] c) (𝓝 L) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp (quadratic_limit hc hg hz hA)
  have qR {s : ℝ} (hs : 0 < s) (hne : s ≠ c) : q s = (s - c) * R s := by
    have hden := sub_ne_zero.mpr hne
    dsimp [R]
    rw [Real.sqrt_div (sub_nonneg.mpr (hmin hs hne).le), Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [show q s = -√(g s - g c) by simp [q, h], abs_of_neg (sub_neg.mpr h)]
      field_simp
    · rw [show q s = √(g s - g c) by simp [q, h.not_gt], abs_of_pos (sub_pos.mpr h)]
      field_simp
  have near : ∀ᶠ s in 𝓝[≠] c, s ∈ ray ∧ s ≠ c :=
    ((isOpen_Ioi.eventually_mem (show c ∈ ray from hc)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  have hqc : HasDerivAt q L c := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    apply hR.congr'
    filter_upwards [near] with s hs
    rw [slope_def_field, qc, sub_zero, qR hs.1 hs.2]
    field_simp [sub_ne_zero.mpr hs.2]
  have hder : ∀ s ∈ ray, HasDerivAt q (d s) s ∧ 0 < d s := by
    intro s hs
    by_cases h : s = c
    · subst s
      simpa [d] using And.intro hqc hL
    · have hroot := (Real.hasDerivAt_sqrt (sub_pos.mpr (hmin hs h)).ne').comp s
          ((hg s hs).sub_const (g c))
      rcases lt_or_gt_of_ne h with hsc | hcs
      · have heq : q =ᶠ[𝓝 s] (fun x => -√(g x - g c)) := by
          filter_upwards [isOpen_Iio.eventually_mem hsc] with x hx
          exact if_pos hx
        have hdd : HasDerivAt q (d s) s := by
          have he : d s = -(1 / (2 * √(g s - g c)) * deriv g s) := by
            simp [d, q, h, hsc, div_eq_mul_inv, mul_comm]
          rw [he]
          exact hroot.neg.congr_of_eventuallyEq heq
        exact ⟨hdd, by
          simp only [d, if_neg h]
          exact div_pos_of_neg_of_neg (hneg hs hsc) (mul_neg_of_pos_of_neg (by norm_num) (hqn hs hsc))⟩
      · have heq : q =ᶠ[𝓝 s] (fun x => √(g x - g c)) := by
          filter_upwards [isOpen_Ioi.eventually_mem hcs] with x hx
          exact if_neg (not_lt_of_gt hx)
        have hdd : HasDerivAt q (d s) s := by
          have he : d s = 1 / (2 * √(g s - g c)) * deriv g s := by
            simp [d, q, h, hcs.not_gt, div_eq_mul_inv, mul_comm]
          rw [he]
          exact hroot.congr_of_eventuallyEq heq
        exact ⟨hdd, by
          simp only [d, if_neg h]
          exact div_pos (hpos hcs) (mul_pos (by norm_num) (hqp hcs))⟩
  have hdc : ContinuousOn d ray := by
    intro s hs
    by_cases h : s = c
    · subst s
      apply ContinuousAt.continuousWithinAt
      apply continuousAt_iff_punctured_nhds.mpr
      have ht := hA.tendsto_slope.div (tendsto_const_nhds.mul hR)
        (mul_ne_zero (show (2 : ℝ) ≠ 0 by norm_num) hL.ne')
      have hval : A / (2 * L) = d c := by
        simp only [d, if_pos rfl]
        apply (div_eq_iff (mul_ne_zero (by norm_num) hL.ne')).2
        nlinarith only [hLs]
      rw [← hval]
      apply ht.congr'
      filter_upwards [near] with x hx
      change slope (deriv g) c x / (2 * R x) = d x
      rw [slope_def_field, hz, sub_zero, show d x = deriv g x / (2 * q x) by simp [d, hx.2],
        qR hx.1 hx.2]
      have hRx : R x ≠ 0 := fun h0 => qne hx.1 hx.2 (by rw [qR hx.1 hx.2, h0, mul_zero])
      field_simp [sub_ne_zero.mpr hx.2, hRx]
    · have ht : ContinuousWithinAt (fun x => deriv g x / (2 * q x)) ray s :=
        (hg' s hs).div (continuousWithinAt_const.mul
          (hder s hs).1.continuousAt.continuousWithinAt) (mul_ne_zero (by norm_num) (qne hs h))
      apply ht.congr_of_eventuallyEq
      · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)] with x hx
        simp [d, hx]
      · simp [d, h]
  refine ⟨q, d, hdc, hder, qc, ?_⟩
  intro s hs
  by_cases h : s = c
  · subst s
    simp [qc]
  · have hh := Real.sq_sqrt (sub_nonneg.mpr (hmin hs h).le)
    by_cases hsc : s < c <;> simp [q, hsc] <;> linarith

lemma make_clock {g : ℝ → ℝ} (hg : ∀ s ∈ ray, positiveSecond g s) :
    ∃ (J : Set ℝ) (w : ℝ → ℝ) (e : OpenPartialHomeomorph ℝ ℝ),
      Convex ℝ J ∧ height J (g ∘ e) ∧ clock J w e := by
  have hd : ∀ s ∈ ray, HasDerivAt g (deriv g s) s := by
    intro s hs
    obtain ⟨a, b, ha, hb, hp⟩ := hg s hs
    rw [ha.deriv]
    exact ha
  have hdd : ∀ s ∈ ray, HasDerivAt (deriv g) (deriv (deriv g) s) s ∧
      0 < deriv (deriv g) s := by
    intro s hs
    obtain ⟨a, b, ha, hb, hp⟩ := hg s hs
    rw [hb.deriv]
    exact ⟨hb, hp⟩
  have hcont : ContinuousOn (deriv g) ray :=
    fun s hs => (hdd s hs).1.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (deriv g) ray :=
    strictMonoOn_of_deriv_pos (convex_Ioi _) hcont (fun s hs => (hdd s (interior_subset hs)).2)
  have shape : ∃ q d : ℝ → ℝ, ContinuousOn d ray ∧
      (∀ s ∈ ray, HasDerivAt q (d s) s ∧ 0 < d s) ∧
      ((∀ s ∈ ray, g s = q s) ∨ (∀ s ∈ ray, g s = -q s) ∨
       ∃ c ∈ ray, q c = 0 ∧ ∀ s ∈ ray, g s = g c + (q s)^2) := by
    by_cases hz : ∃ c ∈ ray, deriv g c = 0
    · obtain ⟨c, hc, hcz⟩ := hz
      obtain ⟨q, d, hdc, hqd, hqc, hs⟩ :=
        minimum_chart hc hd hcont hmono hcz (hdd c hc).1 (hdd c hc).2
      exact ⟨q, d, hdc, hqd, Or.inr (Or.inr ⟨c, hc, hqc, hs⟩)⟩
    · have hne (s : ℝ) (hs : s ∈ ray) : deriv g s ≠ 0 := fun h => hz ⟨s, hs, h⟩
      have hspan := ((convex_Ioi (𝕜 := ℝ) (0 : ℝ)).isPreconnected.image _ hcont).ordConnected
      have hsign {x y : ℝ} (hx : x ∈ ray) (hy : y ∈ ray)
          (hxn : deriv g x < 0) (hyp : 0 < deriv g y) : False := by
        have hmem : (0 : ℝ) ∈ deriv g '' ray :=
          hspan.out ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨hxn.le, hyp.le⟩
        obtain ⟨c, hc, hcz⟩ := hmem
        exact hne c hc hcz
      have h1 : (1 : ℝ) ∈ ray := by norm_num [ray]
      rcases lt_or_gt_of_ne (hne 1 h1) with hn | hp
      · have hall : ∀ s ∈ ray, deriv g s < 0 := by
          intro s hs
          rcases lt_or_gt_of_ne (hne s hs) with h | h
          · exact h
          · exact (hsign h1 hs hn h).elim
        exact ⟨fun s => -g s, fun s => -deriv g s, hcont.neg,
          fun s hs => ⟨(hd s hs).neg, neg_pos.mpr (hall s hs)⟩,
          Or.inr (Or.inl (fun s _ => (neg_neg (g s)).symm))⟩
      · have hall : ∀ s ∈ ray, 0 < deriv g s := by
          intro s hs
          rcases lt_or_gt_of_ne (hne s hs) with h | h
          · exact (hsign hs h1 h hp).elim
          · exact h
        exact ⟨g, deriv g, hcont, fun s hs => ⟨hd s hs, hall s hs⟩,
          Or.inl (fun _ _ => rfl)⟩
  obtain ⟨q, d, hdc, hqd, hshape⟩ := shape
  obtain ⟨r, hrS, hrT, hrq⟩ := inverse_chart (fun s hs => (hqd s hs).1)
    (fun s hs => (hqd s hs).2)
  let J := r.target
  let e := r.symm
  let w := fun t => (d (e t))⁻¹
  have hemap : MapsTo e J ray := by
    rw [← hrS]
    exact r.symm.mapsTo
  have hright (t : ℝ) (ht : t ∈ J) : q (e t) = t := by
    rw [← hrq]
    exact r.right_inv ht
  have hder (t : ℝ) (ht : t ∈ J) : 0 < w t ∧ HasDerivAt e (w t) t := by
    have hh := hqd (e t) (hemap ht)
    exact ⟨inv_pos.mpr hh.2, r.hasDerivAt_symm ht hh.2.ne' (hrq.symm ▸ hh.1)⟩
  have hw : ContinuousOn w J := by
    intro t ht
    exact ((hdc.comp e.continuousOn hemap) t ht).inv₀ (hqd (e t) (hemap ht)).2.ne'
  have hconv : Convex ℝ J := by
    change Convex ℝ r.target
    rw [hrT]
    exact ((convex_Ioi (𝕜 := ℝ) (0 : ℝ)).isPreconnected.image q
      (fun s hs => (hqd s hs).1.continuousAt.continuousWithinAt)).ordConnected.convex
  refine ⟨J, w, e, hconv, ?_, rfl, hrS, hw, hder, ?_⟩
  · rcases hshape with h | h | ⟨c, hc, hcq, h⟩
    · exact Or.inl (fun t ht => (h (e t) (hemap ht)).trans (hright t ht))
    · exact Or.inr (Or.inl (fun t ht => (h (e t) (hemap ht)).trans (congrArg Neg.neg (hright t ht))))
    · have hcr : c ∈ r.source := hrS.symm ▸ hc
      have hrc : r c = 0 := by rw [hrq, hcq]
      have h0 : (0 : ℝ) ∈ J := hrc ▸ r.mapsTo hcr
      exact Or.inr (Or.inr ⟨h0, g c, fun t ht => by
        change g (e t) = _
        rw [h (e t) (hemap ht), hright t ht]⟩)
  · let t₀ := r 1
    have ht₀ : t₀ ∈ J := r.mapsTo (by rw [hrS]; norm_num [ray])
    refine ⟨t₀, ht₀, fun t ht => ?_⟩
    have hsub : uIcc t₀ t ⊆ J := by
      rcases le_total t₀ t with h | h
      · rw [uIcc_of_le h]
        exact (convex_iff_ordConnected.mp hconv).out ht₀ ht
      · rw [uIcc_of_ge h]
        exact (convex_iff_ordConnected.mp hconv).out ht ht₀
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy => (hder y (hsub hy)).2) (hw.mono hsub).intervalIntegrable]
    ring

end OMA.Mo410413Proof

theorem OMA.solution : type_of% @OMA.S_mo_410413.main := by
  intro f n
  constructor
  · rintro ⟨hinner, h, hbij, hh⟩
    obtain ⟨J, w, e, hJ, hheight, hsource, htarget, hw, he, hint⟩ :=
      OMA.Mo410413Proof.make_clock (hh 0 (Nat.zero_le n))
    have hebij : BijOn (⇑e) J ray := by
      rw [← hsource, ← htarget]
      exact e.bijOn
    refine ⟨hinner, J, h ∘ e, w, e, hJ, hbij.comp hebij, hheight,
      ⟨hsource, htarget, hw, he, hint⟩, ?_⟩
    intro k hk
    let g := profile f k ∘ h
    refine ⟨deriv g ∘ e, fun t ht => ?_⟩
    obtain ⟨a, b, ha, hb, hbp⟩ := hh k hk (e t) (hebij.mapsTo ht)
    have hde := (he t ht).2
    have hfirst := ha.comp t hde
    have hsecond := hb.comp t hde
    refine ⟨?_, b * w t, mul_pos hbp (he t ht).1, hsecond⟩
    have ha' : HasDerivAt g a (e t) := ha
    change HasDerivAt (g ∘ ⇑e) (w t * deriv g (e t)) t
    rw [ha'.deriv, mul_comm]
    exact hfirst
  · rintro ⟨hinner, J, σ, w, e, hJ, hσ, hheight, ⟨hsource, htarget, hw, he, hint⟩, hv⟩
    have hebij : BijOn (⇑e.symm) ray J := by
      rw [← hsource, ← htarget]
      exact e.symm.bijOn
    refine ⟨hinner, σ ∘ e.symm, hσ.comp hebij, ?_⟩
    intro k hk
    obtain ⟨v, hkv⟩ := hv k hk
    let g := profile f k ∘ (σ ∘ e.symm)
    have hsymm (s : ℝ) (hs : s ∈ ray) : HasDerivAt e.symm (w (e.symm s))⁻¹ s := by
      have ht := he (e.symm s) (hebij.mapsTo hs)
      exact e.hasDerivAt_symm (htarget.symm ▸ hs) ht.1.ne' ht.2
    have hfirst (s : ℝ) (hs : s ∈ ray) : HasDerivAt g (v (e.symm s)) s := by
      have ht := hebij.mapsTo hs
      have hh := (hkv (e.symm s) ht).1.comp s (hsymm s hs)
      change HasDerivAt g ((w (e.symm s) * v (e.symm s)) * (w (e.symm s))⁻¹) s at hh
      convert hh using 1
      field_simp [(he _ ht).1.ne']
    intro s hs
    have ht := hebij.mapsTo hs
    obtain ⟨a, ha, hva⟩ := (hkv (e.symm s) ht).2
    refine ⟨v (e.symm s), a * (w (e.symm s))⁻¹, hfirst s hs, ?_,
      mul_pos ha (inv_pos.mpr (he _ ht).1)⟩
    apply (hva.comp s (hsymm s hs)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.eventually_mem hs] with x hx
    exact (hfirst x hx).deriv
