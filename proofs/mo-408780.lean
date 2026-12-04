import OMAStatements.S_mo_408780
open OMA.S_mo_408780
open MeasureTheory Set Filter
open scoped Topology

lemma mo408780_small_interval {K : ℕ} (f : Fin K → ℝ → ℝ)
    (hf : ∀ j, IntervalIntegrable (f j) volume 0 1)
    {η L : ℝ} (hη : 0 < η) (hL : 0 < L) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ d < L ∧
      ∀ j, (∫ x in (0 : ℝ)..d, |f j x|) < η := by
  have he : ∀ᶠ d : ℝ in 𝓝[Icc (0 : ℝ) 1] 0,
      ∀ j, (∫ x in (0 : ℝ)..d, |f j x|) < η := by
    apply Filter.eventually_all.mpr
    intro j
    have hc : ContinuousWithinAt (fun d : ℝ => ∫ x in (0 : ℝ)..d, |f j x|)
        (Icc (0 : ℝ) 1) 0 :=
      intervalIntegral.continuousWithinAt_primitive (by simp) (by simpa using (hf j).abs)
    have hmem : Iio η ∈ 𝓝 (∫ x in (0 : ℝ)..0, |f j x|) :=
      Iio_mem_nhds (by simpa using hη)
    exact hc.tendsto hmem
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
  let d := min (min r 1) L / 2
  have hp : 0 < min (min r 1) L := lt_min (lt_min hr zero_lt_one) hL
  have hd : 0 < d := by dsimp [d]; positivity
  have hlt : d < min (min r 1) L := by dsimp [d]; linarith
  have hd1 : d < 1 := (lt_min_iff.mp (lt_min_iff.mp hlt).1).2
  refine ⟨d, hd, hd1, (lt_min_iff.mp hlt).2, hsub ⟨?_, hd.le, hd1.le⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hd]
  exact (lt_min_iff.mp (lt_min_iff.mp hlt).1).1

lemma mo408780_integral_le {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h₁ : IntervalIntegrable f volume 0 a) (h₂ : IntervalIntegrable f volume a b) :
    (∫ x in (0 : ℝ)..a, |f x|) ≤ ∫ x in (0 : ℝ)..b, |f x| := by
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁.abs h₂.abs]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hab fun x _ => abs_nonneg (f x))

lemma mo408780_integral_eq {f : ℝ → ℝ} {d : ℝ} (hd : d ≤ 1) (hf : Continuous f)
    (hz : ∀ x, d ≤ x → f x = 0) :
    (∫ x in (0 : ℝ)..1, |f x|) = ∫ x in (0 : ℝ)..d, |f x| := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.abs.intervalIntegrable 0 d) (hf.abs.intervalIntegrable d 1)]
  have he : (∫ x in d..(1 : ℝ), |f x|) = 0 := by
    calc
      _ = ∫ _ in d..(1 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hd] at hx
        simp [hz x hx.1]
      _ = 0 := by simp
  rw [he, add_zero]

lemma mo408780_bump {d R : ℝ} (hd : 0 < d) (hd1 : d < 1) (hR : 0 < R) :
    ∃ g g' : ℝ → ℝ,
      Continuous g' ∧
      (∀ x, HasDerivAt g (g' x) x) ∧
      (∀ x, x ∉ Ioo (0 : ℝ) 1 → g x = 0) ∧
      (∫ x in (0 : ℝ)..d, |g' x|) = R ∧
      w11Norm g g' ≤ d * R + R := by
  let c : ℝ := d / 2
  let b : ContDiffBump c := ⟨d / 8, d / 4, by positivity, by linarith⟩
  let B : ℝ → ℝ := b
  have hb : ContDiff ℝ 1 B := b.contDiff
  have hbc : Continuous B := hb.continuous
  have hbd : Continuous (deriv B) := hb.continuous_deriv le_rfl
  have hder (x : ℝ) : HasDerivAt B (deriv B x) x :=
    (hb.differentiable (by simp) x).hasDerivAt
  have hbs {x : ℝ} (hx : B x ≠ 0) : |x - c| < d / 4 := by
    have hm : x ∈ Function.support (b : ℝ → ℝ) := hx
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq] at hm
    exact hm
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hcd : c ≤ d := by dsimp [c]; linarith
  have hb0 : B 0 = 0 := by
    by_contra hn
    have he := (abs_lt.mp (hbs hn)).1
    dsimp [c] at he
    linarith
  have hbn : B c ≠ 0 := by
    change c ∈ Function.support (b : ℝ → ℝ)
    rw [b.support_eq]
    exact Metric.mem_ball_self (by change 0 < d / 4; positivity)
  have hbz (x : ℝ) (hx : 3 * d / 4 < x) : B x = 0 := by
    by_contra hn
    have he := (abs_lt.mp (hbs hn)).2
    dsimp [c] at he
    linarith
  have hbdz (x : ℝ) (hx : d ≤ x) : deriv B x = 0 := by
    have hm : 3 * d / 4 < x := by linarith
    have he : B =ᶠ[𝓝 x] (fun _ : ℝ => (0 : ℝ)) :=
      by
        filter_upwards [Ioi_mem_nhds hm] with y hy
        exact hbz y hy
    exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq he).deriv
  let A : ℝ := ∫ x in (0 : ℝ)..d, |deriv B x|
  have hFTC : (∫ x in (0 : ℝ)..c, deriv B x) = B c - B 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x)
      (hbd.intervalIntegrable 0 c)
  have hpos : 0 < A := by
    have he := intervalIntegral.abs_integral_le_integral_abs (f := deriv B)
      (μ := volume) hc0.le
    rw [hFTC, hb0, sub_zero] at he
    exact (abs_pos.mpr hbn).trans_le (he.trans
      (mo408780_integral_le hcd (hbd.intervalIntegrable 0 c)
        (hbd.intervalIntegrable c d)))
  let s := R / A
  have hs : 0 < s := div_pos hR hpos
  let g : ℝ → ℝ := fun x => s * B x
  let g' : ℝ → ℝ := fun x => s * deriv B x
  have hg (x : ℝ) : HasDerivAt g (g' x) x := (hder x).const_mul s
  have hgc : Continuous g := continuous_const.mul hbc
  have hgc' : Continuous g' := continuous_const.mul hbd
  have hg0 : g 0 = 0 := by simp [g, hb0]
  have hmass : (∫ x in (0 : ℝ)..d, |g' x|) = R := by
    simp only [g', abs_mul, abs_of_pos hs, intervalIntegral.integral_const_mul]
    change R / A * A = R
    exact div_mul_cancel₀ _ hpos.ne'
  have hgsmall (x : ℝ) (hx : x ∈ Icc (0 : ℝ) d) : |g x| ≤ R := by
    have hF : (∫ y in (0 : ℝ)..x, g' y) = g x - g 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hg y)
        (hgc'.intervalIntegrable 0 x)
    have he := intervalIntegral.abs_integral_le_integral_abs (f := g') (μ := volume) hx.1
    rw [hF, hg0, sub_zero] at he
    rw [← hmass]
    exact he.trans (mo408780_integral_le hx.2 (hgc'.intervalIntegrable 0 x)
      (hgc'.intervalIntegrable x d))
  have hgint : (∫ x in (0 : ℝ)..d, |g x|) ≤ d * R := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..d, R :=
        intervalIntegral.integral_mono_on hd.le (hgc.abs.intervalIntegrable 0 d)
          (continuous_const.intervalIntegrable 0 d) hgsmall
      _ = _ := by simp [intervalIntegral.integral_const, smul_eq_mul]
  refine ⟨g, g', hgc', hg, ?_, hmass, ?_⟩
  · intro x hx
    have hbzero : B x = 0 := by
      by_contra hn
      obtain ⟨hl, hu⟩ := abs_lt.mp (hbs hn)
      dsimp [c] at hl hu
      exact hx ⟨by linarith, by linarith⟩
    simp [g, hbzero]
  · have hcut := mo408780_integral_eq hd1.le hgc
      (fun x hx => by dsimp [g]; rw [hbz x (by linarith), mul_zero])
    have hcut' := mo408780_integral_eq hd1.le hgc'
      (fun x hx => by simp [g', hbdz x hx])
    rw [w11Norm, hcut, hcut', hmass]
    exact add_le_add_left hgint R

theorem OMA.solution : type_of% @OMA.S_mo_408780.main := by
  intro M hM ε hε hεM K h h' hh
  let R := (M + ε) / 2
  have hεR : ε < R := by dsimp [R]; linarith
  have hRM : R < M := by dsimp [R]; linarith
  have hR : 0 < R := hε.trans hεR
  obtain ⟨d, hd, hd1, hdL, hsmall⟩ :=
    mo408780_small_interval h' (fun j => (hh j).2) (sub_pos.mpr hεR)
      (div_pos (sub_pos.mpr hRM) hR)
  obtain ⟨g, g', hgc, hgd, hgz, hmass, hnorm⟩ := mo408780_bump hd hd1 hR
  refine ⟨g, g', hgc, hgd, hgz, hnorm.trans_lt ?_, ?_⟩
  · have hm := (lt_div_iff₀ hR).mp hdL
    linarith
  · intro j
    have hi₀ : IntervalIntegrable (h' j) volume 0 d := (hh j).2.mono_set (by
      rw [uIcc_of_le hd.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_right hd1.le)
    have hi₁ : IntervalIntegrable (h' j) volume d 1 := (hh j).2.mono_set (by
      rw [uIcc_of_le hd1.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc_left hd.le)
    have hi := ((hgc.intervalIntegrable 0 d).sub hi₀).abs
    have hm := intervalIntegral.integral_mono_on hd.le (hgc.abs.intervalIntegrable 0 d)
      (hi.add hi₀.abs) (fun x _ => by
        calc
          |g' x| = |(g' x - h' j x) + h' j x| := by ring_nf
          _ ≤ |g' x - h' j x| + |h' j x| := abs_add_le _ _)
    rw [hmass, intervalIntegral.integral_add hi hi₀.abs] at hm
    have hle := mo408780_integral_le hd1.le
      ((hgc.intervalIntegrable 0 d).sub hi₀) ((hgc.intervalIntegrable d 1).sub hi₁)
    have hnon : 0 ≤ ∫ x in (0 : ℝ)..1, |g x - h j x| :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
    have hj := hsmall j
    unfold w11Dist
    linarith
