import OMAStatements.S_mo_497372

/-!
The planar shells of (1-(x^2+y^4)/2) at level (1-r^4/2) have area of
order (r^3), while their normalized variance in the (y) direction is
of order (r^2).
-/

open Set MeasureTheory
open scoped ContDiff BigOperators

namespace Mo497372

open OMA.S_mo_497372

noncomputable section

private abbrev Plane := Vec 2

private def profile (z : Plane) : ℝ := (z 0)^2 + (z 1)^4

private def peak (z : Plane) : ℝ := 1 - profile z / 2

private theorem eq_pair (z : Plane) : ![z 0, z 1] = z := by
  ext i
  fin_cases i <;> rfl

private theorem profile_pair (x y : ℝ) : profile ![x, y] = x^2 + y^4 := rfl

private theorem profile_contDiff : ContDiff ℝ ∞ profile := by
  unfold profile
  fun_prop

private theorem peak_contDiff : ContDiff ℝ ∞ peak := by
  unfold peak
  exact contDiff_const.sub (profile_contDiff.div_const 2)

private theorem profile_pos {z : Plane} (hz : z ≠ 0) : 0 < profile z := by
  have h : (z 0)^2 ≠ 0 ∨ (z 1)^4 ≠ 0 := by
    by_contra! h
    apply hz
    ext i
    fin_cases i
    · exact by_contra fun hn => pow_ne_zero _ hn h.1
    · exact by_contra fun hn => pow_ne_zero _ hn h.2
  have hx : 0 ≤ (z 0)^2 := sq_nonneg _
  have hy : 0 ≤ (z 1)^4 := by positivity
  unfold profile
  rcases h with h | h <;> positivity

private theorem mem_disk {z : Plane} :
    z ∈ disk 2 ↔ (z 0)^2 + (z 1)^2 < 1 := by
  simp [disk, Fin.sum_univ_two]

private theorem disk_of_profile_le {z : Plane} (h : profile z ≤ 1/5) :
    z ∈ disk 2 := by
  rw [mem_disk]
  have hx : 0 ≤ (z 0)^2 := sq_nonneg _
  have hy : 0 ≤ (z 1)^4 := by positivity
  have hy' : (z 1)^4 = ((z 1)^2)^2 := by ring
  unfold profile at h
  have hylt : (z 1)^2 < 1/2 := by
    by_contra! hn
    have := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/2) hn
    nlinarith
  linarith

private theorem peak_bounds {z : Plane} (hd : z ∈ disk 2) (hz : z ≠ 0) :
    0 < peak z ∧ peak z < 1 := by
  rw [mem_disk] at hd
  have hy : (z 1)^2 < 1 := by nlinarith [sq_nonneg (z 0)]
  have hy4 : (z 1)^4 ≤ (z 1)^2 := by
    nlinarith [mul_nonneg (sq_nonneg (z 1)) (sub_nonneg.mpr hy.le)]
  have hp := profile_pos hz
  unfold peak profile at *
  constructor <;> linarith

private theorem shell_eq {τ : ℝ} (hτ : 9/10 < τ) :
    shell peak τ = profile ⁻¹' Ioo (1 - τ) (2 * (1 - τ)) := by
  ext z
  change (z ∈ disk 2 ∧ τ < 1 - profile z / 2 ∧
    1 - profile z / 2 < (τ+1)/2) ↔
    (1 - τ < profile z ∧ profile z < 2 * (1 - τ))
  constructor
  · rintro ⟨_, h₁, h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩
    exact ⟨disk_of_profile_le (by linarith), by linarith, by linarith⟩

private def dilation (s : ℝ) (z : Plane) : Plane := ![s^2 * z 0, s * z 1]

private theorem profile_dilation (s : ℝ) (z : Plane) :
    profile (dilation s z) = s^4 * profile z := by
  rw [dilation, profile_pair]
  unfold profile
  ring

private theorem shell_connected {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IsConnected (profile ⁻¹' Ioo a b) := by
  have hplane : IsConnected ({0}ᶜ : Set Plane) :=
    isConnected_compl_singleton_of_one_lt_rank (by simp [Plane]) 0
  let scale : Plane × ℝ → ℝ := fun p => √(√(p.2 / profile p.1))
  let F : Plane × ℝ → Plane := fun p => dilation (scale p) p.1
  let D : Set (Plane × ℝ) := ({0}ᶜ : Set Plane) ×ˢ Ioo a b
  have hc : ContinuousOn F D := by
    have hscale : ContinuousOn scale D := by
      apply Real.continuous_sqrt.comp_continuousOn
      apply Real.continuous_sqrt.comp_continuousOn
      exact continuous_snd.continuousOn.div
        (profile_contDiff.continuous.comp continuous_fst).continuousOn
        (fun p hp => (profile_pos (by simpa using hp.1)).ne')
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · change ContinuousOn (fun p : Plane × ℝ => (scale p)^2 * p.1 0) D
      exact (hscale.pow 2).mul ((continuous_apply 0).comp continuous_fst).continuousOn
    · change ContinuousOn (fun p : Plane × ℝ => scale p * p.1 1) D
      exact hscale.mul ((continuous_apply 1).comp continuous_fst).continuousOn
  have himg : F '' D = profile ⁻¹' Ioo a b := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp₁ : 0 < profile p.1 := profile_pos (by simpa using hp.1)
      have hp₂ : p.2 ∈ Ioo a b := hp.2
      have hscale : (scale p)^4 = p.2 / profile p.1 := by
        change (√(√(p.2 / profile p.1)))^4 = _
        rw [show (4:ℕ) = 2*2 by decide, pow_mul,
          Real.sq_sqrt (Real.sqrt_nonneg _),
          Real.sq_sqrt (div_nonneg (ha.trans hp₂.1).le hp₁.le)]
      change profile (dilation (scale p) p.1) ∈ Ioo a b
      rw [profile_dilation, hscale, div_mul_cancel₀ _ hp₁.ne']
      exact hp₂
    · intro hz
      have hz' : profile z ∈ Ioo a b := hz
      have hp : 0 < profile z := ha.trans hz'.1
      have hn : z ≠ 0 := by
        rintro rfl
        norm_num [profile] at hp
      refine ⟨(z, profile z), ⟨by simpa using hn, hz'⟩, ?_⟩
      have hs : scale (z, profile z) = 1 := by simp [scale, hp.ne']
      change dilation (scale (z, profile z)) z = z
      rw [hs]
      simpa [dilation] using eq_pair z
  rw [← himg]
  exact (hplane.prod (isConnected_Ioo hab)).image F hc

private theorem derivative_ne {z : Plane} (hz : z ≠ 0) : fderiv ℝ peak z ≠ 0 := by
  have h := ((((hasFDerivAt_apply (𝕜 := ℝ) 0 z).pow 2).add
    ((hasFDerivAt_apply (𝕜 := ℝ) 1 z).pow 4)).mul_const (2⁻¹ : ℝ)).const_sub 1
  have heq : fderiv ℝ peak z z = -((z 0)^2 + 2 * (z 1)^4) := by
    unfold peak profile
    simp only [div_eq_mul_inv]
    rw [show fderiv ℝ (fun w : Plane => 1 - (w 0 ^ 2 + w 1 ^ 4) * 2⁻¹) z = _ by
      simpa only [Pi.add_apply] using h.fderiv]
    simp [nsmul_eq_mul]
    ring
  intro hn
  have hp := profile_pos hz
  have hy : 0 ≤ (z 1)^4 := by positivity
  unfold profile at hp
  rw [hn, zero_apply] at heq
  linarith

private theorem shell_hypotheses {τ : ℝ} (hτ : τ ∈ Ioo (9/10 : ℝ) 1) :
    IsConnected (shell peak τ) ∧ closure (shell peak τ) ⊆ disk 2 ∧
      ∀ z ∈ frontier (shell peak τ), fderiv ℝ peak z ≠ 0 := by
  have hcl : closure (shell peak τ) ⊆
      profile ⁻¹' Icc (1-τ) (2*(1-τ)) := by
    apply closure_minimal _ (isClosed_Icc.preimage profile_contDiff.continuous)
    rw [shell_eq hτ.1]
    exact preimage_mono Ioo_subset_Icc_self
  refine ⟨?_, ?_, ?_⟩
  · rw [shell_eq hτ.1]
    exact shell_connected (by linarith [hτ.2]) (by linarith [hτ.2])
  · intro z hz
    have hp : profile z ≤ 2*(1-τ) := (hcl hz).2
    exact disk_of_profile_le (by linarith [hτ.1])
  · intro z hz
    apply derivative_ne
    have hp : 1-τ ≤ profile z := (hcl (frontier_subset_closure hz)).1
    rintro rfl
    norm_num [profile] at hp
    linarith [hτ.2]

private def box (a b c d : ℝ) : Set Plane :=
  univ.pi (fun i => Ioo (![a, c] i) (![b, d] i))

private theorem mem_box {a b c d : ℝ} {z : Plane} :
    z ∈ box a b c d ↔ z 0 ∈ Ioo a b ∧ z 1 ∈ Ioo c d := by
  simp [box, Set.mem_pi, Fin.forall_fin_two]

private theorem box_measurable (a b c d : ℝ) : MeasurableSet (box a b c d) :=
  MeasurableSet.pi finite_univ.countable (fun _ _ => measurableSet_Ioo)

private theorem box_subset_closed (a b c d : ℝ) :
    box a b c d ⊆ Icc ![a, c] ![b, d] := by
  rw [← pi_univ_Icc]
  exact pi_mono fun _ _ => Ioo_subset_Icc_self

private theorem box_finite (a b c d : ℝ) : volume (box a b c d) ≠ ⊤ :=
  ne_of_lt ((measure_mono (box_subset_closed a b c d)).trans_lt isCompact_Icc.measure_lt_top)

private theorem box_area {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    volume.real (box a b c d) = (b-a) * (d-c) := by
  simp [box, measureReal_def, volume_pi_pi, Real.volume_Ioo, Fin.prod_univ_two,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal, sub_nonneg.mpr hab, sub_nonneg.mpr hcd]

private def annulus (r : ℝ) : Set Plane :=
  profile ⁻¹' Ioo (r^4/2) (r^4)

private theorem shell_radius {r : ℝ} (hτ : 9/10 < 1 - r^4/2) :
    shell peak (1-r^4/2) = annulus r := by
  rw [shell_eq hτ, annulus]
  congr 2 <;> ring

private theorem annulus_subset_box {r : ℝ} (hr : 0 < r) :
    annulus r ⊆ box (-(r^2)) (r^2) (-r) r := by
  intro z hz
  have hp : profile z < r^4 := hz.2
  unfold profile at hp
  have hx : (z 0)^2 < (r^2)^2 := by
    nlinarith [show 0 ≤ (z 1)^4 by positivity]
  have hy : (z 1)^4 < r^4 := by linarith [sq_nonneg (z 0)]
  have hy' : |z 1| < r := by
    apply lt_of_pow_lt_pow_left₀ 4 hr.le
    simpa only [(by decide : Even 4).pow_abs] using hy
  exact mem_box.mpr
    ⟨abs_lt_of_sq_lt_sq' hx (sq_nonneg r), abs_lt.mp hy'⟩

private theorem annulus_area_le {r : ℝ} (hr : 0 < r) :
    volume.real (annulus r) ≤ 4*r^3 := by
  calc
    _ ≤ volume.real (box (-(r^2)) (r^2) (-r) r) :=
      measureReal_mono (annulus_subset_box hr) (box_finite _ _ _ _)
    _ = _ := by
      rw [box_area (by linarith [sq_nonneg r]) (by linarith)]
      ring

private theorem box_point_mem_annulus {r : ℝ} (hr : 0 < r) {z : Plane}
    (hx : z 0 ∈ Ioo (3*r^2/4) (7*r^2/8)) (hy : |z 1| < r/2) : z ∈ annulus r := by
  have hxl := pow_lt_pow_left₀ hx.1 (by positivity : 0 ≤ 3*r^2/4) (by decide : 2 ≠ 0)
  have hxu := pow_lt_pow_left₀ hx.2 (by linarith [hx.1, sq_nonneg r] : 0 ≤ z 0)
    (by decide : 2 ≠ 0)
  have hyu : (z 1)^4 < (r/2)^4 := by
    simpa only [(by decide : Even 4).pow_abs] using pow_lt_pow_left₀ hy (abs_nonneg _) (by decide : 4 ≠ 0)
  have hy₀ : 0 ≤ (z 1)^4 := by positivity
  have hr₄ : 0 < r^4 := by positivity
  change r^4/2 < (z 0)^2 + (z 1)^4 ∧ (z 0)^2 + (z 1)^4 < r^4
  constructor <;> nlinarith

private def vertical (z : Plane) : ℝ := z 1

private theorem vertical_smooth : ContDiff ℝ 1 vertical := by
  unfold vertical
  fun_prop

private theorem vertical_energy : energy vertical = fun _ => 1 := by
  funext z
  have hd : fderiv ℝ vertical z = ContinuousLinearMap.proj (1 : Fin 2) :=
    (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) z).fderiv
  rw [energy, hd]
  norm_num [Fin.sum_univ_two, Pi.single_apply]

private theorem annulus_integrable {r : ℝ} (hr : 0 < r) {f : Plane → ℝ}
    (hf : Continuous f) : IntegrableOn f (annulus r) :=
  (hf.continuousOn.integrableOn_compact
    (isCompact_Icc (a := ![-(r^2), -r]) (b := ![r^2, r]))).mono_set
    ((annulus_subset_box hr).trans (box_subset_closed _ _ _ _))

private theorem variance_lower_bound {r : ℝ} (hr : 0 < r) (m : ℝ) :
    r^5/512 ≤ ∫ z in annulus r, (vertical z - m)^2 := by
  have hfi : IntegrableOn (fun z => (vertical z - m)^2) (annulus r) :=
    annulus_integrable hr ((vertical_smooth.continuous.sub continuous_const).pow 2)
  have estimate {c d : ℝ} (hcd : c ≤ d) (width : d-c = r/4)
      (hy : ∀ y ∈ Ioo c d, |y| < r/2)
      (hgap : ∀ y ∈ Ioo c d, r/4 ≤ |y-m|) :
      r^5/512 ≤ ∫ z in annulus r, (vertical z - m)^2 := by
    let B := box (3*r^2/4) (7*r^2/8) c d
    have hsub : B ⊆ annulus r := by
      intro z hz
      obtain ⟨hx, hyz⟩ := mem_box.mp hz
      exact box_point_mem_annulus hr hx (hy _ hyz)
    have harea : volume.real B = r^3/32 := by
      dsimp [B]
      rw [box_area (by linarith [sq_nonneg r]) hcd, width]
      ring
    calc
      r^5/512 = volume.real B * (r/4)^2 := by rw [harea]; ring
      _ ≤ ∫ z in B, (vertical z - m)^2 := by
        rw [mul_comm]
        apply setIntegral_ge_of_const_le_real (box_measurable _ _ _ _) (box_finite _ _ _ _)
          _ (hfi.mono_set hsub)
        intro z hz
        have h := pow_le_pow_left₀ (by positivity : 0 ≤ r/4) (hgap _ (mem_box.mp hz).2) 2
        simpa [vertical] using h
      _ ≤ ∫ z in annulus r, (vertical z - m)^2 :=
        setIntegral_mono_set hfi (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall hsub)
  by_cases hm : m ≤ 0
  · apply estimate (c := r/4) (d := r/2) (by linarith) (by ring)
    · intro y hy
      exact abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
    · intro y hy
      exact (by linarith [hy.1] : r/4 ≤ y-m).trans (le_abs_self _)
  · apply estimate (c := -r/2) (d := -r/4) (by linarith) (by ring)
    · intro y hy
      exact abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · intro y hy
      exact (by linarith [hy.2] : r/4 ≤ -(y-m)).trans (neg_le_abs _)

end

end Mo497372

open OMA.S_mo_497372 Mo497372

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497372.main) := by
  intro h
  obtain ⟨C, hC, hbound⟩ := h 2 (by decide) peak (by norm_num [peak, profile])
    peak_contDiff.continuous.continuousOn peak_contDiff.contDiffOn
    (fun _ hz h0 => peak_bounds hz h0) (fun _ hτ => shell_hypotheses hτ)
  let r : ℝ := 1 / (16384 * (C + 1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r < 1/2 := by
    dsimp [r]
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have hCr : C*r < 1/16384 := by
    have hprod : (C+1)*r = 1/16384 := by
      dsimp [r]
      have hne : C+1 ≠ 0 := by positivity
      field_simp
    linarith
  have hτ : 1-r^4/2 ∈ Ioo (9/10 : ℝ) 1 := by
    have hp := pow_lt_pow_left₀ hr' hr.le (by decide : 4 ≠ 0)
    have hpos : 0 < r^4 := by positivity
    constructor <;> linarith
  have hs := shell_radius hτ.1
  have hu : IntegrableOn vertical (shell peak (1-r^4/2)) := by
    rw [hs]
    exact annulus_integrable hr vertical_smooth.continuous
  have hu₂ : IntegrableOn (fun z => (vertical z)^2) (shell peak (1-r^4/2)) := by
    rw [hs]
    exact annulus_integrable hr (vertical_smooth.continuous.pow 2)
  have he : IntegrableOn (energy vertical) (shell peak (1-r^4/2)) := by
    rw [hs, vertical_energy]
    exact annulus_integrable hr continuous_const
  have hineq := hbound _ hτ vertical vertical_smooth.contDiffOn hu hu₂ he
  rw [hs, vertical_energy, setIntegral_const] at hineq
  norm_num [Real.rpow_one, smul_eq_mul] at hineq
  have harea := annulus_area_le hr
  have harea₀ : 0 ≤ volume.real (annulus r) := measureReal_nonneg
  have hlower := variance_lower_bound hr (mean (annulus r) vertical)
  have hfinal : r^5/512 ≤ 16*C*r^6 := calc
    _ ≤ _ := hlower.trans hineq
    _ ≤ C * (4*r^3) * (4*r^3) := by gcongr
    _ = _ := by ring
  have hcancel : r^5 * (1/512) ≤ r^5 * (16*C*r) := by
    convert hfinal using 1 <;> ring
  have := le_of_mul_le_mul_left hcancel (by positivity : 0 < r^5)
  linarith
