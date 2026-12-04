import OMAStatements.S_mo_90847
open OMA.S_mo_90847
open Set

lemma mo_sq_deriv {γ : ℝ → ℂ} {t : ℝ} (h : DifferentiableAt ℝ γ t) :
    HasDerivAt (fun s => γ s ^ 2) (2 * γ t * deriv γ t) t := by
  simp only [pow_two]
  exact (h.hasDerivAt.fun_mul h.hasDerivAt).congr_deriv (by ring)

lemma mo_sq_norm_deriv {γ : ℝ → ℂ} {t : ℝ} (h : DifferentiableAt ℝ γ t) :
    ‖deriv (fun s => γ s ^ 2) t‖ = 2 * (‖γ t‖ * ‖deriv γ t‖) := by
  rw [(mo_sq_deriv h).deriv]
  simp [mul_assoc]

lemma mo_length_lower (γ : ℝ → ℂ)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t)
    (hc : ContinuousOn (deriv γ) (Icc (0 : ℝ) 1))
    (h0 : γ 0 = 1) (h1 : γ 1 = Complex.I)
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) : 1 < coneLength γ := by
  let w : ℝ → ℂ := fun t => γ t ^ 2
  have hw0 : w 0 = 1 := by simp [w, h0]
  have hw1 : w 1 = -1 := by simp [w, h1, Complex.I_sq]
  have hg : ContinuousOn γ (Icc (0 : ℝ) 1) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hw : ContinuousOn w (Icc (0 : ℝ) 1) := hg.pow 2
  have hwd : ContinuousOn (deriv w) (Icc (0 : ℝ) 1) := by
    refine (((continuousOn_const (c := (2 : ℂ))).mul hg).mul hc).congr ?_
    intro t ht
    exact (mo_sq_deriv (hd t ht)).deriv
  have hreal : ContinuousOn (fun t => -(w t).re) (Icc (0 : ℝ) 1) :=
    (Complex.continuous_re.comp_continuousOn hw).neg
  have hm : (0 : ℝ) ∈ Icc (-(w 0).re) (-(w 1).re) := by
    rw [hw0, hw1]
    simp
  obtain ⟨c, hcI, hcR⟩ := intermediate_value_Icc zero_le_one hreal hm
  have hre : (w c).re = 0 := neg_eq_zero.mp hcR
  have him : (w c).im ≠ 0 := by
    intro hi
    have hz : w c = 0 := by
      apply Complex.ext <;> simp [hre, hi]
    exact (pow_ne_zero 2 (hn c hcI)) hz
  have hleft : 1 < ‖w c - w 0‖ := by
    have hs := Complex.sq_norm (w c - w 0)
    rw [Complex.normSq_apply, hw0] at hs
    simp [hre] at hs
    rw [hw0]
    nlinarith [sq_pos_of_ne_zero him, norm_nonneg (w c - 1)]
  have hright : 1 < ‖w 1 - w c‖ := by
    have hs := Complex.sq_norm (w 1 - w c)
    rw [Complex.normSq_apply, hw1] at hs
    simp [hre] at hs
    rw [hw1]
    nlinarith [sq_pos_of_ne_zero him, norm_nonneg (-1 - w c)]
  have hbound (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      ‖w b - w a‖ ≤ ∫ t in a..b, ‖deriv w t‖ := by
    have hsub : uIcc a b ⊆ Icc (0 : ℝ) 1 := by
      rw [uIcc_of_le hab]
      exact Icc_subset_Icc ha hb
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => (mo_sq_deriv (hd t (hsub ht))).congr_deriv
        (mo_sq_deriv (hd t (hsub ht))).deriv.symm)
      (hwd.mono hsub |>.intervalIntegrable)]
    exact intervalIntegral.norm_integral_le_integral_norm hab
  have hi₀ : IntervalIntegrable (fun t => ‖deriv w t‖) MeasureTheory.volume 0 c := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcI.1]
    exact hwd.norm.mono (Icc_subset_Icc le_rfl hcI.2)
  have hi₁ : IntervalIntegrable (fun t => ‖deriv w t‖) MeasureTheory.volume c 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcI.2]
    exact hwd.norm.mono (Icc_subset_Icc hcI.1 le_rfl)
  have hsum := intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁
  have hlen : (∫ t in (0 : ℝ)..1, ‖deriv w t‖) = 2 * coneLength γ := by
    unfold coneLength
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    exact mo_sq_norm_deriv (hd t ht)
  linarith [hbound 0 c le_rfl hcI.1 hcI.2, hbound c 1 hcI.1 hcI.2 le_rfl]

noncomputable def mo_arg (d t : ℝ) : ℂ :=
  (↑(d * t * (1 - t)) : ℂ) + (↑(2 * t - 1) : ℂ) * Complex.I

noncomputable def mo_lift (z : ℂ) : ℂ :=
  Complex.exp ((Complex.log z + (↑Real.pi / 2) * Complex.I) / 2)

noncomputable def mo_curve (d t : ℝ) : ℂ := mo_lift (mo_arg d t)

lemma mo_arg_slit {d : ℝ} (hd : 0 < d) (t : ℝ) : mo_arg d t ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  simp [mo_arg]
  by_cases ht : 2 * t - 1 = 0
  · left
    exact mul_pos (mul_pos hd (by linarith)) (by linarith)
  · exact Or.inr ht

lemma mo_lift_smooth {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContDiffAt ℝ 1 mo_lift z := by
  have hlogC : ContDiffAt ℂ (⊤ : WithTop ℕ∞) Complex.log z := Complex.contDiffAt_log hz
  have ha : AnalyticAt ℝ Complex.log z := hlogC.analyticAt.restrictScalars
  have hlog : ContDiffAt ℝ 1 Complex.log z := ha.contDiffAt
  have hexp : ContDiff ℝ 1 Complex.exp := Complex.contDiff_exp
  exact hexp.contDiffAt.comp z ((hlog.add contDiffAt_const).div_const 2)

lemma mo_curve_smooth {d : ℝ} (hd : 0 < d) : ContDiff ℝ 1 (mo_curve d) := by
  have harg : ContDiff ℝ 1 (mo_arg d) := by
    have hcast : ContDiff ℝ 1 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    have hl : ContDiff ℝ 1 (fun t : ℝ => d * t * (1 - t)) := by fun_prop
    have hr : ContDiff ℝ 1 (fun t : ℝ => 2 * t - 1) := by fun_prop
    exact (hcast.comp hl).add ((hcast.comp hr).mul contDiff_const)
  rw [contDiff_iff_contDiffAt]
  intro t
  exact (mo_lift_smooth (mo_arg_slit hd t)).comp t harg.contDiffAt

lemma mo_curve_zero (d : ℝ) : mo_curve d 0 = 1 := by
  have h : mo_arg d 0 = -Complex.I := by simp [mo_arg]
  rw [mo_curve, h, mo_lift, Complex.log_neg_I]
  rw [← Complex.exp_zero]
  congr 1
  ring

lemma mo_curve_one (d : ℝ) : mo_curve d 1 = Complex.I := by
  have h : mo_arg d 1 = Complex.I := by norm_num [mo_arg]
  rw [mo_curve, h, mo_lift, Complex.log_I]
  calc
    _ = Complex.exp (↑Real.pi / 2 * Complex.I) := congrArg Complex.exp (by ring)
    _ = _ := Complex.exp_pi_div_two_mul_I

lemma mo_curve_ne (d t : ℝ) : mo_curve d t ≠ 0 := Complex.exp_ne_zero _

lemma mo_curve_sq {d : ℝ} (hd : 0 < d) (t : ℝ) :
    mo_curve d t ^ 2 = mo_arg d t * Complex.I := by
  have hz : mo_arg d t ≠ 0 := by
    have hh := Complex.mem_slitPlane_iff.mp (mo_arg_slit hd t)
    intro he
    simp [he] at hh
  unfold mo_curve mo_lift
  rw [pow_two, ← Complex.exp_add]
  rw [show (Complex.log (mo_arg d t) + ↑Real.pi / 2 * Complex.I) / 2 +
      (Complex.log (mo_arg d t) + ↑Real.pi / 2 * Complex.I) / 2 =
      Complex.log (mo_arg d t) + ↑Real.pi / 2 * Complex.I by ring,
      Complex.exp_add, Complex.exp_log hz, Complex.exp_pi_div_two_mul_I]

lemma mo_arg_deriv (d t : ℝ) :
    HasDerivAt (mo_arg d)
      ((↑(d * (1 - 2 * t)) : ℂ) + 2 * Complex.I) t := by
  have ht : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
  have hl : HasDerivAt (fun s : ℝ => d * s * (1 - s)) (d * (1 - 2 * t)) t := by
    apply ((ht.const_mul d).fun_mul (ht.const_sub 1)).congr_deriv
    ring
  have hr : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
    simpa using (ht.const_mul 2).sub_const 1
  change HasDerivAt (fun s : ℝ => (↑(d * s * (1 - s)) : ℂ) + ↑(2 * s - 1) * Complex.I)
    _ t
  exact (hl.ofReal_comp.add (hr.ofReal_comp.mul_const Complex.I)).congr_deriv (by norm_num)

lemma mo_curve_length {d : ℝ} (hd : 0 < d) : coneLength (mo_curve d) ≤ 1 + d / 2 := by
  have hcd := mo_curve_smooth hd
  have hdiff := hcd.differentiable (by norm_num)
  have hcder : Continuous (deriv (mo_curve d)) := by
    have hh : ContDiff ℝ ((0 : WithTop ℕ∞) + 1) (mo_curve d) := by simpa using hcd
    exact (contDiff_succ_iff_deriv.mp hh).2.2.continuous
  have hcont : Continuous fun t => ‖mo_curve d t‖ * ‖deriv (mo_curve d) t‖ :=
    hcd.continuous.norm.mul hcder.norm
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, ‖mo_curve d t‖ * ‖deriv (mo_curve d) t‖ ≤ 1 + d / 2 := by
    intro t ht
    have hder := ((mo_arg_deriv d t).mul_const Complex.I).deriv
    have heq : (fun s => mo_curve d s ^ 2) = fun s => mo_arg d s * Complex.I :=
      funext (mo_curve_sq hd)
    have hnorm := mo_sq_norm_deriv (hdiff t)
    rw [heq, hder, norm_mul, Complex.norm_I, mul_one] at hnorm
    have htri := norm_add_le (↑(d * (1 - 2 * t)) : ℂ) (2 * Complex.I)
    have habs : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hR : ‖(↑(d * (1 - 2 * t)) : ℂ)‖ = d * |1 - 2 * t| := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hd]
    have hI : ‖(2 : ℂ) * Complex.I‖ = 2 := by simp
    rw [hR, hI] at htri
    nlinarith [mul_le_mul_of_nonneg_left habs hd.le]
  unfold coneLength
  calc
    _ ≤ ∫ t in (0 : ℝ)..1, (1 + d / 2) :=
      intervalIntegral.integral_mono_on zero_le_one hcont.continuousOn.intervalIntegrable
        continuousOn_const.intervalIntegrable hu
    _ = _ := by simp

lemma mo_curves_homotopic {d : ℝ} (hd : 0 < d) :
    HomotopicInPuncturedPlane (mo_curve 1) (mo_curve d) := by
  let D : ℝ → ℝ := fun s => (1 - s) + s * d
  have hD (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < D s := by
    dsimp [D]
    by_cases h : s = 0
    · simp [h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hs.2)
        (mul_pos (lt_of_le_of_ne hs.1 (Ne.symm h)) hd)
  let A : ℝ × ℝ → ℂ := fun p => mo_arg (D p.1) p.2
  have hA : Continuous A := by
    dsimp [A, mo_arg, D]
    fun_prop
  refine ⟨fun p => mo_lift (A p), ?_, ?_, ?_, ?_⟩
  · intro p hp
    have h : ContDiffAt ℝ 1 mo_lift (A p) :=
      mo_lift_smooth (mo_arg_slit (hD p.1 hp.1) p.2)
    exact h.continuousAt.comp_continuousWithinAt (hA.continuousAt (x := p)).continuousWithinAt
  · intro t ht
    change mo_curve (D 0) t = mo_curve 1 t ∧ mo_curve (D 1) t = mo_curve d t
    simp [D]
  · intro s hs
    exact ⟨mo_curve_zero (D s), mo_curve_one (D s)⟩
  · intro s hs t ht
    exact mo_curve_ne (D s) t

lemma mo_integrate_constant {f : ℝ → ℂ} {k : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt f k s) : f t - f 0 = t • k := by
  have hh : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt f k s := by
    rw [uIcc_of_le ht.1]
    exact fun s hs => h s ⟨hs.1, hs.2.trans ht.2⟩
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun _ => k) hh continuousOn_const.intervalIntegrable]
  simp

lemma mo_no_geodesic :
    ¬ ∃ γ : ℝ → ℂ,
      ContDiff ℝ 2 γ ∧ γ 0 = 1 ∧ γ 1 = Complex.I ∧
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ≠ 0) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, deriv (deriv (fun s => γ s ^ 2)) t = 0 := by
  rintro ⟨γ, hγ, h0, h1, hn, hode⟩
  let w : ℝ → ℂ := fun t => γ t ^ 2
  have hw0 : w 0 = 1 := by simp [w, h0]
  have hw1 : w 1 = -1 := by simp [w, h1, Complex.I_sq]
  have hw : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) w := by
    have hγ' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) γ := by
      rwa [one_add_one_eq_two]
    exact hγ'.pow 2
  obtain ⟨hd, -, hc⟩ := contDiff_succ_iff_deriv.mp hw
  have hd' := hc.differentiable (by norm_num)
  have hz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : deriv w t = deriv w 0 := by
    have hh := mo_integrate_constant ht
      (fun s hs => (hd' s).hasDerivAt.congr_deriv (hode s hs))
    exact sub_eq_zero.mp (by simpa using hh)
  have ha (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      w t - w 0 = t • deriv w 0 :=
    mo_integrate_constant ht (fun s hs => (hd s).hasDerivAt.congr_deriv (hz s hs))
  have hone := ha 1 (by norm_num)
  rw [hw0, hw1, one_smul] at hone
  have ht : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have hmid := ha (1 / 2) ht
  rw [hw0, ← hone, Complex.real_smul] at hmid
  have hmid' : w (1 / 2) = 0 := by
    push_cast at hmid
    linear_combination hmid
  exact (pow_ne_zero 2 (hn (1 / 2) ht)) hmid'

theorem OMA.solution : type_of% @OMA.S_mo_90847.main := by
  refine ⟨mo_length_lower, ?_, mo_no_geodesic⟩
  refine ⟨mo_curve 1, (fun t _ => mo_curve_ne 1 t), mo_curve_zero 1, mo_curve_one 1, ?_⟩
  intro ε hε
  refine ⟨mo_curve ε, mo_curve_smooth hε, mo_curve_zero ε, mo_curve_one ε,
    (fun t _ => mo_curve_ne ε t), mo_curves_homotopic hε, ?_⟩
  linarith [mo_curve_length hε]
