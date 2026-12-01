import OMAStatements.S_mo_272988

open Set Filter MeasureTheory Metric Complex
open scoped Topology BigOperators

namespace OMA_mo_272988

noncomputable section

private abbrev D := ball (0 : ℂ) 1
private abbrev K := closedBall (0 : ℂ) 1
private abbrev e := circleMap 0 1

private def phi (w : ℂ) : ℂ := w - w ^ 3 / 3

private def H (w : ℂ) : ℂ := Complex.sqrt (1 - w ^ 2)

private def B (w b : ℂ) : ℂ := 1 - (w ^ 2 + w * b + b ^ 2) / 3

private lemma norm_disk {w : ℂ} (hw : w ∈ D) : ‖w‖ < 1 := by
  simpa [D, mem_ball, dist_zero_right] using hw

private lemma norm_closedDisk {w : ℂ} (hw : w ∈ K) : ‖w‖ ≤ 1 := by
  simpa [K, mem_closedBall, dist_zero_right] using hw

private lemma circle_mem (t : ℝ) : e t ∈ K :=
  sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one t)

private lemma phi_deriv (w : ℂ) : HasDerivAt phi (1 - w ^ 2) w := by
  convert (hasDerivAt_id w).sub (((hasDerivAt_id w).pow 3).div_const 3) using 1 <;>
    first | rfl | (dsimp [id]; ring)

private lemma phi_sub (w b : ℂ) : phi w - phi b = (w - b) * B w b := by
  unfold phi B
  ring

private lemma eq_one_of_re_eq_one {w : ℂ} (hn : ‖w‖ ≤ 1) (hr : w.re = 1) : w = 1 := by
  have he : |w.re| = ‖w‖ := le_antisymm (abs_re_le_norm _) (by simpa [hr] using hn)
  exact Complex.ext (by simpa) (by simpa using abs_re_eq_norm.mp he)

private lemma phi_inj : InjOn phi K := by
  intro w hw b hb heq
  rcases mul_eq_zero.mp (by rw [← phi_sub, heq, sub_self] : (w - b) * B w b = 0)
    with he | he
  · exact sub_eq_zero.mp he
  have hw' := norm_closedDisk hw
  have hb' := norm_closedDisk hb
  have hw2 : ‖w ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg w) hw'
  have hb2 : ‖b ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg b) hb'
  have hwb : ‖w * b‖ ≤ 1 := by
    simpa [norm_mul] using mul_le_one₀ hw' (norm_nonneg b) hb'
  have hsum : w ^ 2 + w * b + b ^ 2 = 3 := by
    simpa [B, div_eq_iff (show (3 : ℂ) ≠ 0 by norm_num)] using (sub_eq_zero.mp he).symm
  have hreal := congrArg Complex.re hsum
  simp only [add_re, show (3 : ℂ).re = 3 by norm_num] at hreal
  have hw2' : w ^ 2 = 1 := eq_one_of_re_eq_one hw2 (by
    linarith [Complex.re_le_norm (w ^ 2), Complex.re_le_norm (w * b),
      Complex.re_le_norm (b ^ 2)])
  have hwb' : w * b = 1 := eq_one_of_re_eq_one hwb (by
    linarith [Complex.re_le_norm (w ^ 2), Complex.re_le_norm (w * b),
      Complex.re_le_norm (b ^ 2)])
  have hwne : w ≠ 0 := by
    intro h
    simp [h] at hw2'
  apply mul_left_cancel₀ hwne
  simpa [← pow_two, hw2'] using hwb'.symm

private lemma B_ne {w b : ℂ} (hw : w ∈ K) (hb : b ∈ D) : B w b ≠ 0 := by
  intro he
  have heq : phi w = phi b := sub_eq_zero.mp (by rw [phi_sub, he, mul_zero])
  have h := phi_inj hw (ball_subset_closedBall hb) heq
  subst w
  have hb' : (b ^ 2).re < 1 := (Complex.re_le_norm _).trans_lt (by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg b) (norm_disk hb) (by decide))
  have hB : B b b = 1 - b ^ 2 := by unfold B; ring
  rw [hB, sub_eq_zero] at he
  simp [← he] at hb'

private lemma H_cont : ContinuousOn H K := by
  intro w hw
  have h : (w ^ 2).re ≤ 1 := (Complex.re_le_norm _).trans (by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg w) (norm_closedDisk hw))
  have hc : Continuous (fun z : ℂ => 1 - z ^ 2) := by fun_prop
  have hs : ContinuousAt Complex.sqrt (1 - w ^ 2) :=
    Complex.continuousAt_sqrt (Or.inl (by simpa using h))
  have ht : ContinuousAt (fun z : ℂ => 1 - z ^ 2) w := hc.continuousAt
  exact (ContinuousAt.comp (f := fun z : ℂ => 1 - z ^ 2) (x := w) hs ht).continuousWithinAt

private lemma H_diff : DifferentiableOn ℂ H D := by
  intro w hw
  have h : (w ^ 2).re < 1 := (Complex.re_le_norm _).trans_lt (by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg w) (norm_disk hw) (by decide))
  have hd : DifferentiableAt ℂ (fun z : ℂ => 1 - z ^ 2) w := by fun_prop
  have hs : 1 - w ^ 2 ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simpa using h))
  exact ((Complex.differentiableAt_sqrt hs).comp w hd).differentiableWithinAt

private lemma H_radial (t : ℝ) :
    Tendsto (fun r : ℝ => H ((r : ℂ) * e t)) (𝓝[<] (1 : ℝ)) (𝓝 (H (e t))) := by
  have hc : Continuous (fun r : ℝ => (r : ℂ) * e t) := by fun_prop
  have ht : Tendsto (fun r : ℝ => (r : ℂ) * e t) (𝓝[<] (1 : ℝ)) (𝓝 (e t)) := by
    simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hk : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), (r : ℂ) * e t ∈ K := by
    filter_upwards [Ioc_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    simpa [K, mem_closedBall, dist_zero_right, norm_mul, norm_circleMap_zero,
      Complex.norm_real, abs_of_nonneg hr.1.le, Real.norm_eq_abs] using hr.2
  exact (H_cont (e t) (circle_mem t)).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, hk⟩)

private lemma boundary_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ => phi (e s)) ((e t * I) * (1 - e t ^ 2)) t := by
  simpa only [smul_eq_mul, Function.comp_def, e] using
    (phi_deriv (e t)).scomp t (hasDerivAt_circleMap 0 1 t)

private lemma boundary_bv :
    BoundedVariationOn (fun t : ℝ => phi (e t)) (Icc 0 (2 * Real.pi)) := by
  have hl : LipschitzOnWith 2 (fun t : ℝ => phi (e t)) (Icc 0 (2 * Real.pi)) := by
    refine (convex_Icc ..).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t _ => (boundary_deriv t).hasDerivWithinAt) (fun t _ => ?_)
    change ‖(e t * I) * (1 - e t ^ 2)‖ ≤ 2
    have hn : ‖e t‖ = 1 := by simp [e, norm_circleMap_zero]
    rw [norm_mul, norm_mul, hn, norm_I, mul_one, one_mul]
    exact (norm_sub_le _ _).trans (by simp [norm_pow, hn]; norm_num)
  exact hl.comp_boundedVariationOn (mapsTo_id _)
    ((@monotoneOn_id ℝ _ _).boundedVariationOn (fun t ht => by
      simpa [abs_of_nonneg ht.1] using ht.2))

private lemma zero_mem : (0 : ℂ) ∈ D := by simp [D]

@[simp] private lemma phi_zero : phi 0 = 0 := by simp [phi]

private lemma circle_ne_interior (t : ℝ) {b : ℂ} (hb : b ∈ D) : e t ≠ b := by
  intro he
  have hn := norm_disk hb
  rw [← he, norm_circleMap_zero, abs_one] at hn
  exact (lt_irrefl _ hn)

private lemma phi_circle_ne (t : ℝ) {b : ℂ} (hb : b ∈ D) : phi (e t) ≠ phi b :=
  fun he => circle_ne_interior t hb (phi_inj (circle_mem t) (ball_subset_closedBall hb) he)

private def A (g : ℂ → ℂ) (w : ℂ) : ℂ :=
  (1 + w * g w) * H w * (1 - w ^ 2 / 3)

private lemma A_cont {g : ℂ → ℂ} (hg : ContinuousOn g K) : ContinuousOn (A g) K := by
  unfold A
  have hH := H_cont
  fun_prop

private lemma A_diff {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g D) :
    DifferentiableOn ℂ (A g) D := by
  unfold A
  have hH := H_diff
  fun_prop

/-- The factor left after dividing the difference of the cubic by the difference
of its arguments is nonzero on the closed disk when the second argument is interior. -/
private lemma cauchy_regularized {g : ℂ → ℂ} (hgd : DifferentiableOn ℂ g D)
    (hgc : ContinuousOn g K) {b : ℂ} (hb : b ∈ D) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
      A g (e t) * deriv (fun s : ℝ => phi (e s)) t / (phi (e t) - phi b)) =
      2 * Real.pi * I * A g b := by
  let f (w : ℂ) := A g w * (1 - w ^ 2) / B w b
  have hc : ContinuousOn f K := by
    refine ((A_cont hgc).mul (by fun_prop)).div ?_ (fun _ hw => B_ne hw hb)
    unfold B
    fun_prop
  have hd : DifferentiableOn ℂ f D := by
    refine ((A_diff hgd).mul (by fun_prop)).div ?_ (fun _ hw => B_ne (ball_subset_closedBall hw) hb)
    unfold B
    fun_prop
  have hfb : f b = A g b := by
    have he : B b b = 1 - b ^ 2 := by unfold B; ring
    simp only [f, ← he, mul_div_cancel_right₀ _ (B_ne (ball_subset_closedBall hb) hb)]
  have hi := circleIntegral_div_sub_of_differentiable_on_off_countable countable_empty hb hc
    (by simpa only [sdiff_empty] using fun w hw => hd.differentiableAt (isOpen_ball.mem_nhds hw))
  rw [hfb, circleIntegral] at hi
  rw [← hi]
  apply intervalIntegral.integral_congr
  intro t _
  have hn := sub_ne_zero.mpr (circle_ne_interior t hb)
  have hB := B_ne (circle_mem t) hb
  dsimp only
  rw [(boundary_deriv t).deriv, phi_sub, deriv_circleMap, smul_eq_mul]
  change A g (e t) * ((e t * I) * (1 - e t ^ 2)) / ((e t - b) * B (e t) b) =
    (e t * I) * (f (e t) / (e t - b))
  dsimp only [f]
  field_simp

private lemma kernel_split {x z N : ℂ} (hx : x ≠ 0) (hz : x - z ≠ 0) :
    x ^ 2 * (N / (x * (x - z))) =
      (z ^ 2 * (N / (x * (x - z))) + N / x * x) + N / x * z := by
  field_simp
  ring

private lemma obstruction {g : ℂ → ℂ} (hgd : DifferentiableOn ℂ g D) (hgc : ContinuousOn g K)
    (hzero : ∀ b ∈ D,
      let J (t : ℝ) := (1 / e t + g (e t)) * H (e t) *
        deriv (fun s : ℝ => phi (e s)) t / (phi (e t) * (phi (e t) - phi b))
      IntervalIntegrable J volume 0 (2 * Real.pi) ∧
        (∫ t in (0 : ℝ)..(2 * Real.pi), J t) = 0) : False := by
  let F (t : ℝ) := (1 / e t + g (e t)) * H (e t) *
    ((e t * I) * (1 - e t ^ 2)) / phi (e t)
  have hF : Continuous F := by
    have he : Continuous e := continuous_circleMap _ _
    have hg : Continuous (fun t => g (e t)) :=
      hgc.comp_continuous he circle_mem
    have hh : Continuous (fun t => H (e t)) :=
      H_cont.comp_continuous he circle_mem
    have hphi : Continuous (fun t => phi (e t)) := by unfold phi; fun_prop
    refine Continuous.div ?_ hphi (fun t => by simpa using phi_circle_ne t zero_mem)
    have hinv : Continuous (fun t => 1 / e t) :=
      continuous_const.div he (fun t => circle_ne_interior t zero_mem)
    exact ((hinv.add hg).mul hh).mul (by fun_prop)
  have hFphi : Continuous (fun t => F t * phi (e t)) := by unfold phi; fun_prop
  let L : ℂ := ∫ t in (0 : ℝ)..(2 * Real.pi), F t * phi (e t)
  let M : ℂ := ∫ t in (0 : ℝ)..(2 * Real.pi), F t
  let c : ℂ := 2 * Real.pi * I
  have h_affine : EqOn (fun w => c * A g w) (fun w => L + M * phi w) D := by
    intro b hb
    let J (t : ℝ) := (1 / e t + g (e t)) * H (e t) *
      deriv (fun s : ℝ => phi (e s)) t / (phi (e t) * (phi (e t) - phi b))
    have hj : IntervalIntegrable J volume 0 (2 * Real.pi) ∧
        (∫ t in (0 : ℝ)..(2 * Real.pi), J t) = 0 := hzero b hb
    -- The quadratic numerator leaves an affine remainder after division by the Cauchy kernel.
    have hdecomp : (∫ t in (0 : ℝ)..(2 * Real.pi),
        A g (e t) * deriv (fun s : ℝ => phi (e s)) t / (phi (e t) - phi b)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (phi b ^ 2 * J t + F t * phi (e t)) + F t * phi b := by
      apply intervalIntegral.integral_congr
      intro t _
      have he := circle_ne_interior t zero_mem
      have hp : phi (e t) ≠ 0 := by simpa using phi_circle_ne t zero_mem
      have hbne := sub_ne_zero.mpr (phi_circle_ne t hb)
      have hA : A g (e t) = (1 / e t + g (e t)) * H (e t) * phi (e t) := by
        unfold A phi
        field_simp
      dsimp only
      calc
        _ = phi (e t) ^ 2 * J t := by
          dsimp only [J]
          rw [hA]
          field_simp
        _ = _ := by
          dsimp only [J, F]
          rw [(boundary_deriv t).deriv]
          exact kernel_split hp hbne
    change c * A g b = L + M * phi b
    rw [← cauchy_regularized hgd hgc hb, hdecomp,
      intervalIntegral.integral_add ((hj.1.const_mul _).add (hFphi.intervalIntegrable _ _))
        ((hF.intervalIntegrable _ _).mul_const _),
      intervalIntegral.integral_add (hj.1.const_mul _) (hFphi.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, hj.2,
      mul_zero, zero_add]
  have hk := h_affine.of_subset_closure (continuousOn_const.mul (A_cont hgc))
    (continuousOn_const.add (continuousOn_const.mul (show ContinuousOn phi K by unfold phi; fun_prop)))
    ball_subset_closedBall (by rw [show K = closure D from (closure_ball _ one_ne_zero).symm])
  have hpos := hk (show (1 : ℂ) ∈ K by simp [K, mem_closedBall, dist_zero_right])
  have hneg := hk (show (-1 : ℂ) ∈ K by simp [K, mem_closedBall, dist_zero_right])
  have hcenter := h_affine zero_mem
  simp only [phi_zero, mul_zero, add_zero, A, H, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_div, sub_zero, Complex.sqrt_one, mul_one] at hcenter
  change c * A g 1 = L + M * phi 1 at hpos
  change c * A g (-1) = L + M * phi (-1) at hneg
  have hsum : L = 0 := by
    norm_num [A, H, phi] at hpos hneg
    linear_combination -(hpos + hneg) / 2
  have hc : c ≠ 0 := by
    dsimp [c]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  exact hc (by simpa using hcenter.trans hsum)

private theorem counterexample : type_of% @OMA.S_mo_272988.main := by
  dsimp only
  intro hall
  have hφ : Continuous phi := by unfold phi; fun_prop
  have hφd : Differentiable ℂ phi := fun w => (phi_deriv w).differentiableAt
  have hsq : ∀ w ∈ D, H w ^ 2 = deriv phi w := by
    intro w _
    rw [(phi_deriv w).deriv]
    exact Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ) ≠ 0)
  obtain ⟨g, hgd, hgc, hg⟩ :=
    hall phi H hφ.continuousOn phi_inj hφd.differentiableOn boundary_bv H_diff hsq
      (Filter.Eventually.of_forall H_radial) 1 (fun _ => 0) Polynomial.X 1
      (fun _ => zero_mem) (by simp) (by simp)
  apply obstruction hgd hgc
  intro b hb
  simpa only [Fin.prod_univ_one, Polynomial.eval_X, Polynomial.eval_one, phi_zero, sub_zero]
    using hg (phi b) ⟨b, hb, rfl⟩

end

end OMA_mo_272988

theorem OMA.solution : type_of% @OMA.S_mo_272988.main :=
  OMA_mo_272988.counterexample
