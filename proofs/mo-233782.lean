import OMAStatements.S_mo_233782
open OMA.S_mo_233782
open MeasureTheory Filter Set Metric
open scoped Topology BigOperators RealInnerProductSpace
namespace Mo233782

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def f (z : ℝ) : ℝ :=
  if z ≤ 1 then (z - 3) / 2 else -z ^ (-(1 / 2) : ℝ)

noncomputable def g (z : ℝ) : ℝ :=
  1 / 2 * (max z 1) ^ (-(3 / 2) : ℝ)

lemma deriv_inside (z : ℝ) :
    HasDerivAt (fun y : ℝ => (y - 3) / 2) (1 / 2) z := by
  simpa using ((hasDerivAt_id z).sub_const 3).div_const 2

lemma deriv_outside {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun y : ℝ => -y ^ (-(1 / 2) : ℝ)) (1 / 2 * z ^ (-(3 / 2) : ℝ)) z := by
  have hp := (Real.hasDerivAt_rpow_const (x := z) (p := -(1 / 2)) (Or.inl hz.ne')).neg
  change HasDerivAt (fun y : ℝ => -y ^ (-(1 / 2) : ℝ)) _ z at hp
  rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2) by norm_num, neg_mul, neg_neg] at hp
  exact hp

lemma f_deriv (z : ℝ) : HasDerivAt f (g z) z := by
  rcases lt_trichotomy z 1 with h | rfl | h
  · rw [g, max_eq_right h.le, Real.one_rpow, mul_one]
    apply (deriv_inside z).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    exact if_pos (le_of_lt hy)
  · have hl : HasDerivWithinAt f (1 / 2) (Iic 1) 1 :=
      (deriv_inside 1).hasDerivWithinAt.congr (fun y hy => if_pos hy) (if_pos le_rfl)
    have hr : HasDerivWithinAt f (1 / 2) (Ici 1) 1 := by
      have hd := deriv_outside (z := 1) (by norm_num)
      rw [Real.one_rpow, mul_one] at hd
      apply hd.hasDerivWithinAt.congr
      · intro y hy
        rcases eq_or_lt_of_le (show 1 ≤ y from hy) with rfl | hy
        · norm_num [f, Real.one_rpow]
        · exact if_neg hy.not_ge
      · norm_num [f, Real.one_rpow]
    have hh := hl.union hr
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hh
    simpa [g, Real.one_rpow] using hh
  · rw [g, max_eq_left h.le]
    apply (deriv_outside (by linarith)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact if_neg (not_le_of_gt hy)

lemma f_smooth : ContDiff ℝ 1 f := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiff_succ_iff_deriv]
  refine ⟨fun z => (f_deriv z).differentiableAt, by simp, ?_⟩
  rw [contDiff_zero, show deriv f = g from funext fun z => (f_deriv z).deriv]
  unfold g
  apply continuous_const.mul
  exact (continuous_id.max continuous_const).rpow_const
    (fun z => Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right z 1))))

lemma g_inside {z : ℝ} (hz : z < 1) : HasDerivAt g 0 z := by
  apply (hasDerivAt_const z (1 / 2 : ℝ)).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hz] with y hy
  simp [g, max_eq_right (le_of_lt (show y < 1 from hy)), Real.one_rpow]

lemma g_outside {z : ℝ} (hz : 1 < z) :
    HasDerivAt g (-(3 / 4) * z ^ (-(5 / 2) : ℝ)) z := by
  have hp := Real.hasDerivAt_rpow_const (x := z) (p := -(3 / 2)) (Or.inl (by linarith))
  have hd : HasDerivAt (fun y : ℝ => 1 / 2 * y ^ (-(3 / 2) : ℝ))
      (-(3 / 4) * z ^ (-(5 / 2) : ℝ)) z := by
    have h := hp.const_mul (1 / 2)
    rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2) by norm_num,
      ← mul_assoc, show (1 / 2 : ℝ) * -(3 / 2) = -(3 / 4) by norm_num] at h
    exact h
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hz] with y hy
  simp [g, max_eq_left (le_of_lt (show 1 < y from hy))]

noncomputable def q (R : ℝ) (x : E) : ℝ := ‖x‖ ^ 2 / R ^ 2

lemma q_line (R : ℝ) (x : E) (i : Fin 3) (t : ℝ) :
    q R (x + t • EuclideanSpace.single i (1 : ℝ)) =
      (‖x‖ ^ 2 + 2 * x i * t + t ^ 2) / R ^ 2 := by
  unfold q
  congr 1
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.add_apply, PiLp.smul_apply,
    EuclideanSpace.single_apply, smul_eq_mul]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have he : (∑ j ∈ Finset.univ.erase i, (x j + t * (if j = i then 1 else 0)) ^ 2) =
      ∑ j ∈ Finset.univ.erase i, x j ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.ne_of_mem_erase hj]
  rw [he]
  simp
  ring

lemma q_smooth (R : ℝ) : ContDiff ℝ 1 (q R) := by
  unfold q
  apply ContDiff.div_const
  exact contDiff_norm_sq ℝ

noncomputable def pot (R : ℝ) (x : E) : ℝ :=
  (4 * Real.pi / 3) * R ^ 2 * f (q R x)

lemma pot_smooth (R : ℝ) : ContDiff ℝ 1 (pot R) := by
  exact contDiff_const.mul (f_smooth.comp (q_smooth R))

lemma pot_decay {R : ℝ} (hR : 0 < R) : Tendsto (pot R) (cocompact E) (𝓝 0) := by
  have hq : Tendsto (q R) (cocompact E) atTop :=
    Tendsto.atTop_div_const (sq_pos_of_pos hR)
      ((tendsto_pow_atTop (n := 2) (by decide)).comp tendsto_norm_cocompact_atTop)
  have he : pot R =ᶠ[cocompact E]
      (fun x => (4 * Real.pi / 3) * R ^ 2 * -(q R x) ^ (-(1 / 2) : ℝ)) := by
    filter_upwards [hq.eventually_gt_atTop 1] with x hx
    simp [pot, f, not_le_of_gt hx]
  apply Tendsto.congr' he.symm
  have ht := ((tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).comp hq).neg
  have ha : Tendsto (fun _ : E => (4 * Real.pi / 3) * R ^ 2) (cocompact E)
      (𝓝 ((4 * Real.pi / 3) * R ^ 2)) := tendsto_const_nhds
  simpa [Function.comp_def] using ha.mul ht

lemma q_line_deriv (R : ℝ) (x : E) (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun u : ℝ => q R (x + u • EuclideanSpace.single i (1 : ℝ)))
      ((2 * x i + 2 * t) / R ^ 2) t := by
  simp only [q_line]
  have h1 := (hasDerivAt_id t).const_mul (2 * x i)
  have h2 := (hasDerivAt_id t).pow 2
  have hd := ((h1.const_add (‖x‖ ^ 2)).add h2).div_const (R ^ 2)
  simpa [id] using hd

lemma pot_lap {R : ℝ} (hR : 0 < R) (x : E) (b : ℝ)
    (hb : HasDerivAt g b (q R x)) :
    hasLaplacianAt (pot R) x
      ((4 * Real.pi / 3) * (4 * b * q R x + 6 * g (q R x))) := by
  let A : ℝ := (4 * Real.pi / 3) * R ^ 2
  let a : Fin 3 → ℝ := fun i =>
    A * (b * ((2 * x i) / R ^ 2) * ((2 * x i) / R ^ 2) + g (q R x) * (2 / R ^ 2))
  refine ⟨a, ?_, ?_⟩
  · intro i
    let l : ℝ → E := fun t => x + t • EuclideanSpace.single i (1 : ℝ)
    have hzero : l 0 = x := by simp [l]
    have h1 (t : ℝ) : HasDerivAt (fun u => q R (l u))
        ((2 * x i + 2 * t) / R ^ 2) t := q_line_deriv R x i t
    have hder : deriv (fun t => pot R (l t)) =
        fun t => A * (g (q R (l t)) * ((2 * x i + 2 * t) / R ^ 2)) := by
      funext t
      exact (((f_deriv (q R (l t))).comp t (h1 t)).const_mul A).deriv
    change HasDerivAt (deriv (fun t => pot R (l t))) (a i) 0
    rw [hder]
    have h2 : HasDerivAt (fun t => g (q R (l t)))
        (b * ((2 * x i + 2 * 0) / R ^ 2)) 0 := by
      have hh : HasDerivAt g b (q R (l 0)) := by rwa [hzero]
      exact HasDerivAt.comp (h := fun u => q R (l u)) 0 hh (h1 0)
    have h3 : HasDerivAt (fun t : ℝ => (2 * x i + 2 * t) / R ^ 2) (2 / R ^ 2) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * x i)).div_const (R ^ 2))
    simpa [a, hzero] using (h2.mul h3).const_mul A
  · have hs : ∑ i : Fin 3, (x i) ^ 2 = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm
    calc
      ∑ i, a i =
          ∑ i : Fin 3, ((4 * Real.pi / 3) * (4 * b / R ^ 2) * (x i) ^ 2 +
            (4 * Real.pi / 3) * (2 * g (q R x))) := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [a, A]
        field_simp [hR.ne']
        <;> ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
        simp [q]
        ring

lemma vol_ball (R : ℝ) (hR : 0 < R) :
    volume (closedBall (0 : E) R) = ENNReal.ofReal ((4 * Real.pi / 3) * R ^ 3) := by
  rw [EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hg : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 2) * ((1 / 2) * √Real.pi) := by
    rw [Real.Gamma_add_one (by norm_num : (3 : ℝ) / 2 ≠ 0)]
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
  have hsp := Real.sq_sqrt Real.pi_pos.le
  have hs : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hh : √Real.pi ^ 3 / ((3 / 2) * ((1 / 2) * √Real.pi)) = 4 * Real.pi / 3 := by
    calc
      _ = 4 * (√Real.pi ^ 2) / 3 := by field_simp [hs] <;> ring
      _ = _ := by rw [hsp]
  rw [hg, hh, ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (pow_nonneg hR.le _)]
  rw [mul_comm]

end Mo233782
open Mo233782 in
theorem OMA.solution : type_of% @OMA.S_mo_233782.main := by
  intro h
  let B : ℝ := 4 * Real.pi / 3
  let T : ℝ := B ^ (1 / 3 : ℝ)
  let R : ℝ := T⁻¹
  have hB : 0 < B := by dsimp [B]; positivity
  have hT : 0 < T := Real.rpow_pos_of_pos hB _
  have hR : 0 < R := inv_pos.mpr hT
  have hT3 : T ^ 3 = B := by
    change (B ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = B
    rw [← Real.rpow_natCast, ← Real.rpow_mul hB.le]
    norm_num
  have hvol : B * R ^ 3 = 1 := by
    rw [show R = T⁻¹ from rfl, inv_pow, hT3, mul_inv_cancel₀ hB.ne']
  have hscale : B * R ^ 2 = T := by
    rw [← hT3, show R = T⁻¹ from rfl]
    field_simp [hT.ne']
  let D := ball (0 : E) R
  letI : ContractibleSpace D :=
    (convex_ball (0 : E) R).contractibleSpace ⟨0, mem_ball_self hR⟩
  have hc : closure D = closedBall (0 : E) R := closure_ball _ hR.ne'
  have hv : volume (closure D) = 1 := by
    rw [hc, vol_ball R hR]
    change ENNReal.ofReal (B * R ^ 3) = 1
    rw [hvol, ENNReal.ofReal_one]
  have hi : ∀ x ∈ D, q R x < 1 := by
    intro x hx
    have hn : ‖x‖ < R := by simpa [D, mem_ball, dist_zero_right] using hx
    apply (div_lt_iff₀ (sq_pos_of_pos hR)).2
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < R + ‖x‖ by positivity)]
  have he : ∀ x, x ∉ closure D → 1 < q R x := by
    intro x hx
    have hn : R < ‖x‖ := by simpa [hc, mem_closedBall, dist_zero_right] using hx
    apply (lt_div_iff₀ (sq_pos_of_pos hR)).2
    nlinarith [mul_pos (sub_pos.mpr hn) (show 0 < ‖x‖ + R by positivity)]
  have hlout : ∀ x, x ∉ closure D → hasLaplacianAt (pot R) x 0 := by
    intro x hx
    have hz := he x hx
    have hp : 0 < q R x := by linarith
    have ha :
        q R x ^ (-(5 / 2) : ℝ) * q R x = q R x ^ (-(3 / 2) : ℝ) := by
      calc
        _ = q R x ^ (-(5 / 2) : ℝ) * q R x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hp]; norm_num
    have hh := pot_lap hR x _ (g_outside hz)
    rw [g, max_eq_left hz.le] at hh
    have hz' : 4 * (-(3 / 4) * q R x ^ (-(5 / 2) : ℝ)) * q R x +
        6 * (1 / 2 * q R x ^ (-(3 / 2) : ℝ)) = 0 := by
      rw [← ha]
      ring
    rwa [hz', mul_zero] at hh
  have hlin : ∀ x ∈ D, hasLaplacianAt (pot R) x (4 * Real.pi) := by
    intro x hx
    have hz := hi x hx
    have hh := pot_lap hR x 0 (g_inside hz)
    have hg : g (q R x) = 1 / 2 := by simp [g, max_eq_right hz.le, Real.one_rpow]
    rw [hg] at hh
    convert hh using 1 <;> ring
  have hlow := h D (pot R) isOpen_ball (inferInstance : SimplyConnectedSpace D) hv
    (pot_smooth R) (pot_decay hR) hlout hlin
  have hm : MeasurableSet (closure D) := isClosed_closure.measurableSet
  have hk : IsCompact (closure D) := hc ▸ isCompact_closedBall _ _
  have hle : (∫ x in closure D, pot R x) ≤ ∫ _ in closure D, -T := by
    apply setIntegral_mono_on
      (ContinuousOn.integrableOn_compact hk (pot_smooth R).continuous.continuousOn)
      (ContinuousOn.integrableOn_compact hk continuous_const.continuousOn) hm
    intro x hx
    have hn : ‖x‖ ≤ R := by simpa [hc, mem_closedBall, dist_zero_right] using hx
    have hz : q R x ≤ 1 := by
      apply (div_le_iff₀ (sq_pos_of_pos hR)).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ R + ‖x‖ by positivity)]
    change B * R ^ 2 * f (q R x) ≤ -T
    rw [hscale, f, if_pos hz]
    nlinarith
  rw [integral_const] at hle
  simp [Measure.real, Measure.restrict_apply, hv] at hle
  change -(3 / 5 : ℝ) * T ≤ _ at hlow
  linarith
