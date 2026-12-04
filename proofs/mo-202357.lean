import OMAStatements.S_mo_202357
open OMA.S_mo_202357
open MeasureTheory Set Filter

lemma mo202357_integral_derivative (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (x : ℝ) :
    IntervalIntegrable (fun t => deriv (fun z => f (z, t)) x) volume 0 1 ∧
      HasDerivAt (fun z => ∫ t in (0 : ℝ)..1, f (z, t))
        (∫ t in (0 : ℝ)..1, deriv (fun z => f (z, t)) x) x := by
  let D : ℝ × ℝ → ℝ := fun p => fderiv ℝ f p (1, 0)
  have hc : Continuous D := (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd (z t : ℝ) : HasDerivAt (fun y => f (y, t)) (D (z, t)) z :=
    ((hf.differentiable one_ne_zero (z, t)).hasFDerivAt).comp_hasDerivAt z
      ((hasDerivAt_id z).prodMk (hasDerivAt_const z t))
  have hs (z : ℝ) : Continuous (fun t : ℝ => f (z, t)) :=
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hsD (z : ℝ) : Continuous (fun t : ℝ => D (z, t)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have hk : IsCompact (Metric.closedBall x 1 ×ˢ uIcc (0 : ℝ) 1) :=
    (isCompact_closedBall x 1).prod isCompact_uIcc
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn hc.continuousOn
  have hbound : ∀ᵐ t : ℝ ∂volume,
      t ∈ uIoc (0 : ℝ) 1 → ∀ y ∈ Metric.closedBall x 1, ‖D (y, t)‖ ≤ M :=
    Eventually.of_forall fun t ht y hy => hM (y, t) ⟨hy, uIoc_subset_uIcc ht⟩
  have hdom : IntervalIntegrable (fun _ : ℝ => M) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hmeas : ∀ᶠ z in nhds x,
      AEStronglyMeasurable (fun t => f (z, t)) (volume.restrict (uIoc (0 : ℝ) 1)) :=
    Eventually.of_forall fun z => (hs z).aestronglyMeasurable
  have hD (z t : ℝ) : deriv (fun y => f (y, t)) z = D (z, t) := (hd z t).deriv
  simp only [hD]
  exact intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds x zero_lt_one) hmeas ((hs x).intervalIntegrable 0 1)
    (hsD x).aestronglyMeasurable hbound hdom
    (Eventually.of_forall fun t _ y _ => hd y t)

theorem OMA.solution : type_of% @OMA.S_mo_202357.main := by
  intro A B C P Q hA hB hC hP hQ hω hH hperiod s r
  unfold Reg at hA hB hC hP hQ
  have hmapS : ContDiff ℝ 1 (fun p : ℝ × ℝ => (p.1, r, p.2)) := by fun_prop
  have hmapR : ContDiff ℝ 1 (fun p : ℝ × ℝ => (s, p.1, p.2)) := by fun_prop
  have hfunS : ContDiff ℝ 1 (fun p : ℝ × ℝ => B p.1 r p.2 - Q p.1 r p.2) :=
    (hB.comp hmapS).sub (hQ.comp hmapS)
  have hfunR : ContDiff ℝ 1 (fun p : ℝ × ℝ => A s p.1 p.2 - P s p.1 p.2) :=
    (hA.comp hmapR).sub (hP.comp hmapR)
  obtain ⟨hiS, hdS⟩ := mo202357_integral_derivative _ hfunS s
  obtain ⟨hiR, hdR⟩ := mo202357_integral_derivative _ hfunR r
  change deriv (fun z => ∫ t in (0 : ℝ)..1, B z r t - Q z r t) s -
    deriv (fun z => ∫ t in (0 : ℝ)..1, A s z t - P s z t) r = 0
  rw [hdS.deriv, hdR.deriv, ← intervalIntegral.integral_sub hiS hiR]
  have hmapT : ContDiff ℝ 1 (fun t : ℝ => (s, r, t)) := by fun_prop
  have hfunT : ContDiff ℝ 1 (C s r) := hC.comp hmapT
  calc
    _ = ∫ t in (0 : ℝ)..1, dt C s r t := by
      apply intervalIntegral.integral_congr
      intro t _
      have hlineS : ContDiff ℝ 1 (fun z : ℝ => (z, r, t)) := by fun_prop
      have hlineR : ContDiff ℝ 1 (fun z : ℝ => (s, z, t)) := by fun_prop
      change deriv (fun z => B z r t - Q z r t) s -
        deriv (fun z => A s z t - P s z t) r = dt C s r t
      have hdB : DifferentiableAt ℝ (fun z => B z r t) s :=
        (hB.comp hlineS).differentiable one_ne_zero s
      have hdQ : DifferentiableAt ℝ (fun z => Q z r t) s :=
        (hQ.comp hlineS).differentiable one_ne_zero s
      have hdA : DifferentiableAt ℝ (fun z => A s z t) r :=
        (hA.comp hlineR).differentiable one_ne_zero r
      have hdP : DifferentiableAt ℝ (fun z => P s z t) r :=
        (hP.comp hlineR).differentiable one_ne_zero r
      have hsubS : deriv (fun z => B z r t - Q z r t) s =
          deriv (fun z => B z r t) s - deriv (fun z => Q z r t) s :=
        deriv_sub hdB hdQ
      have hsubR : deriv (fun z => A s z t - P s z t) r =
          deriv (fun z => A s z t) r - deriv (fun z => P s z t) r :=
        deriv_sub hdA hdP
      rw [hsubS, hsubR]
      change ds B s r t - ds Q s r t - (dr A s r t - dr P s r t) = dt C s r t
      linarith [hω s r t, hH s r t]
    _ = C s r 1 - C s r 0 :=
      intervalIntegral.integral_deriv_eq_sub
        (fun t _ => hfunT.differentiable one_ne_zero t)
        ((hfunT.continuous_deriv le_rfl).intervalIntegrable 0 1)
    _ = 0 := sub_eq_zero.mpr (hperiod s r)
