import OMAStatements.S_mo_80529

open Filter Metric Set
open scoped Topology

private noncomputable def f (z : ℂ) : ℂ := Complex.exp z⁻¹

private noncomputable def g (z : ℂ) : ℂ := Complex.exp z * f z

private lemma f_analytic {z : ℂ} (hz : z ≠ 0) : AnalyticAt ℂ f z := by
  unfold f
  exact analyticAt_cexp.comp (analyticAt_id.inv hz)

private lemma f_ne (z : ℂ) : f z ≠ 0 := Complex.exp_ne_zero _

private lemma f_logDeriv {z : ℂ} (hz : z ≠ 0) :
    logDeriv f z = -(z ^ (-2 : ℤ)) := by
  have hd := (hasDerivAt_inv hz).cexp
  rw [logDeriv_apply, show deriv f z = _ from hd.deriv]
  simpa [f, zpow_neg, zpow_natCast] using
    (mul_div_cancel_left₀ (-(z ^ 2)⁻¹) (Complex.exp_ne_zero z⁻¹))

/- The logarithmic derivative of the product splits into the logarithmic
derivatives of its factors.
adapted from `aiy` in proofs/Erdos683.erdos_683.variant.erdos_log.R1.H1.lean. -/
private lemma g_logDeriv {z : ℂ} (hz : z ≠ 0) :
    logDeriv g z = logDeriv f z + 1 := by
  unfold g
  rw [logDeriv_mul z (Complex.exp_ne_zero z) (f_ne z) (Complex.differentiable_exp z)
    (f_analytic hz).differentiableAt, Complex.logDeriv_exp]
  exact add_comm 1 (logDeriv f z)

/-- An exponential of a reciprocal has a double pole in its logarithmic derivative. -/
private lemma f_essential : ¬MeromorphicAt f 0 := by
  intro hf
  have horder : meromorphicOrderAt (logDeriv f) 0 = ((-2 : ℤ) : WithTop ℤ) := by
    have heq : logDeriv f =ᶠ[𝓝[≠] (0 : ℂ)] fun z ↦ -(z ^ (-2 : ℤ)) := by
      filter_upwards [eventually_mem_nhdsWithin] with z hz
      exact f_logDeriv (by simpa using hz)
    rw [meromorphicOrderAt_congr heq, ← meromorphicOrderAt_fun_neg]
    have hp : ((· - (0 : ℂ)) ^ (-2 : ℤ)) = (fun z : ℂ ↦ z ^ (-2 : ℤ)) := by
      ext z
      change (z - 0) ^ (-2 : ℤ) = z ^ (-2 : ℤ)
      rw [sub_zero]
    rw [← hp, meromorphicOrderAt_zpow_id_sub_const]
  by_cases hzero : meromorphicOrderAt f 0 = 0
  · have h := meromorphicOrderAt_logDeriv_nonneg hf hzero
    rw [horder] at h
    exact (by decide : ¬ (0 : WithTop ℤ) ≤ ((-2 : ℤ) : WithTop ℤ)) h
  · have htop : meromorphicOrderAt f 0 ≠ ⊤ := by
      intro ht
      have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), False :=
        (meromorphicOrderAt_eq_top_iff.mp ht).mono fun z hz ↦ f_ne z hz
      exact he.exists.elim fun _ h ↦ h
    have h := meromorphicOrderAt_logDeriv_eq_neg_one hf hzero htop
    rw [horder] at h
    exact (by decide : ((-2 : ℤ) : WithTop ℤ) ≠ -1) h

private lemma moments_eq (n : ℕ) (r : ℝ) (hr : 0 < r) :
    OMA.S_mo_80529.moment f n r = OMA.S_mo_80529.moment g n r := by
  unfold OMA.S_mo_80529.moment
  congr 1
  have hne : ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 := by
    intro z hz he
    subst z
    exact hr.ne (by simpa using hz)
  have hpow : Differentiable ℂ (fun z : ℂ ↦ z ^ n) := by fun_prop
  have hfi : CircleIntegrable (fun z : ℂ ↦ z ^ n * logDeriv f z) 0 r := by
    apply ContinuousOn.circleIntegrable hr.le
    intro z hz
    have ha := f_analytic (hne z hz)
    exact ((hpow z).continuousAt.mul
      (ha.deriv.continuousAt.div ha.continuousAt (f_ne z))).continuousWithinAt
  have hpi : CircleIntegrable (fun z : ℂ ↦ z ^ n) 0 r :=
    hpow.continuous.continuousOn.circleIntegrable hr.le
  have hp0 : (∮ z in C((0 : ℂ), r), z ^ n) = 0 :=
    hpow.diffContOnCl.circleIntegral_eq_zero hr.le
  symm
  calc
    (∮ z in C((0 : ℂ), r), z ^ n * logDeriv g z) =
        ∮ z in C((0 : ℂ), r), z ^ n * logDeriv f z + z ^ n := by
      apply circleIntegral.integral_congr hr.le
      intro z hz
      dsimp only
      rw [g_logDeriv (hne z hz), mul_add, mul_one]
    _ = (∮ z in C((0 : ℂ), r), z ^ n * logDeriv f z) := by
      rw [circleIntegral.integral_add hfi hpi, hp0, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_80529.main := by
  refine ⟨f, g, ?_, f_essential, ?_, ?_, moments_eq⟩
  · intro z hz
    exact ⟨f_analytic hz, analyticAt_cexp.mul (f_analytic hz),
      f_ne z, mul_ne_zero (Complex.exp_ne_zero z) (f_ne z)⟩
  · exact fun hg ↦ f_essential
      ((meromorphicAt_mul_iff_of_ne_zero analyticAt_cexp
        (Complex.exp_ne_zero (0 : ℂ))).mp hg)
  · intro heq
    have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [logDeriv_congr_nhdsNE heq, eventually_mem_nhdsWithin] with z hlog hz
      rw [g_logDeriv (by simpa using hz)] at hlog
      exact one_ne_zero (add_left_cancel (hlog.symm.trans (add_zero _).symm))
    exact he.exists.elim fun _ h ↦ h
