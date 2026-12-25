import OMAStatements.S_mo_278885

open OMA.S_mo_278885 MeasureTheory Filter

theorem mo278885_normI (s t : ℝ) : ‖Complex.exp (Complex.I * s * t)‖ = 1 := by
  have h : Complex.I * (s : ℂ) * (t : ℂ) = ((s * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

theorem mo278885_shift (k : ℝ → ℂ) (s x : ℝ) :
    ∫ t : ℝ, k (x - t) * Complex.exp (Complex.I * s * t)
      = Complex.exp (Complex.I * s * x)
          * ∫ u : ℝ, Complex.exp (-(Complex.I * s * u)) * k u := by
  have h1 : ∀ t : ℝ, k (x - t) * Complex.exp (Complex.I * s * t)
      = Complex.exp (Complex.I * s * x)
          * (Complex.exp (-(Complex.I * s * ((x - t : ℝ) : ℂ))) * k (x - t)) := by
    intro t
    rw [← mul_assoc, ← Complex.exp_add]
    have e : Complex.I * (s : ℂ) * (x : ℂ) + -(Complex.I * (s : ℂ) * ((x - t : ℝ) : ℂ))
        = Complex.I * (s : ℂ) * (t : ℂ) := by
      push_cast; ring
    rw [e]; ring
  have key : ∀ F : ℝ → ℂ, ∫ t : ℝ, F (x - t) = ∫ u : ℝ, F u :=
    fun F => integral_sub_left_eq_self F volume x
  calc ∫ t : ℝ, k (x - t) * Complex.exp (Complex.I * s * t)
      = ∫ t : ℝ, Complex.exp (Complex.I * s * x)
          * (Complex.exp (-(Complex.I * s * ((x - t : ℝ) : ℂ))) * k (x - t)) :=
        integral_congr_ae (ae_of_all _ h1)
    _ = ∫ u : ℝ, Complex.exp (Complex.I * s * x)
          * (Complex.exp (-(Complex.I * s * u)) * k u) :=
        key (fun u : ℝ => Complex.exp (Complex.I * s * x)
          * (Complex.exp (-(Complex.I * s * u)) * k u))
    _ = Complex.exp (Complex.I * s * x)
          * ∫ u : ℝ, Complex.exp (-(Complex.I * s * u)) * k u :=
        integral_const_mul _ _

theorem mo278885_gauss (s : ℝ) :
    ∫ u : ℝ, Complex.exp (-(Complex.I * s * u))
        * (Complex.exp (Complex.I * s * u) * ((Real.exp (-1 * u ^ 2) : ℝ) : ℂ))
      = ((Real.sqrt (Real.pi / 1) : ℝ) : ℂ) := by
  have e : ∀ u : ℝ, Complex.exp (-(Complex.I * s * u))
        * (Complex.exp (Complex.I * s * u) * ((Real.exp (-1 * u ^ 2) : ℝ) : ℂ))
      = ((Real.exp (-1 * u ^ 2) : ℝ) : ℂ) := by
    intro u
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  calc ∫ u : ℝ, Complex.exp (-(Complex.I * s * u))
        * (Complex.exp (Complex.I * s * u) * ((Real.exp (-1 * u ^ 2) : ℝ) : ℂ))
      = ∫ u : ℝ, ((Real.exp (-1 * u ^ 2) : ℝ) : ℂ) := integral_congr_ae (ae_of_all _ e)
    _ = ((∫ u : ℝ, Real.exp (-1 * u ^ 2) : ℝ) : ℂ) := integral_ofReal
    _ = ((Real.sqrt (Real.pi / 1) : ℝ) : ℂ) := by rw [integral_gaussian]

theorem mo278885_hval (s x : ℝ) :
    ∫ t : ℝ, (fun u : ℝ => Complex.exp (Complex.I * s * u)
        * ((Real.exp (-1 * u ^ 2) : ℝ) : ℂ)) (x - t)
        * (fun t : ℝ => Complex.exp (Complex.I * s * t)) t
      = Complex.exp (Complex.I * s * x) * ((Real.sqrt (Real.pi / 1) : ℝ) : ℂ) :=
  (mo278885_shift (fun u : ℝ => Complex.exp (Complex.I * s * u)
        * ((Real.exp (-1 * u ^ 2) : ℝ) : ℂ)) s x).trans
    (congrArg (fun z : ℂ => Complex.exp (Complex.I * s * x) * z) (mo278885_gauss s))

theorem mo278885_hint (s : ℝ) :
    Integrable (fun u : ℝ => Complex.exp (Complex.I * s * u)
        * ((Real.exp (-1 * u ^ 2) : ℝ) : ℂ)) := by
  have hc : Continuous (fun u : ℝ => Complex.exp (Complex.I * s * u)
        * ((Real.exp (-1 * u ^ 2) : ℝ) : ℂ)) := by
    fun_prop
  refine Integrable.mono' (integrable_exp_neg_mul_sq one_pos) hc.aestronglyMeasurable
    (ae_of_all _ ?_)
  intro u
  show ‖Complex.exp (Complex.I * s * u) * ((Real.exp (-1 * u ^ 2) : ℝ) : ℂ)‖
    ≤ Real.exp (-1 * u ^ 2)
  rw [norm_mul, mo278885_normI, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem OMA.solution : type_of% @OMA.S_mo_278885.main := by
  intro g _ hs
  obtain ⟨s, hs⟩ := hs
  refine ⟨fun t : ℝ => Complex.exp (Complex.I * s * t),
    fun u : ℝ => Complex.exp (Complex.I * s * u) * ((Real.exp (-1 * u ^ 2) : ℝ) : ℂ),
    0, ?_, ⟨1, ?_⟩, mo278885_hint s, ?_, ?_⟩
  · exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  · intro t
    exact (mo278885_normI s t).le
  · have h0 : ∀ x : ℝ, ∫ t : ℝ, g (x - t)
        * (fun t : ℝ => Complex.exp (Complex.I * s * t)) t = 0 := by
      intro x
      exact (mo278885_shift g s x).trans (by rw [hs, mul_zero])
    have h1 : (fun x : ℝ => ∫ t : ℝ, g (x - t)
        * (fun t : ℝ => Complex.exp (Complex.I * s * t)) t) = fun _ : ℝ => (0 : ℂ) :=
      funext h0
    rw [h1, zero_mul]
    exact tendsto_const_nhds
  · intro hT
    rw [zero_mul] at hT
    have hT2 : Tendsto (fun x : ℝ => Complex.exp (Complex.I * s * x)
        * ((Real.sqrt (Real.pi / 1) : ℝ) : ℂ)) atTop (nhds (0 : ℂ)) :=
      hT.congr (fun x => mo278885_hval s x)
    have hn := hT2.norm
    have hconst : ∀ x : ℝ, ‖Complex.exp (Complex.I * s * x)
        * ((Real.sqrt (Real.pi / 1) : ℝ) : ℂ)‖ = Real.sqrt (Real.pi / 1) := by
      intro x
      rw [norm_mul, mo278885_normI, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    have h2 : Tendsto (fun _ : ℝ => Real.sqrt (Real.pi / 1)) atTop (nhds ‖(0 : ℂ)‖) :=
      hn.congr hconst
    have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
    rw [norm_zero] at h3
    have h4 : 0 < Real.sqrt (Real.pi / 1) := Real.sqrt_pos.mpr (by positivity)
    linarith
