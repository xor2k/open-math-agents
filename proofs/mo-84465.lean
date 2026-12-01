import OMAStatements.S_mo_84465

open MeasureTheory Filter
open scoped Laplacian Topology

private noncomputable def gaussian (b x : ℝ) : ℝ :=
  Real.exp (-b * x ^ 2)

private lemma laplacian_gaussian (b x : ℝ) :
    (Δ (gaussian b)) x = (4 * b ^ 2 * x ^ 2 - 2 * b) * gaussian b x := by
  have first (y : ℝ) : HasDerivAt (gaussian b) ((-2 * b * y) * gaussian b y) y := by
    have he : HasDerivAt (fun z : ℝ => -b * z ^ 2) (-b * (2 * y)) y := by
      simpa using (((hasDerivAt_id y).pow 2).const_mul (-b))
    unfold gaussian
    convert he.exp using 1
    ring
  have hd : deriv (gaussian b) = fun y => (-2 * b * y) * gaussian b y :=
    funext fun y => (first y).deriv
  have second := ((hasDerivAt_id x).const_mul (-2 * b)).mul (first x)
  rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ,
    iteratedDeriv_one, hd]
  calc
    _ = -2 * b * 1 * gaussian b x + -2 * b * x * (-2 * b * x * gaussian b x) :=
      second.deriv
    _ = _ := by ring

-- Adapted from `integrable_coordinate_quartic_gaussian` in arxiv-2604.14639.R1.H2.lean.
private lemma quartic_gaussian_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ 4 * gaussian b x) := by
  simpa only [gaussian, Real.rpow_natCast] using
    (integrable_rpow_mul_exp_neg_mul_sq (b := b) hb (s := (4 : ℕ)) (by norm_num))

private lemma oscillator_eigenvalue {h : ℝ} (hh : 0 < h) :
    OMA.S_mo_84465.IsEigenvalue volume (fun x : ℝ => x ^ 2) h (Real.sqrt h) := by
  let b : ℝ := 1 / (2 * Real.sqrt h)
  have hb : 0 < b := by unfold b; positivity
  have hsq (x : ℝ) : gaussian b x ^ 2 = gaussian (2 * b) x := by
    rw [gaussian, pow_two, ← Real.exp_add, gaussian]
    congr 1
    ring
  refine ⟨gaussian b, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    have hzero := congrFun he 0
    simp [gaussian] at hzero
  · unfold gaussian
    fun_prop
  · simp_rw [hsq]
    exact integrable_exp_neg_mul_sq (mul_pos two_pos hb)
  · simpa only [mul_pow, ← pow_mul, hsq] using
      quartic_gaussian_integrable (mul_pos two_pos hb)
  · intro x
    rw [laplacian_gaussian]
    have hs : Real.sqrt h ≠ 0 := (Real.sqrt_pos.2 hh).ne'
    have hcoef : -((Real.sqrt h) ^ 2) * (4 * b ^ 2 * x ^ 2 - 2 * b) + x ^ 2 =
        Real.sqrt h := by
      dsimp [b]
      field_simp
      ring
    rw [Real.sq_sqrt hh.le] at hcoef
    calc
      _ = (-h * (4 * b ^ 2 * x ^ 2 - 2 * b) + x ^ 2) * gaussian b x := by ring
      _ = _ := by rw [hcoef]

private lemma sqrt_no_constant_remainder (a C δ : ℝ) (hδ : 0 < δ)
    (bound : ∀ h : ℝ, 0 < h → h < δ → |Real.sqrt h - a| ≤ C * h) : False := by
  have near : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), |t - a| ≤ C * t ^ 2 := by
    have hpow : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => t ^ 2) := by fun_prop
      simpa using (show Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2)) from
        hc.continuousAt.continuousWithinAt)
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0), hpow.eventually
      (eventually_lt_nhds hδ)] with t ht htδ
    have ht' : 0 < t := ht
    simpa only [Real.sqrt_sq ht'.le] using bound (t ^ 2) (by positivity) htδ
  have ha : a = 0 := by
    have hleft : Tendsto (fun t : ℝ => |t - a|) (𝓝[>] (0 : ℝ)) (𝓝 |0 - a|) :=
      (show Continuous (fun t : ℝ => |t - a|) by fun_prop).continuousAt.continuousWithinAt
    have hright : Tendsto (fun t : ℝ => C * t ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (C * 0 ^ 2)) :=
      (show Continuous (fun t : ℝ => C * t ^ 2) by fun_prop).continuousAt.continuousWithinAt
    simpa using le_of_tendsto_of_tendsto hleft hright near
  have near' : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (1 : ℝ) ≤ C * t := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0), near] with t ht hb
    have ht' : 0 < t := ht
    rw [ha, sub_zero, abs_of_pos ht'] at hb
    apply le_of_mul_le_mul_right _ ht'
    simpa only [one_mul, mul_assoc, ← pow_two] using hb
  have hlim : Tendsto (fun t : ℝ => C * t) (𝓝[>] (0 : ℝ)) (𝓝 (C * 0)) :=
    (show Continuous (fun t : ℝ => C * t) by fun_prop).continuousAt.continuousWithinAt
  have impossible := le_of_tendsto_of_tendsto tendsto_const_nhds hlim near'
  norm_num at impossible

private noncomputable def rootBranch (z : ℂ) : ℂ :=
  z ^ ((1 / 2 : ℝ) : ℂ)

private lemma rootBranch_ofReal {h : ℝ} (hh : 0 ≤ h) :
    rootBranch (h : ℂ) = (Real.sqrt h : ℂ) := by
  rw [rootBranch, Real.sqrt_eq_rpow, Complex.ofReal_cpow hh]

-- The quadratic potential gives the exact square-root scaling of the eigenvalue.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84465.main) := by
  intro claim
  have hV : ContDiff ℝ ⊤ (fun x : ℝ => x ^ 2) := by fun_prop
  have hconf : ∀ R : ℝ, ∃ r : ℝ, ∀ x : ℝ, r ≤ ‖x‖ → R ≤ x ^ 2 := by
    intro R
    refine ⟨Real.sqrt R, fun x hx => ?_⟩
    simpa only [Real.norm_eq_abs, sq_abs] using (Real.sqrt_le_left (norm_nonneg x)).mp hx
  have hpos (h : ℝ) (hh : 0 < h) : (h : ℂ) ∈ Complex.slitPlane := by
    exact Complex.ofReal_mem_slitPlane.mpr hh
  have hdiff : DifferentiableOn ℂ rootBranch Complex.slitPlane := by
    intro z hz
    exact ((differentiableAt_id (𝕜 := ℂ) (x := z)).cpow_const hz).differentiableWithinAt
  obtain ⟨a, ha⟩ := claim ℝ volume (fun x : ℝ => x ^ 2) Complex.slitPlane rootBranch
    hV hconf Complex.isOpen_slitPlane Complex.zero_notMem_slitPlane hpos hdiff
    (fun h hh => ⟨Real.sqrt h, rootBranch_ofReal hh.le, oscillator_eigenvalue hh⟩)
  obtain ⟨C, δ, _, hδ, hbound⟩ := ha 0
  apply sqrt_no_constant_remainder (a 0) C δ hδ
  intro h hh hlt
  simpa [rootBranch_ofReal hh.le] using hbound h hh hlt

