import OMAStatements.S_mo_443116

/-!
The identity $g'(x)=2\sin^2 x$ for $g(x)=x-\sin x\cos x$ gives a factor of
$\sin x$ in $\psi''+\psi$ when $\psi(x)=\sin x/(C^2+g(x)^2)$.
The resulting potential is analytic across the zeros of $\sin x$.
-/

namespace OMA.Mo443116

open Real MeasureTheory

private noncomputable def phase (x : ℝ) : ℝ :=
  x - sin x * cos x

private noncomputable def denominator (C x : ℝ) : ℝ :=
  C ^ 2 + phase x ^ 2

private noncomputable def envelope (C x : ℝ) : ℝ :=
  (denominator C x)⁻¹

private noncomputable def wave (C x : ℝ) : ℝ :=
  sin x * envelope C x

private noncomputable def potential (C x : ℝ) : ℝ :=
  32 * (phase x / denominator C x) ^ 2 * sin x ^ 4 +
    (-8) * envelope C x * sin x ^ 4 +
    (-16) * (phase x / denominator C x) * (sin x * cos x)

private lemma denominator_pos {C : ℝ} (hC : 0 < C) (x : ℝ) :
    0 < denominator C x := by
  unfold denominator
  positivity

private lemma phase_smooth : ContDiff ℝ ⊤ phase := by
  unfold phase
  fun_prop

private lemma denominator_smooth (C : ℝ) : ContDiff ℝ ⊤ (denominator C) := by
  unfold denominator
  have := phase_smooth
  fun_prop

private lemma envelope_smooth {C : ℝ} (hC : 0 < C) : ContDiff ℝ ⊤ (envelope C) :=
  (denominator_smooth C).inv (fun x => (denominator_pos hC x).ne')

private lemma wave_smooth {C : ℝ} (hC : 0 < C) : ContDiff ℝ ⊤ (wave C) :=
  Real.contDiff_sin.mul (envelope_smooth hC)

private lemma potential_smooth {C : ℝ} (hC : 0 < C) : ContDiff ℝ ⊤ (potential C) := by
  have hquot : ContDiff ℝ ⊤ (fun x => phase x / denominator C x) :=
    phase_smooth.div (denominator_smooth C) (fun x => (denominator_pos hC x).ne')
  have hsin : ContDiff ℝ ⊤ (fun x => sin x ^ 4) := Real.contDiff_sin.pow 4
  have hsinCos : ContDiff ℝ ⊤ (fun x => sin x * cos x) :=
    Real.contDiff_sin.mul Real.contDiff_cos
  exact (((contDiff_const.mul (hquot.pow 2)).mul hsin).add
    ((contDiff_const.mul (envelope_smooth hC)).mul hsin)).add
    ((contDiff_const.mul hquot).mul hsinCos)

private lemma phase_deriv (x : ℝ) : HasDerivAt phase (2 * sin x ^ 2) x := by
  unfold phase
  convert (hasDerivAt_id x).sub ((hasDerivAt_sin x).mul (hasDerivAt_cos x)) using 1 <;>
    first | rfl | nlinarith only [sin_sq_add_cos_sq x]

private noncomputable def denominatorSlope (x : ℝ) : ℝ :=
  4 * (phase x * sin x ^ 2)

private lemma denominator_deriv (C x : ℝ) :
    HasDerivAt (denominator C) (denominatorSlope x) x := by
  unfold denominator denominatorSlope
  convert (hasDerivAt_const x (C ^ 2)).add ((phase_deriv x).pow 2) using 1 <;>
    first | rfl | ring

private lemma denominatorSlope_deriv (x : ℝ) :
    HasDerivAt denominatorSlope (8 * sin x ^ 4 + 8 * phase x * sin x * cos x) x := by
  unfold denominatorSlope
  convert ((phase_deriv x).mul ((hasDerivAt_sin x).pow 2)).const_mul 4 using 1 <;>
    first | rfl | (simp only [Pi.pow_apply]; ring)

private noncomputable def envelopeSlope (C x : ℝ) : ℝ :=
  -denominatorSlope x / denominator C x ^ 2

private lemma envelope_deriv {C : ℝ} (hC : 0 < C) (x : ℝ) :
    HasDerivAt (envelope C) (envelopeSlope C x) x :=
  (denominator_deriv C x).inv (denominator_pos hC x).ne'

private lemma envelopeSlope_deriv {C : ℝ} (hC : 0 < C) (x : ℝ) :
    HasDerivAt (envelopeSlope C)
      (2 * denominatorSlope x ^ 2 / denominator C x ^ 3 -
        (8 * sin x ^ 4 + 8 * phase x * sin x * cos x) / denominator C x ^ 2) x := by
  unfold envelopeSlope
  have hd := (denominator_pos hC x).ne'
  convert (denominatorSlope_deriv x).neg.fun_div
    ((denominator_deriv C x).pow 2) (pow_ne_zero 2 hd) using 1 <;>
    first
    | rfl
    | simp only [Pi.neg_apply, Pi.pow_apply]
      field_simp [hd]
      ring

private lemma wave_equation {C : ℝ} (hC : 0 < C) (x : ℝ) :
    -deriv (deriv (wave C)) x + potential C x * wave C x = wave C x := by
  have hfirst (y : ℝ) :
      deriv (wave C) y = cos y * envelope C y + sin y * envelopeSlope C y :=
    ((hasDerivAt_sin y).mul (envelope_deriv hC y)).deriv
  rw [funext hfirst]
  rw [(((hasDerivAt_cos x).fun_mul (envelope_deriv hC x)).fun_add
    ((hasDerivAt_sin x).fun_mul (envelopeSlope_deriv hC x))).deriv]
  unfold wave potential envelopeSlope envelope denominatorSlope
  field_simp [(denominator_pos hC x).ne']
  ring

private lemma abs_sin_mul_cos_le_one (x : ℝ) : |sin x * cos x| ≤ 1 := by
  rw [abs_mul]
  simpa using
    mul_le_mul (abs_sin_le_one x) (abs_cos_le_one x) (abs_nonneg _) zero_le_one

private lemma abs_le_phase_add_one (x : ℝ) : |x| ≤ |phase x| + 1 := by
  calc
    |x| = |phase x + sin x * cos x| := by rw [phase, sub_add_cancel]
    _ ≤ |phase x| + |sin x * cos x| := abs_add_le _ _
    _ ≤ |phase x| + 1 := add_le_add (le_refl _) (abs_sin_mul_cos_le_one x)

/-- Either a large parameter or a large phase makes both rational factors small. -/
private lemma potential_bound {C A x : ℝ} (hC : 0 < C) (hA : 1 ≤ A)
    (hqden : |phase x| * A ≤ denominator C x) (hrden : A ≤ denominator C x) :
    |potential C x| ≤ 56 / A := by
  have hd := denominator_pos hC x
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hq : |phase x / denominator C x| ≤ A⁻¹ := by
    rwa [abs_div, abs_of_pos hd, div_le_iff₀ hd, inv_mul_eq_div, le_div_iff₀ hApos]
  have hr : envelope C x ≤ A⁻¹ := inv_anti₀ hApos hrden
  have hq1 : |phase x / denominator C x| ≤ 1 :=
    hq.trans (by simpa using inv_anti₀ zero_lt_one hA)
  have hq2 : |phase x / denominator C x| ^ 2 ≤ A⁻¹ :=
    (by
      simpa only [pow_two, mul_one] using
        mul_le_mul_of_nonneg_left hq1 (abs_nonneg (phase x / denominator C x)) :
      |phase x / denominator C x| ^ 2 ≤ |phase x / denominator C x|).trans hq
  have hs : |sin x| ^ 4 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one x) 4
  have henv : 0 ≤ envelope C x := inv_nonneg.mpr hd.le
  unfold potential
  calc
    |32 * (phase x / denominator C x) ^ 2 * sin x ^ 4 +
        (-8) * envelope C x * sin x ^ 4 +
        (-16) * (phase x / denominator C x) * (sin x * cos x)| ≤
        |32 * (phase x / denominator C x) ^ 2 * sin x ^ 4| +
        |(-8) * envelope C x * sin x ^ 4| +
        |(-16) * (phase x / denominator C x) * (sin x * cos x)| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
    _ = 32 * |phase x / denominator C x| ^ 2 * |sin x| ^ 4 +
        8 * envelope C x * |sin x| ^ 4 +
        16 * |phase x / denominator C x| * |sin x * cos x| := by
      rw [abs_mul (-(16 : ℝ) * (phase x / denominator C x))]
      simp only [abs_mul, abs_pow, abs_of_nonneg henv]
      norm_num
    _ ≤ 32 * A⁻¹ * 1 + 8 * A⁻¹ * 1 + 16 * A⁻¹ * 1 := by
      have := abs_sin_mul_cos_le_one x
      gcongr
    _ = 56 / A := by rw [div_eq_mul_inv]; ring

private lemma uniform_bound {C : ℝ} (hC : 1 ≤ C) (x : ℝ) :
    |potential C x| ≤ 56 / C := by
  apply potential_bound (zero_lt_one.trans_le hC) hC
  · unfold denominator
    nlinarith only [sq_nonneg (C - |phase x|), sq_abs (phase x),
      mul_nonneg (zero_lt_one.trans_le hC).le (abs_nonneg (phase x))]
  · unfold denominator
    nlinarith only [hC, sq_nonneg (C - 1), sq_nonneg (phase x)]

private lemma tail_bound {C A x : ℝ} (hC : 0 < C) (hA : 1 ≤ A) (hx : A + 1 ≤ |x|) :
    |potential C x| ≤ 56 / A := by
  have hphase : A ≤ |phase x| := by linarith only [hx, abs_le_phase_add_one x]
  have hprod : |phase x| * A ≤ phase x ^ 2 := by
    rw [← sq_abs, pow_two]
    exact mul_le_mul_of_nonneg_left hphase (abs_nonneg _)
  have hsq : phase x ^ 2 ≤ denominator C x := le_add_of_nonneg_left (sq_nonneg C)
  refine potential_bound hC hA (hprod.trans hsq) ?_
  calc
    A ≤ |phase x| := hphase
    _ = |phase x| * 1 := (mul_one _).symm
    _ ≤ |phase x| * A := mul_le_mul_of_nonneg_left hA (abs_nonneg _)
    _ ≤ denominator C x := hprod.trans hsq

private lemma wave_square_integrable {C : ℝ} (hC : 1 ≤ C) :
    Integrable (fun x => wave C x ^ 2) := by
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  refine (integrable_inv_one_add_sq.const_mul 3).mono'
    ((wave_smooth hCpos).continuous.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hs : sin x ^ 2 ≤ 1 := by
    nlinarith only [sin_sq_add_cos_sq x, sq_nonneg (cos x)]
  have hd : 1 ≤ denominator C x := by
    unfold denominator
    nlinarith only [hC, sq_nonneg (C - 1), sq_nonneg (phase x)]
  have hr : 0 ≤ envelope C x := inv_nonneg.mpr (denominator_pos hCpos x).le
  have hr1 : envelope C x ≤ 1 := by
    simpa [envelope] using inv_anti₀ zero_lt_one hd
  have hr2 : envelope C x ^ 2 ≤ envelope C x := by
    simpa [pow_two] using mul_le_mul_of_nonneg_left hr1 hr
  have hx2 : x ^ 2 ≤ (|phase x| + 1) ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_phase_add_one x) 2
  have hcomparison : 1 + x ^ 2 ≤ 3 * denominator C x := by
    unfold denominator
    nlinarith only [hx2, sq_abs (phase x), sq_nonneg (|phase x| - 1),
      hC, sq_nonneg (C - 1), sq_nonneg (phase x)]
  calc
    wave C x ^ 2 = sin x ^ 2 * envelope C x ^ 2 := by rw [wave, mul_pow]
    _ ≤ 1 * envelope C x := mul_le_mul hs hr2 (sq_nonneg _) zero_le_one
    _ = (denominator C x)⁻¹ := one_mul _
    _ ≤ ((1 + x ^ 2) / 3)⁻¹ :=
      inv_anti₀ (by positivity) ((div_le_iff₀ (by norm_num)).2 (by linarith only [hcomparison]))
    _ = 3 * (1 + x ^ 2)⁻¹ := by rw [inv_div, div_eq_mul_inv]

private lemma reciprocal_bound_lt {δ : ℝ} (hδ : 0 < δ) :
    56 / (1 + 56 / δ) < δ := by
  have hden : 0 < 1 + 56 / δ := by positivity
  apply (div_lt_iff₀ hden).2
  calc
    56 < δ + 56 := by linarith
    _ = δ * (1 + 56 / δ) := by field_simp [hδ.ne']

private theorem construction (ε : ℝ) (hε : 0 < ε) :
    ∃ V ψ : ℝ → ℝ,
      ContDiff ℝ ⊤ V ∧ ContDiff ℝ ⊤ ψ ∧
      (∀ x, |V x| < ε) ∧
      (∀ η : ℝ, 0 < η → ∃ R : ℝ, ∀ x, R ≤ |x| → |V x| < η) ∧
      (∃ x, ψ x ≠ 0) ∧ Integrable (fun x => ψ x ^ 2) ∧
      ∀ x, -deriv (deriv ψ) x + V x * ψ x = ψ x := by
  let C := 1 + 56 / ε
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  refine ⟨potential C, wave C, potential_smooth hCpos, wave_smooth hCpos,
    fun x => (uniform_bound hC x).trans_lt (reciprocal_bound_lt hε), ?_, ?_,
    wave_square_integrable hC, wave_equation hCpos⟩
  · intro η hη
    let A := 1 + 56 / η
    have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
    exact ⟨A + 1, fun x hx => (tail_bound hCpos hA hx).trans_lt (reciprocal_bound_lt hη)⟩
  · refine ⟨π / 2, ?_⟩
    rw [wave, sin_pi_div_two, one_mul, envelope]
    exact inv_ne_zero (denominator_pos hCpos _).ne'

end OMA.Mo443116

theorem OMA.solution : type_of% @OMA.S_mo_443116.main := OMA.Mo443116.construction
