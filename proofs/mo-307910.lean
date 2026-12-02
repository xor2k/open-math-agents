import OMAStatements.S_mo_307910

open MeasureTheory Set OMA.S_mo_307910
open scoped MeasureTheory

private theorem binary_optimal (a b c d x : ℝ) (hab : a < b) (hcd : c < d)
    (hx : x ∈ Icc a b) (hx' : x ∈ Icc c d) :
    feasible a b c d x (comonotone a b c d x) ∧
    ∀ r : Row, feasible a b c d x r →
      loss a b c d (comonotone a b c d x) ≤ loss a b c d r ∧
      (loss a b c d r = loss a b c d (comonotone a b c d x) ↔
        r = comonotone a b c d x) := by
  let p := (x - a) / (b - a)
  let q := (x - c) / (d - c)
  let t := min p q
  have hab' : 0 < b - a := sub_pos.mpr hab
  have hcd' : 0 < d - c := sub_pos.mpr hcd
  have hp₀ : 0 ≤ p := div_nonneg (sub_nonneg.mpr hx.1) hab'.le
  have hq₀ : 0 ≤ q := div_nonneg (sub_nonneg.mpr hx'.1) hcd'.le
  have hp₁ : p ≤ 1 := (div_le_iff₀ hab').mpr (by linarith [hx.2])
  have hq₁ : q ≤ 1 := (div_le_iff₀ hcd').mpr (by linarith [hx'.2])
  have hp : p * (b - a) = x - a := div_mul_cancel₀ _ hab'.ne'
  have hq : q * (d - c) = x - c := div_mul_cancel₀ _ hcd'.ne'
  have htY : t ≤ p := min_le_left _ _
  have htZ : t ≤ q := min_le_right _ _
  have hrow : comonotone a b c d x = ⟨1 - p - q + t, q - t, p - t, t⟩ := rfl
  rw [hrow]
  refine ⟨?_, ?_⟩
  · refine ⟨?_, sub_nonneg.mpr htZ, sub_nonneg.mpr htY, le_min hp₀ hq₀, ?_, ?_, ?_⟩
    · rcases le_total p q with hpq | hqp
      · rw [show t = p from min_eq_left hpq]
        linarith
      · rw [show t = q from min_eq_right hqp]
        linarith
    · dsimp
      ring
    · simp only [highY, sub_add_cancel]
      rw [mul_comm (b - a), hp]
      ring
    · simp only [highZ, sub_add_cancel]
      rw [mul_comm (d - c), hq]
      ring
  · intro r hr
    obtain ⟨_, hrlh, hrhl, _, hsum, hy, hz⟩ := hr
    have hry : r.hl + r.hh = p := by
      rw [← mul_left_inj' hab'.ne', hp, mul_comm]
      linarith only [show a + (b - a) * (r.hl + r.hh) = x from hy]
    have hrz : r.lh + r.hh = q := by
      rw [← mul_left_inj' hcd'.ne', hq, mul_comm]
      linarith only [show c + (d - c) * (r.lh + r.hh) = x from hz]
    have hmax : r.hh ≤ t := le_min (by linarith) (by linarith)
    have hll : r.ll = 1 - p - q + r.hh := by linarith
    have hlh : r.lh = q - r.hh := by linarith
    have hhl : r.hl = p - r.hh := by linarith
    have hcoef : 0 < 2 * (b - a) * (d - c) := by positivity
    -- For fixed marginals the cost is strictly decreasing in the upper-atom mass.
    have hcost : loss a b c d r - loss a b c d ⟨1 - p - q + t, q - t, p - t, t⟩ =
        2 * (b - a) * (d - c) * (t - r.hh) := by
      unfold loss
      rw [hll, hlh, hhl]
      ring
    constructor
    · apply sub_nonneg.mp
      rw [hcost]
      exact mul_nonneg hcoef.le (sub_nonneg.mpr hmax)
    · constructor
      · intro heq
        have hprod : 2 * (b - a) * (d - c) * (t - r.hh) = 0 := by
          rw [← hcost, heq, sub_self]
        have hhh : t = r.hh := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hcoef.ne')
        calc
          r = ⟨r.ll, r.lh, r.hl, r.hh⟩ := rfl
          _ = ⟨1 - p - q + t, q - t, p - t, t⟩ := by rw [hll, hlh, hhl, ← hhh]
      · rintro rfl
        rfl

private theorem loss_bounds {a b c d x : ℝ} {r : Row} (hr : feasible a b c d x r) :
    0 ≤ loss a b c d r ∧
      loss a b c d r ≤ (a - c)^2 + (a - d)^2 + (b - c)^2 + (b - d)^2 := by
  obtain ⟨hll, hlh, hhl, hhh, hsum, _, _⟩ := hr
  unfold loss
  refine ⟨by positivity, ?_⟩
  have bll := mul_le_mul_of_nonneg_right (show r.ll ≤ 1 by linarith) (sq_nonneg (a - c))
  have blh := mul_le_mul_of_nonneg_right (show r.lh ≤ 1 by linarith) (sq_nonneg (a - d))
  have bhl := mul_le_mul_of_nonneg_right (show r.hl ≤ 1 by linarith) (sq_nonneg (b - c))
  have bhh := mul_le_mul_of_nonneg_right (show r.hh ≤ 1 by linarith) (sq_nonneg (b - d))
  linarith only [bll, blh, bhl, bhh]

private theorem integrated_optimal (μ : Measure ℝ) [IsProbabilityMeasure μ] (a b c d : ℝ)
    (hab : a < b) (hcd : c < d) (hs : ∀ᵐ x ∂μ, x ∈ Icc a b ∧ x ∈ Icc c d)
    (r : ℝ → Row) (hll : Measurable (fun x => (r x).ll))
    (hlh : Measurable (fun x => (r x).lh)) (hhl : Measurable (fun x => (r x).hl))
    (hhh : Measurable (fun x => (r x).hh)) (hr : ∀ᵐ x ∂μ, feasible a b c d x (r x)) :
    (∫ x, loss a b c d (comonotone a b c d x) ∂μ) ≤ ∫ x, loss a b c d (r x) ∂μ := by
  have hm : Measurable (fun x => loss a b c d (r x)) := by
    unfold loss
    exact (((hll.mul_const _).add (hlh.mul_const _)).add (hhl.mul_const _)).add (hhh.mul_const _)
  have hi : Integrable (fun x => loss a b c d (r x)) μ := by
    refine (integrable_const ((a - c)^2 + (a - d)^2 + (b - c)^2 + (b - d)^2)).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [hr] with x hx
    rw [Real.norm_of_nonneg (loss_bounds hx).1]
    exact (loss_bounds hx).2
  have hmOpt : Measurable (fun x => loss a b c d (comonotone a b c d x)) := by
    dsimp only [loss, comonotone]
    fun_prop
  have hcost : ∀ᵐ x ∂μ, 0 ≤ loss a b c d (comonotone a b c d x) ∧
      loss a b c d (comonotone a b c d x) ≤ loss a b c d (r x) := by
    filter_upwards [hs, hr] with x hx hxr
    obtain ⟨hfeas, hmin⟩ := binary_optimal a b c d x hab hcd hx.1 hx.2
    exact ⟨(loss_bounds hfeas).1, (hmin (r x) hxr).1⟩
  have hle := hcost.mono (fun _ hx => hx.2)
  exact integral_mono_ae (hi.mono_nonneg hmOpt.aestronglyMeasurable
    (hcost.mono (fun _ hx => hx.1)) hle) hi hle

private theorem symmetric_loss (A B x : ℝ) (hA : 0 < A) (hAB : A ≤ B) :
    loss (-A) A (-B) B (comonotone (-A) A (-B) B x) =
      (B - A)^2 + 2 * (B - A) * |x| := by
  let p := (x - -A) / (A - -A)
  let q := (x - -B) / (B - -B)
  let t := min p q
  have hB := hA.trans_le hAB
  have hscale : 0 < 2 * A * B := by positivity
  have hdenA : A - -A ≠ 0 := by linarith
  have hdenB : B - -B ≠ 0 := by linarith
  have hgap : (p - q) * (2 * A * B) = (B - A) * x := by
    dsimp [p, q]
    field_simp [hdenA, hdenB]
    ring
  have habsGap : |p - q| * (2 * A * B) = (B - A) * |x| := by
    have h := congrArg abs hgap
    rwa [abs_mul (p - q), abs_of_pos hscale, abs_mul (B - A),
      abs_of_nonneg (sub_nonneg.mpr hAB)] at h
  have hoff : p + q - 2 * t = |p - q| := by
    rcases le_total p q with hpq | hqp
    · rw [show t = p from min_eq_left hpq, abs_of_nonpos (sub_nonpos.mpr hpq)]
      ring
    · rw [show t = q from min_eq_right hqp, abs_of_nonneg (sub_nonneg.mpr hqp)]
      ring
  calc
    _ = (B - A)^2 + 4 * A * B * (p + q - 2 * t) := by
      change (1 - p - q + t) * (-A - -B)^2 + (q - t) * (-A - B)^2 +
        (p - t) * (A - -B)^2 + t * (A - B)^2 = _
      ring
    _ = (B - A)^2 + 2 * (|p - q| * (2 * A * B)) := by rw [hoff]; ring
    _ = _ := by rw [habsGap]; ring

private theorem second_eq_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) : second μ f = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with ω hω
  simp only [Real.inner_apply, hω, pow_two]

-- Pulling X out of the conditional expectation gives the cross term E[XY] = E[X²].
private theorem second_sub_of_condExp {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m₀)
    {X Y : Ω → ℝ} (hXm : AEStronglyMeasurable[m] X μ) (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) (hcond : μ[Y | m] =ᵐ[μ] X) :
    second μ Y - second μ X = second μ (Y - X) := by
  have hXY : Integrable (X * Y) μ := hX.integrable_mul hY
  have hcross : (∫ ω, (X * Y) ω ∂μ) = second μ X := by
    rw [← integral_condExp (f := X * Y) hm]
    apply integral_congr_ae
    filter_upwards [condExp_mul_of_aestronglyMeasurable_left hXm hXY
      (hY.integrable (by norm_num)), hcond] with ω hpull hω
    simpa only [Pi.mul_apply, hω, pow_two] using hpull
  have htwice : Integrable (fun ω => 2 * (X * Y) ω) μ := hXY.const_mul 2
  calc
    _ = second μ Y - 2 * (∫ ω, (X * Y) ω ∂μ) + second μ X := by rw [hcross]; ring
    _ = _ := by
      unfold second
      rw [← integral_const_mul, ← integral_sub hY.integrable_sq htwice,
        ← integral_add (hY.integrable_sq.sub' htwice) hX.integrable_sq]
      apply integral_congr_ae
      exact ae_of_all _ (fun ω => by simp only [Pi.mul_apply, Pi.sub_apply]; ring)

private theorem variance_estimate {Ω : Type*} (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (X Y Z : Ω → ℝ)
    (hm : m ≤ m₀) (hXm : AEStronglyMeasurable[m] X μ) (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ) (hYcond : μ[Y | m] =ᵐ[μ] X)
    (hZcond : μ[Z | m] =ᵐ[μ] X) :
    varianceBound μ X Y Z ≤ second μ (Y - Z) ∧
    (∀ (W : Ω → ℝ) (a b : ℝ), MemLp W 2 μ → 0 ≤ a → 0 ≤ b →
      (Y - X) =ᵐ[μ] (a • W) → (Z - X) =ᵐ[μ] (b • W) →
      second μ (Y - Z) = varianceBound μ X Y Z) := by
  let U := (hY.sub hX).toLp (Y - X)
  let V := (hZ.sub hX).toLp (Z - X)
  have hUV : (hY.sub hZ).toLp (Y - Z) = U - V := by
    dsimp only [U, V]
    rw [← MemLp.toLp_sub]
    refine MemLp.toLp_congr _ _ (ae_of_all _ ?_)
    intro ω
    simp only [Pi.sub_apply]
    ring
  have hsecond : second μ (Y - Z) = ‖U - V‖ ^ 2 := by
    rw [second_eq_norm_sq (hY.sub hZ), hUV]
  have hbound : varianceBound μ X Y Z = (‖U‖ - ‖V‖)^2 := by
    unfold varianceBound
    rw [second_sub_of_condExp hm hXm hX hY hYcond, second_sub_of_condExp hm hXm hX hZ hZcond,
      second_eq_norm_sq (hY.sub hX), second_eq_norm_sq (hZ.sub hX),
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  rw [hbound, hsecond]
  refine ⟨sq_le_sq.mpr ?_, ?_⟩
  · simpa only [abs_of_nonneg (norm_nonneg (U - V))] using abs_norm_sub_norm_le U V
  · intro W a b hW ha hb hWa hWb
    let w := hW.toLp W
    have hUa : U = a • w :=
      (MemLp.toLp_congr (hY.sub hX) (hW.const_smul a) hWa).trans (hW.toLp_const_smul a)
    have hVb : V = b • w :=
      (MemLp.toLp_congr (hZ.sub hX) (hW.const_smul b) hWb).trans (hW.toLp_const_smul b)
    calc
      ‖U - V‖ ^ 2 = ((a - b) * ‖w‖) ^ 2 := by
        rw [hUa, hVb, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
      _ = _ := by
        rw [hUa, hVb, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        ring

theorem OMA.solution : type_of% @OMA.S_mo_307910.main := by
  exact ⟨binary_optimal, integrated_optimal, symmetric_loss, variance_estimate⟩
