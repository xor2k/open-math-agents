import OMAStatements.S_mo_320541

open scoped Interval
open OMA.S_mo_320541

namespace OMA.P_mo_320541

private noncomputable def rescale (s : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt s * f x

private lemma mass_pos {f : ℝ → ℝ} (hf : PositivePeriodic f) : 0 < mass f := by
  exact intervalIntegral.intervalIntegral_pos_of_pos
    ((hf.1.continuous.pow 2).intervalIntegrable 0 1)
    (fun x => sq_pos_of_pos (hf.2.2 x)) zero_lt_one

private lemma positivePeriodic_rescale {f : ℝ → ℝ} (hf : PositivePeriodic f)
    {s : ℝ} (hs : 0 < s) : PositivePeriodic (rescale s f) := by
  refine ⟨contDiff_const.mul hf.1, ?_, fun x => mul_pos (Real.sqrt_pos.2 hs) (hf.2.2 x)⟩
  intro x
  change Real.sqrt s * f (x + 1) = Real.sqrt s * f x
  rw [hf.2.1 x]

private lemma mass_rescale (f : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    mass (rescale s f) = s * mass f := by
  simp only [mass, rescale, mul_pow, Real.sq_sqrt hs, intervalIntegral.integral_const_mul]

private lemma energy_rescale {f : ℝ → ℝ} (hf : PositivePeriodic f)
    {s : ℝ} (hs : 0 < s) :
    energy (rescale s f) = s * energy f - (mass f / 2) * (s * Real.log s) := by
  have hsq : IntervalIntegrable (fun x => f x ^ 2) MeasureTheory.volume 0 1 :=
    (hf.1.continuous.pow 2).intervalIntegrable 0 1
  have hlog : IntervalIntegrable (fun x => f x ^ 2 * Real.log (f x)) MeasureTheory.volume 0 1 :=
    ((hf.1.continuous.pow 2).mul
      (hf.1.continuous.log fun x => (hf.2.2 x).ne')).intervalIntegrable 0 1
  have hderiv (x : ℝ) : deriv (rescale s f) x = Real.sqrt s * deriv f x :=
    deriv_const_mul_field _
  have hsplit : (fun x => s * f x ^ 2 * Real.log (Real.sqrt s * f x)) =
      fun x => s * (f x ^ 2 * Real.log (f x)) + (s * (Real.log s / 2)) * f x ^ 2 := by
    funext x
    rw [Real.log_mul (Real.sqrt_pos.2 hs).ne' (hf.2.2 x).ne', Real.log_sqrt hs.le]
    ring
  simp only [energy, hderiv, rescale, mul_pow, Real.sq_sqrt hs.le]
  rw [hsplit, intervalIntegral.integral_add
    (hlog.const_mul s) (hsq.const_mul (s * (Real.log s / 2)))]
  simp only [intervalIntegral.integral_const_mul, mass]
  ring

private lemma midpoint_log_pos {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    0 < (1 - d) * Real.log (1 - d) + (1 + d) * Real.log (1 + d) := by
  have hminus : 1 - d ∈ Set.Ici (0 : ℝ) := sub_nonneg.2 hd'.le
  have hplus : 1 + d ∈ Set.Ici (0 : ℝ) := by
    change 0 ≤ 1 + d
    positivity
  have hne : 1 - d ≠ 1 + d := by linarith
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have h := Real.strictConvexOn_mul_log.2 hminus hplus hne hhalf hhalf (by norm_num)
  change ((1 / 2) * (1 - d) + (1 / 2) * (1 + d)) *
    Real.log ((1 / 2) * (1 - d) + (1 / 2) * (1 + d)) <
    (1 / 2) * ((1 - d) * Real.log (1 - d)) + (1 / 2) * ((1 + d) * Real.log (1 + d)) at h
  rw [show (1 / 2) * (1 - d) + (1 / 2) * (1 + d) = 1 by ring, Real.log_one, mul_zero] at h
  linarith

private lemma energy_midpoint {f : ℝ → ℝ} (hf : PositivePeriodic f)
    {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    energy (rescale (1 - d) f) + energy (rescale (1 + d) f) < 2 * energy f := by
  calc
    _ = 2 * energy f - (mass f / 2) *
        ((1 - d) * Real.log (1 - d) + (1 + d) * Real.log (1 + d)) := by
      rw [energy_rescale hf (sub_pos.2 hd'), energy_rescale hf (by positivity : 0 < 1 + d)]
      ring
    _ < _ := sub_lt_self _ (mul_pos (half_pos (mass_pos hf)) (midpoint_log_pos hd hd'))

end OMA.P_mo_320541

open OMA.P_mo_320541

/-- Opposite mass transfers preserve the total mass, and strict concavity of the
energy along these transfers forces one of them to lower the energy. -/
theorem OMA.solution : type_of% @OMA.S_mo_320541.main := by
  intro f g hf hg hmass
  have hm := mass_pos hf
  have hn := mass_pos hg
  have hm' : mass f < 1 := by linarith
  have hn' : mass g < 1 := by linarith
  have hfm : 0 < 1 - mass g := sub_pos.2 hn'
  have hfp : 0 < 1 + mass g := by positivity
  have hgm : 0 < 1 - mass f := sub_pos.2 hm'
  have hgp : 0 < 1 + mass f := by positivity
  let u₁ := rescale (1 - mass g) f
  let v₁ := rescale (1 + mass f) g
  let u₂ := rescale (1 + mass g) f
  let v₂ := rescale (1 - mass f) g
  have hmass₁ : mass u₁ + mass v₁ = 1 := by
    dsimp only [u₁, v₁]
    rw [mass_rescale f hfm.le, mass_rescale g hgp.le]
    linear_combination hmass
  have hmass₂ : mass u₂ + mass v₂ = 1 := by
    dsimp only [u₂, v₂]
    rw [mass_rescale f hfp.le, mass_rescale g hgm.le]
    linear_combination hmass
  have hfE : energy u₁ + energy u₂ < 2 * energy f := energy_midpoint hf hn hn'
  have hgE : energy v₂ + energy v₁ < 2 * energy g := energy_midpoint hg hm hm'
  by_cases h : energy u₁ + energy v₁ < energy f + energy g
  · exact ⟨u₁, v₁, positivePeriodic_rescale hf hfm, positivePeriodic_rescale hg hgp, hmass₁, h⟩
  · have h' : energy u₂ + energy v₂ < energy f + energy g := by linarith
    exact ⟨u₂, v₂, positivePeriodic_rescale hf hfp, positivePeriodic_rescale hg hgm, hmass₂, h'⟩
