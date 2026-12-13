import OMAStatements.S_mo_480054
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set MeasureTheory Filter
open scoped Topology Interval

namespace OMA.TransportAux

private theorem integral_time_derivative {L : ℝ} (hL : 0 ≤ L)
    (F D : ℝ → ℝ → ℝ)
    (hF : Continuous fun q : ℝ × ℝ => F q.1 q.2)
    (hD : Continuous fun q : ℝ × ℝ => D q.1 q.2)
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (D t x) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ x in 0..L, F s x) (∫ x in 0..L, D t x) t := by
  have hf (s : ℝ) : Continuous (F s) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hg (s : ℝ) : Continuous (D s) :=
    hD.comp (continuous_const.prodMk continuous_id)
  have hcompact : IsCompact (Icc (t - 1) (t + 1) ×ˢ Icc 0 L) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcompact.bddAbove_image hD.norm.continuousOn
  have ht : Ioo (t - 1) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (bound := fun _ => C) ht
    (Eventually.of_forall fun s => (hf s).aestronglyMeasurable)
    ((hf t).intervalIntegrable 0 L) (hg t).aestronglyMeasurable ?_
    (continuous_const.intervalIntegrable 0 L) ?_).2
  · filter_upwards [] with x hx s hs
    rw [uIoc_of_le hL] at hx
    exact hC ⟨(s, x), ⟨Ioo_subset_Icc_self hs, Ioc_subset_Icc_self hx⟩, rfl⟩
  · exact Eventually.of_forall fun x _ s _ => hd s x

end OMA.TransportAux

theorem OMA.solution : type_of% @OMA.S_mo_480054.main := by
  intro L M u ux ut Au V V' hL _ hu hut hux hAu hV hV' hdu hdux hdV hM hflux hdiss hpde
  let E (t : ℝ) := ∫ x in 0..L, (u t x) ^ 2
  let A (t : ℝ) := ∫ x in 0..L, V' x * (u t x) ^ 2
  let B (t : ℝ) := ∫ x in 0..L, u t x * Au t x
  have hus (t : ℝ) : Continuous (u t) :=
    hu.comp (continuous_const.prodMk continuous_id)
  have henergy (t : ℝ) : HasDerivAt E (A t - 2 * B t) t := by
    have htime : HasDerivAt E (∫ x in 0..L, 2 * u t x * ut t x) t :=
      OMA.TransportAux.integral_time_derivative hL.le (fun s x => (u s x) ^ 2)
        (fun s x => 2 * u s x * ut s x) (hu.pow 2) ((continuous_const.mul hu).mul hut)
        (fun s x => by simpa using (hdu s x).fun_pow 2) t
    let P (x : ℝ) := V' x * (u t x) ^ 2
    let Q (x : ℝ) := u t x * Au t x
    let R (x : ℝ) := P x + V x * (2 * u t x * ux t x)
    have hP : Continuous P := hV'.mul ((hus t).pow 2)
    have hQ : Continuous Q := (hus t).mul (hAu t)
    have hR : Continuous R :=
      hP.add (hV.mul ((continuous_const.mul (hus t)).mul (hux t)))
    have hsq (x : ℝ) : HasDerivAt (fun y => (u t y) ^ 2)
        (2 * u t x * ux t x) x := by
      simpa using (hdux t x).fun_pow 2
    have hspace (x : ℝ) : HasDerivAt (fun y => V y * (u t y) ^ 2) (R x) x := by
      exact (hdV x).mul (hsq x)
    have hzero : (∫ x in 0..L, R x) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hspace x)
        (hR.intervalIntegrable 0 L), hflux t, sub_self]
    have hpoint : (fun x => 2 * u t x * ut t x) = fun x => P x - 2 * Q x - R x := by
      funext x
      have hx : ut t x = -Au t x - V x * ux t x := by linarith [hpde t x]
      rw [hx]
      dsimp [P, Q, R]
      ring
    have hQ₂ : Continuous (fun x => 2 * Q x) := continuous_const.mul hQ
    have hcalc :
        (∫ x in 0..L, P x - 2 * Q x - R x) = A t - 2 * B t := by
      calc
        _ = (∫ x in 0..L, P x - 2 * Q x) - (∫ x in 0..L, R x) :=
          intervalIntegral.integral_sub ((hP.sub hQ₂).intervalIntegrable 0 L)
            (hR.intervalIntegrable 0 L)
        _ = ∫ x in 0..L, P x - 2 * Q x := by rw [hzero, sub_zero]
        _ = (∫ x in 0..L, P x) - (∫ x in 0..L, 2 * Q x) :=
          intervalIntegral.integral_sub (hP.intervalIntegrable 0 L)
            (hQ₂.intervalIntegrable 0 L)
        _ = A t - 2 * B t := by rw [intervalIntegral.integral_const_mul]
    rwa [hpoint, hcalc] at htime
  have hle (t : ℝ) : A t - 2 * B t ≤ M * E t := by
    have hbound : A t ≤ M * E t := by
      change (∫ x in 0..L, V' x * (u t x) ^ 2) ≤ M * (∫ x in 0..L, (u t x) ^ 2)
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hL.le
      · exact (hV'.mul ((hus t).pow 2)).intervalIntegrable 0 L
      · exact (continuous_const.mul ((hus t).pow 2)).intervalIntegrable 0 L
      · intro x hx
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM x hx)) (sq_nonneg _)
    have hB : 0 ≤ B t := hdiss t
    linarith
  constructor
  · intro t
    exact ⟨henergy t, (henergy t).deriv.symm ▸ hle t⟩
  · let G (t : ℝ) := Real.exp (-(M * t)) * E t
    have hg (t : ℝ) : HasDerivAt G
        (Real.exp (-(M * t)) * (A t - 2 * B t - M * E t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -(M * s)) (-M) t := by
        simpa only [id_eq, mul_one, neg_mul] using (hasDerivAt_id t).const_mul (-M)
      have hh := ((Real.hasDerivAt_exp _).comp t hlin).mul (henergy t)
      change HasDerivAt G
        (Real.exp (-(M * t)) * (-M) * E t + Real.exp (-(M * t)) * (A t - 2 * B t)) t at hh
      convert hh using 1 <;> ring
    have hanti : Antitone G :=
      antitone_of_deriv_nonpos (fun t => (hg t).differentiableAt) fun t => by
        rw [(hg t).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hle t))
    intro t ht
    have h := hanti ht
    change Real.exp (-(M * t)) * E t ≤ Real.exp (-(M * 0)) * E 0 at h
    rw [mul_zero, neg_zero, Real.exp_zero, one_mul] at h
    have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (M * t)).le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hm
    exact hm
