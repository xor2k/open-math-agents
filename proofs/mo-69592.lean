import OMAStatements.S_mo_69592
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

open MeasureTheory Filter Topology
namespace PadicAverage

variable {p : ℕ} [Fact p.Prime]

lemma small (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]

lemma unitNorm (x : ℤ_[p]) (h : PadicInt.toZMod x ≠ 0) : ‖x‖ = 1 := by
  exact le_antisymm x.norm_le_one (le_of_not_gt fun e =>
    h ((small x).2 ((PadicInt.norm_lt_one_iff_dvd x).1 e)))

variable [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
  (μ : Measure ℤ_[p]) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]

lemma digit (x : ℤ_[p]) (i : ZMod p) :
    (∫ y, ‖(x - i.val) + (p : ℤ_[p]) * y‖ ∂μ) =
      1 + if i = PadicInt.toZMod x then
        (p : ℝ)⁻¹ * (∫ y, ‖y‖ ∂μ) - 1 else 0 := by
  split_ifs with h
  · obtain ⟨z, hz⟩ := (small (x - (i.val : ℤ_[p]))).1 (by simp [← h])
    simp_rw [hz, ← mul_add, norm_mul, PadicInt.norm_p]
    rw [integral_const_mul, integral_add_left_eq_self (fun y : ℤ_[p] => ‖y‖)]
    ring
  · have e (y : ℤ_[p]) : ‖(x - i.val) + (p : ℤ_[p]) * y‖ = 1 := by
      apply unitNorm
      simpa [sub_eq_zero] using Ne.symm h
    simp_rw [e]
    simp

lemma mean : (∫ x, ‖x‖ ∂μ) = (p : ℝ) / (p + 1 : ℝ) := by
  let F (i : ZMod p) (x y : ℤ_[p]) := ‖(x - i.val) + (p : ℤ_[p]) * y‖
  have hi (i : ZMod p) : Integrable (Function.uncurry (F i)) (μ.prod μ) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold Function.uncurry F
    fun_prop
  let m := ∫ x, ‖x‖ ∂μ
  have he (i : ZMod p) : (∫ x, ∫ y, F i x y ∂μ ∂μ) = m := by
    rw [integral_integral_swap (hi i)]
    have e (y : ℤ_[p]) : (∫ x, F i x y ∂μ) = m := by
      simp only [F, sub_eq_add_neg, add_assoc]
      exact integral_add_right_eq_self (μ := μ) (fun x : ℤ_[p] => ‖x‖) _
    simp [e]
  have hs : (p : ℝ) * m = (p : ℝ) + ((p : ℝ)⁻¹ * m - 1) := by
    calc
      _ = ∑ i : ZMod p, ∫ x, ∫ y, F i x y ∂μ ∂μ := by simp [he, ZMod.card]
      _ = ∫ x, ∑ i : ZMod p, ∫ y, F i x y ∂μ ∂μ := by
        exact (integral_finsetSum _ (fun i _ => (hi i).integral_prod_left)).symm
      _ = _ := by
        simp only [F, digit, Finset.sum_add_distrib]
        simp [ZMod.card, m]
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  change m = _
  apply mul_left_cancel₀ (show (p : ℝ) - 1 ≠ 0 by linarith)
  have hp' : (0 : ℝ) < p := by linarith
  field_simp at hs ⊢
  linarith

lemma quadratic (hp : p ≠ 2) :
    (∫ x, ‖x ^ 2 - 1‖ ∂μ) = ((p : ℝ) - 1) / ((p : ℝ) + 1) := by
  have two : (2 : ZMod p) ≠ 0 := by
    have h : 2 < p := lt_of_le_of_ne (Fact.out : p.Prime).two_le (Ne.symm hp)
    have e := ZMod.val_natCast_of_lt h
    norm_num at e
    intro hz
    simp [hz] at e
  have eq (x : ℤ_[p]) : ‖x ^ 2 - 1‖ = ‖-1 + x‖ + ‖1 + x‖ - 1 := by
    rw [show x ^ 2 - 1 = (-1 + x) * (1 + x) by ring, norm_mul]
    by_cases h : PadicInt.toZMod (-1 + x) = 0
    · have h' : PadicInt.toZMod (1 + x) ≠ 0 := by
        rw [show (1 : ℤ_[p]) + x = 2 + (-1 + x) by ring, map_add, h, add_zero, map_ofNat]
        exact two
      rw [unitNorm _ h']
      ring
    · rw [unitNorm _ h]
      ring
  have hi (a : ℤ_[p]) : Integrable (fun x => ‖a + x‖) μ :=
    (continuous_const.add continuous_id).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [eq]
  rw [integral_sub (show Integrable (fun x => ‖-1 + x‖ + ‖1 + x‖) μ from (hi (-1)).add (hi 1)) (integrable_const _), integral_add (hi _) (hi _),
    integral_add_left_eq_self (fun x : ℤ_[p] => ‖x‖),
    integral_add_left_eq_self (fun x : ℤ_[p] => ‖x‖), mean μ]
  simp
  field_simp
  ring

lemma realIntegral :
    (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..(1 : ℝ), |x ^ 2 - 1| = 2 / 3 := by
  have e : (∫ x in (-1 : ℝ)..1, |x ^ 2 - 1|) = ∫ x in (-1 : ℝ)..1, 1 - x ^ 2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    dsimp only
    rw [abs_of_nonpos (by nlinarith [hx.1, hx.2])]
    ring
  rw [e, intervalIntegral.integral_sub intervalIntegrable_const
    ((show Continuous (fun x : ℝ => x ^ 2) by fun_prop).intervalIntegrable _ _), intervalIntegral.integral_const, integral_pow]
  norm_num

lemma value (f : Polynomial ℤ) (p : ℕ) [Fact p.Prime] :
    ∃ r : ℝ, ∀ [_m : MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
      (ν : Measure ℤ_[p]) [ν.IsAddHaarMeasure] [IsProbabilityMeasure ν],
      (∫ x, Polynomial.aeval ‖x‖ f ∂ν) = r := by
  by_contra! h
  obtain ⟨m, b, ν, hν, iν, _⟩ := h 0
  obtain ⟨m', b', ν', hν', iν', ne⟩ := h (∫ x, Polynomial.aeval ‖x‖ f ∂ν)
  have e : m' = m := b'.measurable_eq.trans b.measurable_eq.symm
  subst m'
  exact ne (by rw [Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure ν' ν])

end PadicAverage

open PadicAverage

theorem OMA.solution : type_of% @OMA.S_mo_69592.main := by
  classical
  constructor
  · intro f
    let L := (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..(1 : ℝ), Polynomial.aeval |x| f
    let g (n : ℕ) := if h : n.Prime then
      (@value f n ⟨h⟩).choose else L
    refine ⟨fun t => if t < 2 then L else g ⌊t⌋₊, ?_, ?_⟩
    · intro p hp m b μ hμ iμ
      have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
      dsimp only
      rw [if_neg (not_lt.mpr h), Nat.floor_natCast]
      unfold g
      rw [dif_pos hp.out]
      exact (value f p).choose_spec μ
    · apply (tendsto_const_nhds (x := L)).congr'
      filter_upwards [gt_mem_nhds (by norm_num : (1 : ℝ) < 2)] with t ht
      exact (if_pos ht).symm
  · refine ⟨?_, ?_, realIntegral, by norm_num⟩
    · intro p hp h m b μ hμ iμ
      exact quadratic μ h
    · have h : ContinuousAt (fun t : ℝ => (t - 1) / (t + 1)) 1 := by
        fun_prop (disch := norm_num)
      simpa using h.tendsto
