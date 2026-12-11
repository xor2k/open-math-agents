import OMAStatements.S_mo_324999

namespace OMA.Mo324999

open Filter Set
open scoped Topology
open OMA.S_mo_324999

private theorem abscissa_lt_two {f : ℕ → ℂ} {L : ℂ → ℂ}
    (hL : ∀ z, AnalyticAt ℂ L z)
    (hEq : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries f s)
    (hne : L ≠ 0) : LSeries.abscissaOfAbsConv f < ((2 : ℝ) : EReal) := by
  by_contra! h
  have hU : IsOpen {s : ℂ | 3 / 2 < s.re ∧ s.re < 2} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hc : (7 / 4 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re ∧ s.re < 2} := by
    norm_num [Complex.div_re]
  apply hne
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := (7 / 4 : ℂ))
    (fun z _ ↦ hL z) analyticOnNhd_const ?_
  filter_upwards [hU.mem_nhds hc] with s hs
  change 3 / 2 < s.re ∧ s.re < 2 at hs
  change L s = 0
  rw [hEq s hs.1, LSeries.eq_zero_of_not_LSeriesSummable]
  intro hsumm
  have hle := h.trans hsumm.abscissaOfAbsConv_le
  exact (not_le_of_gt hs.2) (by exact_mod_cast hle)

private theorem logMul_iterate_apply (f : ℕ → ℂ) (m n : ℕ) :
    (LSeries.logMul^[m] f) n = Complex.log (n : ℂ) ^ m * f n := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Function.iterate_succ_apply', LSeries.logMul, ih, pow_succ']
      exact (mul_assoc _ _ _).symm

private theorem term_eq (E : WeierstrassCurve ℚ) (k n : ℕ) :
    LSeries.term (LSeries.logMul^[k + 2] ((↑) ∘ E.LFunction)) 2 n =
      momentTerm E k n := by
  by_cases hn : n = 0
  · subst n
    simp [momentTerm]
  · rw [LSeries.term_of_ne_zero hn, logMul_iterate_apply, momentTerm]
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
    rfl

end OMA.Mo324999

open Filter Set OMA.S_mo_324999 OMA.Mo324999 in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_324999.main := by
  intro E _ L hL hEq hne
  let f : ℕ → ℂ := (↑) ∘ E.LFunction
  have hEq' : ∀ s : ℂ, 3 / 2 < s.re → L s = LSeries f s := hEq
  have hab : LSeries.abscissaOfAbsConv f < (((2 : ℂ).re : ℝ) : EReal) := by
    simpa using abscissa_lt_two hL hEq' hne
  have hloc : L =ᶠ[𝓝 (2 : ℂ)] LSeries f := by
    have hU : IsOpen {s : ℂ | 3 / 2 < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have htwo : (2 : ℂ) ∈ {s : ℂ | 3 / 2 < s.re} := by norm_num
    filter_upwards [hU.mem_nhds htwo] with s hs
    exact hEq' s hs
  let G := deriv (deriv L)
  have hG : Differentiable ℂ G :=
    (show Differentiable ℂ L from fun z ↦ (hL z).differentiableAt).deriv.deriv
  have hcoef (k : ℕ) :
      (k.factorial : ℂ)⁻¹ * iteratedDeriv k G (2 : ℂ) =
        (-1 : ℂ) ^ k * moment E k := by
    change (k.factorial : ℂ)⁻¹ * iteratedDeriv k (deriv (deriv L)) (2 : ℂ) = _
    rw [← iteratedDeriv_succ', ← iteratedDeriv_succ',
      hloc.iteratedDeriv_eq (k + 2), LSeries_iteratedDeriv (k + 2) hab]
    simp only [LSeries, f, term_eq, moment, pow_add]
    norm_num
    ring
  have hTaylor (w : ℂ) :
      HasSum (fun k ↦ w ^ k * ((-1 : ℂ) ^ k * moment E k)) (G (2 + w)) := by
    simpa only [smul_eq_mul, add_sub_cancel_left, mul_left_comm ((_ : ℂ)⁻¹), hcoef]
      using Complex.hasSum_taylorSeries_of_entire hG (2 : ℂ) (2 + w)
  refine ⟨?_, ?_, ?_⟩
  · intro k
    have h : LSeriesSummable (LSeries.logMul^[k + 2] f) 2 :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa only
        [LSeries.absicssaOfAbsConv_logPowMul] using hab)
    simpa only [f, term_eq] using summable_norm_iff.mpr (show Summable _ from h)
  · have hpoint : (2 : ℂ) + (-1) = 1 := by norm_num
    have hsign (k : ℕ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    simpa only [hpoint, ← mul_assoc, hsign, one_mul] using hTaylor (-1)
  · intro r hr
    have hnorm := summable_norm_iff.mpr (hTaylor (r : ℂ)).summable
    simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hr] using hnorm
