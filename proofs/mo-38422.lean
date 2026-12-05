import OMAStatements.S_mo_38422
open OMA.S_mo_38422
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_38422.main := by
  intro T hT a f g h x
  have hc (u : Lp ℂ 2 (AddCircle.haarAddCircle (T := T))) (n : ℤ) :
      fourierCoeff (fun t => u t) n = signal a u ((-n : ℤ) / T) := by
    rw [fourierCoeff_eq_intervalIntegral _ _ a, signal]
    have hfun :
        (fun t : ℝ => fourier (-n) (t : AddCircle T) • u (t : AddCircle T)) =
          (fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I *
            (((-n : ℤ) / T : ℝ) : ℂ) * t) * u (t : AddCircle T)) := by
      funext t
      rw [fourier_coe_apply, smul_eq_mul]
      congr 2
      push_cast
      ring
    rw [hfun, Complex.real_smul]
    push_cast
    rw [one_div]
  have hfg : f = g := by
    apply fourierBasis.repr.injective
    apply lp.ext
    funext n
    rw [fourierBasis_repr, fourierBasis_repr, hc, hc]
    exact h (-n)
  rw [hfg]
