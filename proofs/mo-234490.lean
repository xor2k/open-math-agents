import OMAStatements.S_mo_234490
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_234490.main := by
  intro H A θ v I hv hH hval hderiv
  have hrpow : HasDerivAt (fun x : ℝ => x ^ θ) (θ * v ^ (θ - 1)) v := by
    exact Real.hasDerivAt_rpow_const (Or.inl hv.ne')
  have hprod : HasDerivAt (fun x : ℝ => A * x ^ θ * H x)
      ((A * (θ * v ^ (θ - 1))) * H v + (A * v ^ θ) * deriv H v) v := by
    have h1 : HasDerivAt (fun x : ℝ => A * x ^ θ) (A * (θ * v ^ (θ - 1))) v :=
      hrpow.const_mul A
    exact h1.mul hH.hasDerivAt
  have hderiv_eq : (A * (θ * v ^ (θ - 1))) * H v + (A * v ^ θ) * deriv H v = 1 := by
    rw [← hprod.deriv]
    exact hderiv
  have hvpow : v * v ^ (θ - 1) = v ^ θ := by
    conv_rhs => rw [show θ = 1 + (θ - 1) by ring]
    rw [Real.rpow_add hv, Real.rpow_one]
  have hmul : v * H v * ((A * (θ * v ^ (θ - 1))) * H v + (A * v ^ θ) * deriv H v) = v * H v * 1 :=
    congrArg (v * H v * ·) hderiv_eq
  have hcalc : v * H v * ((A * (θ * v ^ (θ - 1))) * H v + (A * v ^ θ) * deriv H v) =
      θ * (A * v ^ θ * H v) * H v + v * (A * v ^ θ * H v) * deriv H v := by
    calc v * H v * ((A * (θ * v ^ (θ - 1))) * H v + (A * v ^ θ) * deriv H v)
        = θ * (A * (v * v ^ (θ - 1)) * H v) * H v + v * (A * v ^ θ * H v) * deriv H v := by ring
      _ = θ * (A * v ^ θ * H v) * H v + v * (A * v ^ θ * H v) * deriv H v := by rw [hvpow]
  rw [hcalc, hval] at hmul
  linarith
