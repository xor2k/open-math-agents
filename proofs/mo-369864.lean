import OMAStatements.S_mo_369864
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_369864.main := by
  intro V φ η hV hφ hη hφ' hη'
  have hInvariant (s : ℝ) :
      HasDerivAt (fun x => Real.cos (φ x) * Real.exp (-V (η x))) 0 s := by
    have hCos := (Real.hasDerivAt_cos (φ s)).comp s (hφ s).hasDerivAt
    have hPotential := (hV (η s)).hasDerivAt.comp s (hη s).hasDerivAt
    have hExp := hPotential.neg.exp
    have hZero :
        (-Real.sin (φ s) * deriv φ s) * Real.exp (-V (η s)) +
          Real.cos (φ s) * (Real.exp (-V (η s)) * -(deriv V (η s) * deriv η s)) = 0 := by
      rw [hφ' s, hη' s]
      ring
    rw [← hZero]
    exact hCos.mul hExp
  exact is_const_of_deriv_eq_zero (fun s => (hInvariant s).differentiableAt)
    (fun s => (hInvariant s).deriv)
