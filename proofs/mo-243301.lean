import OMAStatements.S_mo_243301
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_243301.main := by
  intro lambda u₀
  refine ⟨?_, ?_, ?_⟩
  · simp
  · intro t
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h2 : HasDerivAt (fun s : ℝ => Complex.I * lambda * (s : ℂ)) (Complex.I * lambda * 1) t :=
      h1.const_mul (Complex.I * (lambda : ℂ))
    have h3 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * lambda * (s : ℂ)))
        (Complex.exp (Complex.I * lambda * (t : ℂ)) * (Complex.I * lambda * 1)) t :=
      h2.cexp
    have h4 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * lambda * (s : ℂ)) * u₀)
        (Complex.exp (Complex.I * lambda * (t : ℂ)) * (Complex.I * lambda * 1) * u₀) t :=
      h3.mul_const u₀
    convert h4 using 1
    ring
  · intro t
    rw [norm_mul, Complex.norm_exp]
    simp
