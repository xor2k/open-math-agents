import OMAStatements.S_mo_199848
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199848.main := by
  intro p b s t x
  refine ⟨by simp [OMA.S_mo_199848.u], ?_, ?_⟩
  · have h : HasDerivAt (fun τ : ℝ => p*x+b+s*Real.sqrt (1+p^2)*τ) (s*Real.sqrt (1+p^2)) t := by
      simpa using ((hasDerivAt_id t).const_mul (s*Real.sqrt (1+p^2))).const_add (p*x+b)
    exact h
  · have h : HasDerivAt (fun y : ℝ => p*y+b+s*Real.sqrt (1+p^2)*t) p x := by
      simpa using (((hasDerivAt_id x).const_mul p).add_const b).add_const (s*Real.sqrt (1+p^2)*t)
    exact h
