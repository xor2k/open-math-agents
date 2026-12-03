import OMAStatements.S_mo_298284

theorem OMA.solution : type_of% @OMA.S_mo_298284.main := by
  intro c f d hc hf
  refine ⟨?_, ?_⟩
  · have hpow : HasDerivAt (fun s : ℝ => c ^ s) (c ^ (0 : ℝ) * Real.log c) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_rpow hc
    have hmul : HasDerivAt (fun s : ℝ => f s * c ^ s) (d * c ^ (0 : ℝ) + f 0 * (c ^ (0 : ℝ) * Real.log c)) 0 :=
      hf.mul hpow
    simpa [Real.rpow_zero] using hmul
  · intro hc1 hf0 heq
    have hmul0 : f 0 * Real.log c = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with h | h
    · exact hf0 h
    · have hc1' : c = 1 := (Real.log_eq_zero.mp h).resolve_left hc.ne' |>.resolve_right (by linarith)
      exact hc1 hc1'
