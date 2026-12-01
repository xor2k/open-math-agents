import OMAStatements.S_mo_135954

open OMA.S_mo_135954

theorem OMA.solution : type_of% @OMA.S_mo_135954.main := by
  have squareDeriv (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  refine ⟨fun t _ => 2 * t, ?_, ?_⟩
  · refine ⟨fun t => t ^ 2, squareDeriv, ?_⟩
    intro h
    have hzero := h 0
    norm_num at hzero
  · refine ⟨fun n => (n : ℝ) * ((n : ℝ) - 1), ?_, ?_⟩
    · intro n
      push_cast
      ring
    · rintro ⟨y, hy, hsample⟩
      have differenceDeriv (t : ℝ) :
          HasDerivAt (y - fun x => x ^ 2) 0 t := by
        simpa only [sub_self] using (hy t).sub (squareDeriv t)
      have hconstant :=
        is_const_of_deriv_eq_zero
          (fun t => (differenceDeriv t).differentiableAt)
          (fun t => (differenceDeriv t).deriv) 0 1
      have hzero := hsample 0
      have hone := hsample 1
      norm_num at hzero hone
      norm_num [Pi.sub_apply, hzero, hone] at hconstant
