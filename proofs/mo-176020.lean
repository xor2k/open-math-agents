import OMAStatements.S_mo_176020

open OMA.S_mo_176020

theorem OMA.solution : type_of% @OMA.S_mo_176020.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · funext i
      fin_cases i
      · change (0 : ℂ) = 0
        rfl
      · change (0 : ℂ) * t = 0
        exact zero_mul t
      · change (0 : ℂ) * t ^ 2 = 0
        exact zero_mul (t ^ 2)
    · change HasDerivAt (fun u : ℂ => u) 1 0
      exact hasDerivAt_id (0 : ℂ)
    · change HasDerivAt (fun u : ℂ => u * t) t 0
      simpa only [one_mul] using! (hasDerivAt_id (0 : ℂ)).mul_const t
    · change HasDerivAt (fun u : ℂ => u * t ^ 2) (t ^ 2) 0
      simpa only [one_mul] using! (hasDerivAt_id (0 : ℂ)).mul_const (t ^ 2)
  · intro u t
    change u * (u * t ^ 2) = (u * t) ^ 2
    ring
  · intro x y z
    refine ⟨(z - y) / 2, x - z, (z + y) / 2, ?_, ?_, ?_⟩ <;> ring
