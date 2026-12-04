import OMAStatements.S_mo_415014

open OMA.S_mo_415014

theorem OMA.solution : type_of% @OMA.S_mo_415014.main := by
  refine ⟨fun a b u v => a * v - b * u, Polynomial.X, Polynomial.X,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b u v
    rfl
  · intro a b t
    simp only [mul_one, Polynomial.eval_X, sub_eq_zero]
    exact eq_comm
  · intro a b s
    simp only [mul_one, Polynomial.eval_X, sub_eq_zero]
  · intro a b
    change a * b - b * a = 0
    rw [mul_comm a b, sub_self]
  · intro a b u v hab huv hz
    have heq : a * v = b * u := sub_eq_zero.mp hz
    rcases hab with ha | hb
    · have hu : u ≠ 0 := by
        intro hu
        have hv : a * v = 0 := by simpa [hu] using heq
        exact huv.elim (fun h => h hu) (fun h => h ((mul_eq_zero.mp hv).resolve_left ha))
      refine ⟨u / a, div_ne_zero hu ha, (div_mul_cancel₀ u ha).symm, ?_⟩
      field_simp [ha] <;> linear_combination heq
    · have hv : v ≠ 0 := by
        intro hv
        have hu : b * u = 0 := by simpa [hv] using heq.symm
        exact huv.elim (fun h => h ((mul_eq_zero.mp hu).resolve_left hb)) (fun h => h hv)
      refine ⟨v / b, div_ne_zero hv hb, ?_, (div_mul_cancel₀ v hb).symm⟩
      field_simp [hb] <;> linear_combination -heq
  · dsimp only
    intro p hp
    apply le_antisymm
    · apply Ideal.span_le.mpr
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact Ideal.subset_span (by simp)
      · rw [mul_comm]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · apply Ideal.span_le.mpr
      intro y hy
      simp only [Set.mem_singleton_iff] at hy
      subst y
      exact Ideal.subset_span (by simp)
  · intro u v
    simp
