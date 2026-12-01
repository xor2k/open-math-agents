import OMAStatements.S_arxiv_2101_00482

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_00482.main := by
  intro k ι _ _ w e F hF
  have hEuler := hF.sum_weight_X_mul_pderiv
  refine ⟨hEuler, ?_⟩
  intro he
  let s := Set.range fun i : ι ↦ pderiv i F
  let J := Ideal.span s
  have hDegree : e • F ∈ J := by
    rw [← hEuler]
    apply Ideal.sum_mem
    intro i _
    rw [nsmul_eq_mul]
    exact J.mul_mem_left _ (J.mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i)))
  have hScaled : C (e : k) * F ∈ J := by
    simpa only [map_natCast, nsmul_eq_mul] using hDegree
  have hMem : F ∈ J := by
    have h := J.mul_mem_left (C (e : k)⁻¹) hScaled
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ he, map_one, one_mul] at h
  change Ideal.span (insert F s) = J
  rw [Ideal.span_insert, sup_eq_right, Ideal.span_singleton_le_iff_mem]
  exact hMem
