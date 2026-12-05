import OMAStatements.S_mo_246898

section

open OMA.S_mo_246898

private noncomputable def raising : M := !![0, 1; 0, 0]
private noncomputable def weight : M := !![1, 0; 0, -1]
private noncomputable def lowering : M := !![0, 0; 1, 0]

private theorem signed_triples :
    triple raising weight lowering ∧ triple (-raising) weight (-lowering) := by
  constructor <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | solve
      | norm_num [sl, raising, weight, lowering, Matrix.trace_fin_two, Matrix.neg_apply]
    | ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [br, raising, weight, lowering, two_nsmul, Matrix.mul_apply, Fin.sum_univ_two]

private theorem nilpotent_raising : IsNilpotent raising := by
  refine ⟨2, ?_⟩
  rw [pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [raising, Matrix.mul_apply, Fin.sum_univ_two]

-- Every traceless matrix commuting with the raising matrix is strictly upper triangular.
private theorem det_zero_of_commute (t : M) (ht : t ∈ sl) (h : raising * t = t * raising) :
    t.det = 0 := by
  have lower_left : t 1 0 = 0 := by
    simpa [raising, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun x : M => x 0 0) h
  have diagonal : t 1 1 = t 0 0 := by
    simpa [raising, Matrix.mul_apply, Fin.sum_univ_two] using
      congrArg (fun x : M => x 0 1) h
  have trace_zero : t 0 0 + t 1 1 = 0 := by
    simpa [sl, Matrix.trace_fin_two] using ht
  have upper_left : t 0 0 = 0 := by linarith
  simp [Matrix.det_fin_two, lower_left, upper_left]

private theorem minimal_signed : minimal raising sl ∧ minimal (-raising) sl := by
  constructor <;> refine ⟨Or.inl rfl, ?_, ?_⟩
  · exact signed_triples.1.1
  · intro K hK he _
    rcases hK with rfl | ⟨t, ht, hdet, rfl⟩
    · exact Set.Subset.rfl
    · exact (hdet (det_zero_of_commute t ht he.2)).elim
  · exact signed_triples.2.1
  · intro K hK he _
    rcases hK with rfl | ⟨t, ht, hdet, rfl⟩
    · exact Set.Subset.rfl
    · have hcomm : raising * t = t * raising := by
        simpa only [neg_mul, mul_neg, neg_inj] using he.2
      exact (hdet (det_zero_of_commute t ht hcomm)).elim

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_246898.main) := by
  intro classify
  obtain ⟨g, hg, h⟩ := classify raising weight lowering (-raising) weight (-lowering)
    nilpotent_raising nilpotent_raising.neg signed_triples.1 signed_triples.2
    ⟨sl, minimal_signed⟩ rfl
  have lower_left : g 1 0 = 0 := by
    have entry := congrArg (fun x : M => x 0 0) h
    simpa [raising, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply] using entry.symm
  have diagonal : g 0 0 = -g 1 1 := by
    simpa [raising, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply] using
      congrArg (fun x : M => x 0 1) h
  rw [Matrix.det_fin_two, lower_left, diagonal, mul_zero, sub_zero, neg_mul] at hg
  nlinarith [mul_self_nonneg (g 1 1)]

end
