import OMAStatements.S_mo_229652

open OMA.S_mo_229652

lemma oma229652_support_nonzero (M : VonNeumannAlgebra ℂ) (v : ℂ) (hv : v ≠ 0) :
    IsSupport M v 1 := by
  refine ⟨one_mem M, ?_, ?_, ?_⟩
  · constructor <;> simp [IsIdempotentElem, IsSelfAdjoint]
  · simp
  · intro q _ _ hq
    have h : q = 1 := by
      apply ContinuousLinearMap.ext
      intro z
      have hz : (z / v) • v = z := by
        change z / v * v = z
        exact div_mul_cancel₀ z hv
      calc
        q z = q ((z / v) • v) := congrArg (fun w => q w) hz.symm
        _ = (z / v) • q v := map_smul q (z / v) v
        _ = (1 : ℂ →L[ℂ] ℂ) z := by rw [hq, hz]; simp
    rw [h, mul_one]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_229652.main) := by
  intro h
  let M : VonNeumannAlgebra ℂ := by
    refine ⟨⊤, ?_⟩
    change (Set.univ : Set (ℂ →L[ℂ] ℂ)).centralizer.centralizer = Set.univ
    apply Set.Subset.antisymm (Set.subset_univ _)
    intro f hf g hg
    exact (hg f hf).symm
  have hr : IsSupport M ((1 : ℂ) + (-1)) 0 := by
    refine ⟨zero_mem M, ?_, ?_, ?_⟩
    · constructor <;> simp [IsIdempotentElem, IsSelfAdjoint]
    · simp
    · intro q _ _ _
      simp
  have hp := oma229652_support_nonzero M 1 one_ne_zero
  have hq := oma229652_support_nonzero M (-1) (neg_ne_zero.mpr one_ne_zero)
  have he := (h ℂ M 1 (-1) 1 1 0 hp hq hr).1
  exact zero_ne_one (by simpa only [zero_mul] using he)
