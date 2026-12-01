import OMAStatements.S_mo_238152

/-! Singleton evaluations glue the compatible coordinates. Each finite-dimensional rational
space is countable, so its coordinates can be encoded in ℚ and Cantor diagonalization applies. -/
theorem OMA.solution : type_of% @OMA.S_mo_238152.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro s
    infer_instance
  · intro x compatible
    let y (i : ℕ → ℚ) : ℚ := x {i} ⟨i, Finset.mem_singleton_self i⟩
    refine ⟨y, ?_, ?_⟩
    · intro s i
      exact (compatible {i.val} s (Finset.singleton_subset_iff.mpr i.property)
        ⟨i.val, Finset.mem_singleton_self i.val⟩).symm
    · intro z hz
      funext i
      exact hz {i} ⟨i, Finset.mem_singleton_self i⟩
  · intro V _ _ _
    rintro ⟨e, he⟩
    have countableV (n : ℕ) : Countable (V n) :=
      (Module.finBasis ℚ (V n)).equivFun.injective.countable
    choose encode hencode using fun n => @Countable.exists_injective_nat (V n) (countableV n)
    let f (y : (ℕ → ℚ) → ℚ) (n : ℕ) : ℚ := encode n (e y n)
    have hf : Function.Injective f := by
      intro y z hyz
      apply he
      funext n
      apply hencode n
      exact Nat.cast_injective (congrFun hyz n)
    let g := Function.invFun f
    let diagonal (i : ℕ → ℚ) : ℚ := g i i + 1
    have h := congrFun (Function.leftInverse_invFun hf diagonal) (f diagonal)
    change g (f diagonal) (f diagonal) = g (f diagonal) (f diagonal) + 1 at h
    linarith
