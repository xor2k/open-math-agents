import OMAStatements.S_mo_273758

open OMA.S_mo_273758

theorem OMA.solution : type_of% @OMA.S_mo_273758.main := by
  intro A H _ _ _ _ π
  constructor
  · rintro ⟨ξ, ⟨hDense, hSep⟩, hUnique⟩
    -- For the scalar −1, Martin Argerami's observation (https://math.stackexchange.com/a/2356354)
    -- follows by negating the vector and the algebra element to leave the orbit unchanged.
    have hNeg : CyclicSeparating π.toAlgHom (-ξ) := by
      refine ⟨hDense.mono ?_, ?_⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨-a, by simp only [map_neg, neg_apply, neg_neg]⟩
      · intro a ha
        exact hSep a (by simpa only [map_neg, neg_eq_zero] using ha)
    have hTwo : (2 : ℂ) • ξ = 0 := by
      rw [two_smul]
      exact neg_eq_iff_add_eq_zero.mp (hUnique (-ξ) hNeg)
    have hZero : ξ = 0 := (smul_eq_zero_iff_right two_ne_zero).mp hTwo
    subst ξ
    have hSingleton : Dense ({0} : Set H) := by
      simpa only [map_zero, Set.range_const] using hDense
    refine ⟨(subsingleton_iff_forall_eq (0 : A)).2 ?_,
      (subsingleton_iff_forall_eq (0 : H)).2 ?_⟩
    · intro a
      exact hSep a (map_zero _)
    · intro x
      simpa only [closure_singleton, Set.mem_singleton_iff] using hSingleton x
  · rintro ⟨hA, hH⟩
    refine ⟨0, ⟨?_, fun a _ => hA.elim a 0⟩, fun x _ => hH.elim x 0⟩
    intro x
    exact subset_closure (Set.mem_range.mpr ⟨0, hH.elim _ _⟩)
